import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal BigOperators

namespace FE255

/-!
FE-255: Disproof of Fair Persuasion with Correlated Signals

Formalization of the Star Correlated-Persuasion Bottleneck counterexample
disproving simultaneous `O(K)` majorization approximation against the
correlated exact-selection benchmark `B_k`.
-/

/-! Section 1: Submodular Functions, Polymatroids, and Level-Set Optimality -/

/-- A finite nonnegative nondecreasing submodular set function on `Fin n` vanishing at `∅`. -/
structure SubmodularFn (n : ℕ) where
  f : Finset (Fin n) → ℝ
  f_empty : f ∅ = 0
  f_nonneg : ∀ S, 0 ≤ f S
  f_mono : ∀ ⦃A B⦄, A ⊆ B → f A ≤ f B
  f_submod : ∀ A B, f (A ∪ B) + f (A ∩ B) ≤ f A + f B

/-- The polymatroid `P(f)` of feasible nonnegative allocations. -/
def Polymatroid {n : ℕ} (F : SubmodularFn n) : Set (Fin n → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∀ S : Finset (Fin n), ∑ i ∈ S, x i ≤ F.f S}

/-- `x` maximizes the linear objective `∑ i, w i * y i` over `y ∈ P(f)`. -/
def IsPolymatroidMax {n : ℕ} (F : SubmodularFn n) (w x : Fin n → ℝ) : Prop :=
  x ∈ Polymatroid F ∧ ∀ y ∈ Polymatroid F, ∑ i, w i * y i ≤ ∑ i, w i * x i

/-- Sum of the `k` smallest coordinates of `U : Fin n → ℝ`. -/
noncomputable def L_k {n : ℕ} (U : Fin n → ℝ) (k : ℕ) : ℝ :=
  if h : (Finset.powersetCard k (Finset.univ : Finset (Fin n))).Nonempty then
    (Finset.powersetCard k (Finset.univ : Finset (Fin n))).inf' h (fun S => ∑ i ∈ S, U i)
  else 0

lemma powersetCard_univ_nonempty {n k : ℕ} (hk : k ≤ n) :
    (Finset.powersetCard k (Finset.univ : Finset (Fin n))).Nonempty := by
  have hle : k ≤ (Finset.univ : Finset (Fin n)).card := by simpa using hk
  obtain ⟨S, -, hScard⟩ := Finset.exists_subset_card_eq hle
  exact ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hScard⟩⟩

lemma L_k_le_sum {n : ℕ} (U : Fin n → ℝ) {k : ℕ} {S : Finset (Fin n)} (hS : S.card = k) :
    L_k U k ≤ ∑ i ∈ S, U i := by
  have hmem : S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)) :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hS⟩
  have hne : (Finset.powersetCard k (Finset.univ : Finset (Fin n))).Nonempty := ⟨S, hmem⟩
  simp only [L_k, hne, ↓reduceDIte]
  exact Finset.inf'_le (fun T => ∑ i ∈ T, U i) hmem

lemma le_L_k_of_bad_card {n k : ℕ} {U : Fin n → ℝ} {Z : Finset (Fin n)} {c : ℝ}
    (hk : k ≤ n) (hZ : Z.card < k) (hU0 : ∀ i, 0 ≤ U i) (hUc : ∀ j, j ∉ Z → c ≤ U j) :
    c ≤ L_k U k := by
  have hne := powersetCard_univ_nonempty (n := n) hk
  simp only [L_k, hne, ↓reduceDIte]
  refine Finset.le_inf' hne _ fun S hS => ?_
  have hScard : S.card = k := (Finset.mem_powersetCard.mp hS).2
  have hnot_sub : ¬ S ⊆ Z := by
    intro hsub
    have hle := Finset.card_le_card hsub
    omega
  obtain ⟨j, hjS, hjZ⟩ := Finset.not_subset.mp hnot_sub
  calc c ≤ U j := hUc j hjZ
    _ ≤ ∑ i ∈ S, U i := Finset.single_le_sum (fun i _ => hU0 i) hjS

/-- Summation-by-parts identity for a 3-level weight vector on `A ⊆ B ⊆ univ`. -/
lemma sum_three_level {n : ℕ} {A B : Finset (Fin n)} (hAB : A ⊆ B)
    {a b c : ℝ} {w y : Fin n → ℝ}
    (hw : ∀ i, w i = if i ∈ A then a else if i ∈ B then b else c) :
    ∑ i, w i * y i =
      (a - b) * (∑ i ∈ A, y i) + (b - c) * (∑ i ∈ B, y i) + c * (∑ i, y i) := by
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  have hA : ∑ i ∈ A, (a - b) * y i = ∑ i : Fin n, if i ∈ A then (a - b) * y i else 0 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  have hB : ∑ i ∈ B, (b - c) * y i = ∑ i : Fin n, if i ∈ B then (b - c) * y i else 0 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [hA, hB, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hw i]
  by_cases hiA : i ∈ A
  · have hiB : i ∈ B := hAB hiA
    simp only [hiA, hiB, ↓reduceIte]
    ring
  · by_cases hiB : i ∈ B
    · simp only [hiA, hiB, ↓reduceIte]
      ring
    · simp only [hiA, hiB, ↓reduceIte]
      ring

/-- Sufficiency of level-set tightness for 3-level weights (Lemma 2, sufficiency). -/
lemma polymatroid_max_three_level {n : ℕ} (F : SubmodularFn n)
    {A B : Finset (Fin n)} (hAB : A ⊆ B) {a b c : ℝ}
    (hab : b ≤ a) (hbc : c ≤ b) (hc : 0 ≤ c)
    {w x : Fin n → ℝ}
    (hw : ∀ i, w i = if i ∈ A then a else if i ∈ B then b else c)
    (hx : x ∈ Polymatroid F)
    (hA : ∑ i ∈ A, x i = F.f A)
    (hB : ∑ i ∈ B, x i = F.f B)
    (hU : ∑ i, x i = F.f Finset.univ) :
    IsPolymatroidMax F w x := by
  refine ⟨hx, fun y hy => ?_⟩
  rw [sum_three_level hAB hw, sum_three_level hAB hw, hA, hB, hU]
  have h1 : (a - b) * ∑ i ∈ A, y i ≤ (a - b) * F.f A :=
    mul_le_mul_of_nonneg_left (hy.2 A) (sub_nonneg.mpr hab)
  have h2 : (b - c) * ∑ i ∈ B, y i ≤ (b - c) * F.f B :=
    mul_le_mul_of_nonneg_left (hy.2 B) (sub_nonneg.mpr hbc)
  have h3 : c * ∑ i, y i ≤ c * F.f Finset.univ :=
    mul_le_mul_of_nonneg_left (hy.2 Finset.univ) hc
  linarith

/-- Prefix set of length `k` under a permutation `e : Fin n ≃ Fin n`. -/
def prefixSet {n : ℕ} (e : Fin n ≃ Fin n) (k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun j => (e.symm j).val < k)

lemma prefixSet_zero {n : ℕ} (e : Fin n ≃ Fin n) : prefixSet e 0 = ∅ := by
  ext j; simp [prefixSet]

lemma prefixSet_self {n : ℕ} (e : Fin n ≃ Fin n) : prefixSet e n = Finset.univ := by
  ext j; simp [prefixSet]

lemma prefixSet_succ {n : ℕ} (e : Fin n ≃ Fin n) {k : ℕ} (hk : k < n) :
    prefixSet e (k + 1) = insert (e ⟨k, hk⟩) (prefixSet e k) := by
  ext j
  simp only [prefixSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  constructor
  · intro hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
    · exact Or.inr hlt
    · left
      have : e.symm j = ⟨k, hk⟩ := Fin.ext heq
      rw [← this, Equiv.apply_symm_apply]
  · rintro (rfl | hlt)
    · simp
    · omega

lemma not_mem_prefixSet {n : ℕ} (e : Fin n ≃ Fin n) {k : ℕ} (hk : k < n) :
    e ⟨k, hk⟩ ∉ prefixSet e k := by
  simp [prefixSet]

/-- Greedy polymatroid base vector associated to an ordering `e : Fin n ≃ Fin n`. -/
def greedyVec {n : ℕ} (F : SubmodularFn n) (e : Fin n ≃ Fin n) (i : Fin n) : ℝ :=
  F.f (prefixSet e ((e.symm i).val + 1)) - F.f (prefixSet e (e.symm i).val)

lemma greedyVec_nonneg {n : ℕ} (F : SubmodularFn n) (e : Fin n ≃ Fin n) (i : Fin n) :
    0 ≤ greedyVec F e i := by
  unfold greedyVec
  have hsub : prefixSet e (e.symm i).val ⊆ prefixSet e ((e.symm i).val + 1) := by
    intro j hj
    simp only [prefixSet, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    omega
  linarith [F.f_mono hsub]

lemma greedyVec_sum_inter_le {n : ℕ} (F : SubmodularFn n) (e : Fin n ≃ Fin n)
    (S : Finset (Fin n)) :
    ∀ k ≤ n, ∑ i ∈ S ∩ prefixSet e k, greedyVec F e i ≤ F.f (S ∩ prefixSet e k) := by
  intro k
  induction k with
  | zero =>
    intro _
    simp [prefixSet_zero, F.f_empty]
  | succ k ih =>
    intro hkn
    have hk : k < n := by omega
    have hih := ih (by omega)
    set u := e ⟨k, hk⟩
    have hu_not : u ∉ prefixSet e k := not_mem_prefixSet e hk
    have hps : prefixSet e (k + 1) = insert u (prefixSet e k) := prefixSet_succ e hk
    by_cases huS : u ∈ S
    · have hinter : S ∩ prefixSet e (k + 1) = insert u (S ∩ prefixSet e k) := by
        rw [hps, Finset.inter_insert_of_mem huS]
      have hu_not_inter : u ∉ S ∩ prefixSet e k := fun h => hu_not (Finset.mem_inter.mp h).2
      rw [hinter, Finset.sum_insert hu_not_inter]
      have hgu : greedyVec F e u = F.f (insert u (prefixSet e k)) - F.f (prefixSet e k) := by
        simp [greedyVec, u, hps]
      have hsub := F.f_submod (prefixSet e k) (insert u (S ∩ prefixSet e k))
      have hunion : prefixSet e k ∪ insert u (S ∩ prefixSet e k) = insert u (prefixSet e k) := by
        ext j
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_inter]
        tauto
      have hcap : prefixSet e k ∩ insert u (S ∩ prefixSet e k) = S ∩ prefixSet e k := by
        ext j
        simp only [Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨hjP, rfl | ⟨hjS, _⟩⟩
          · exact absurd hjP hu_not
          · exact ⟨hjS, hjP⟩
        · rintro ⟨hjS, hjP⟩
          exact ⟨hjP, Or.inr ⟨hjS, hjP⟩⟩
      rw [hunion, hcap] at hsub
      linarith
    · have hinter : S ∩ prefixSet e (k + 1) = S ∩ prefixSet e k := by
        rw [hps, Finset.inter_insert_of_notMem huS]
      rw [hinter]
      exact hih

lemma greedyVec_mem_polymatroid {n : ℕ} (F : SubmodularFn n) (e : Fin n ≃ Fin n) :
    greedyVec F e ∈ Polymatroid F := by
  refine ⟨greedyVec_nonneg F e, fun S => ?_⟩
  have h := greedyVec_sum_inter_le F e S n le_rfl
  simpa [prefixSet_self] using h

lemma greedyVec_sum_prefix {n : ℕ} (F : SubmodularFn n) (e : Fin n ≃ Fin n) :
    ∀ k ≤ n, ∑ i ∈ prefixSet e k, greedyVec F e i = F.f (prefixSet e k) := by
  intro k
  induction k with
  | zero =>
    intro _
    simp [prefixSet_zero, F.f_empty]
  | succ k ih =>
    intro hkn
    have hk : k < n := by omega
    have hps := prefixSet_succ e hk
    have hu_not := not_mem_prefixSet e hk
    rw [hps, Finset.sum_insert hu_not, ih (by omega)]
    simp [greedyVec, hps]

/-- Every subset `H ⊆ Fin n` is a prefix set of some permutation `e : Fin n ≃ Fin n`. -/
lemma exists_perm_prefixSet {n : ℕ} (H : Finset (Fin n)) :
    ∃ e : Fin n ≃ Fin n, prefixSet e H.card = H := by
  have hcard : H.card + Hᶜ.card = n := by
    simpa only [Fintype.card_fin] using Finset.card_add_card_compl H
  let e1 : Fin H.card ≃ {x // x ∈ H} := (H.equivFin).symm
  let e2 : Fin Hᶜ.card ≃ {x // x ∈ Hᶜ} := (Hᶜ.equivFin).symm
  let eCompl : {x // x ∈ H} ⊕ {x // x ∈ Hᶜ} ≃ Fin n :=
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun x =>
        if hx : x ∈ H then Sum.inl ⟨x, hx⟩ else Sum.inr ⟨x, Finset.mem_compl.mpr hx⟩
      left_inv := fun s => by
        cases s with
        | inl x => simp [x.2]
        | inr x =>
          have hx : x.1 ∉ H := Finset.mem_compl.mp x.2
          simp [hx]
      right_inv := fun x => by
        by_cases hx : x ∈ H <;> simp [hx] }
  let e : Fin n ≃ Fin n :=
    (finCongr hcard.symm).trans ((finSumFinEquiv.symm.trans (Equiv.sumCongr e1 e2)).trans eCompl)
  refine ⟨e, ?_⟩
  ext j
  simp only [prefixSet, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hj
    have hcast : finCongr hcard.symm (e.symm j) = Fin.castAdd Hᶜ.card ⟨(e.symm j).val, hj⟩ :=
      Fin.ext rfl
    have hj_eq : j = e (e.symm j) := (e.apply_symm_apply j).symm
    rw [hj_eq]
    change eCompl ((Equiv.sumCongr e1 e2) (finSumFinEquiv.symm (finCongr hcard.symm (e.symm j)))) ∈ H
    rw [hcast, finSumFinEquiv_symm_apply_castAdd]
    exact (e1 ⟨(e.symm j).val, hj⟩).2
  · intro hj
    have h1 : eCompl.symm j = Sum.inl ⟨j, hj⟩ := by
      have : eCompl (Sum.inl ⟨j, hj⟩) = j := rfl
      exact (Equiv.symm_apply_eq eCompl).mpr this.symm
    have h2 : e.symm j = finCongr hcard (finSumFinEquiv (Sum.inl (e1.symm ⟨j, hj⟩))) := by
      change (finCongr hcard.symm).symm
        (finSumFinEquiv ((Equiv.sumCongr e1 e2).symm (eCompl.symm j))) = _
      rw [h1]
      rfl
    rw [h2]
    exact (e1.symm ⟨j, hj⟩).isLt

/-- Necessity of level-set tightness for 2-valued weights `1 + ε` on `H` and `1` outside `H`. -/
lemma polymatroid_two_level_tight {n : ℕ} (F : SubmodularFn n)
    (H : Finset (Fin n)) {ε : ℝ} (hε : 0 < ε)
    {w x : Fin n → ℝ}
    (hw : ∀ i, w i = if i ∈ H then 1 + ε else 1)
    (hx : IsPolymatroidMax F w x) :
    ∑ i ∈ H, x i = F.f H := by
  obtain ⟨e, he⟩ := exists_perm_prefixSet H
  let y := greedyVec F e
  have hy_mem : y ∈ Polymatroid F := greedyVec_mem_polymatroid F e
  have hy_H : ∑ i ∈ H, y i = F.f H := by
    rw [← he]
    exact greedyVec_sum_prefix F e H.card (by simpa using Finset.card_le_univ H)
  have hy_U : ∑ i, y i = F.f Finset.univ := by
    rw [← prefixSet_self e]
    exact greedyVec_sum_prefix F e n le_rfl
  have hsum : ∀ z : Fin n → ℝ, ∑ i, w i * z i = ε * (∑ i ∈ H, z i) + ∑ i, z i := by
    intro z
    have h1 : ∑ i ∈ H, ε * z i = ∑ i : Fin n, if i ∈ H then ε * z i else 0 := by
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [Finset.mul_sum, h1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hw i]
    by_cases hi : i ∈ H
    · simp only [hi, ↓reduceIte]; ring
    · simp only [hi, ↓reduceIte]; ring
  have hle : ∑ i, w i * y i ≤ ∑ i, w i * x i := hx.2 y hy_mem
  rw [hsum y, hsum x, hy_H, hy_U] at hle
  have hxH : ∑ i ∈ H, x i ≤ F.f H := hx.1.2 H
  have hxU : ∑ i, x i ≤ F.f Finset.univ := hx.1.2 Finset.univ
  nlinarith

/-! Section 2: FE-255 Model (Instances, Policies, Approximate Receiver, `B_k`) -/

/-- A valid FE-255 problem instance on `Fin n`: submodular `F`, quality upper bound `V > 1`,
and independent quality marginals supported on `[1, V]`. -/
structure Instance (n : ℕ) where
  hn : 0 < n
  F : SubmodularFn n
  V : ℝ
  hV : 1 < V
  marginal : Fin n → Measure ℝ
  hProb : ∀ i, IsProbabilityMeasure (marginal i)
  hSupport : ∀ i, ∀ᵐ y ∂(marginal i), y ∈ Set.Icc 1 V

attribute [instance] Instance.hProb

/-- The independent joint prior law on `Fin n → ℝ`. -/
noncomputable def Instance.priorLaw {n : ℕ} (I : Instance n) : Measure (Fin n → ℝ) :=
  Measure.pi I.marginal

instance Instance.priorLaw_isProbabilityMeasure {n : ℕ} (I : Instance n) :
    IsProbabilityMeasure I.priorLaw :=
  Measure.pi.instIsProbabilityMeasure I.marginal

/-- Number of discretization buckets `K = max {1, ⌈log(V) / log(1 + ε)⌉}` in `specs/255.md`. -/
noncomputable def approxK (V ε : ℝ) : ℕ :=
  max 1 ⌈Real.log V / Real.log (1 + ε)⌉₊

/-- Left-endpoint rounding map `φ_ε : [1, V] → [1, V]` from `specs/255.md`. -/
noncomputable def approxMu (V ε μ : ℝ) : ℝ :=
  (1 + ε) ^ (min (approxK V ε - 1) ⌊Real.log μ / Real.log (1 + ε)⌋₊)

/-- General joint persuasion policy realized on an arbitrary probability-space extension
carrying the prior law on `v`, a signal sub-σ-algebra `mS ≤ mΩ` (absorbing arbitrary
measurable signal kernels and public randomization), and a feasible measurable allocation `x`. -/
structure JointPolicy {n : ℕ} (I : Instance n) where
  Ω : Type
  mΩ : MeasurableSpace Ω
  μ : @Measure Ω mΩ
  hProb : @IsProbabilityMeasure Ω mΩ μ
  v : Ω → (Fin n → ℝ)
  hv_meas : @Measurable Ω (Fin n → ℝ) mΩ inferInstance v
  hv_law : @Measure.map Ω (Fin n → ℝ) mΩ inferInstance v μ = I.priorLaw
  mS : MeasurableSpace Ω
  hmS : mS ≤ mΩ
  x : Ω → (Fin n → ℝ)
  hx_meas : @Measurable Ω (Fin n → ℝ) mΩ inferInstance x
  hx_feas : ∀ᵐ ω ∂μ, x ω ∈ Polymatroid I.F

/-- Posterior mean quality `μ_i(s) = E[v_i | mS]`. -/
noncomputable def JointPolicy.postMean {n : ℕ} {I : Instance n} (π : JointPolicy I) (i : Fin n) :
    π.Ω → ℝ :=
  letI := π.mΩ
  π.μ[fun ω => π.v ω i | π.mS]

/-- Expected utility `U_i = E[v_i x_i]`. -/
noncomputable def JointPolicy.utility {n : ℕ} {I : Instance n} (π : JointPolicy I) (i : Fin n) :
    ℝ :=
  letI := π.mΩ
  ∫ ω, π.v ω i * π.x ω i ∂π.μ

/-- Joint persuasion policy with exact selection (allowing randomized measurable tie-breaking
that reveals no additional information about `v` beyond `mS`). -/
structure ExactPolicy {n : ℕ} (I : Instance n) extends JointPolicy I where
  hx_no_peek : ∀ i,
    letI := mΩ
    μ[fun ω => v ω i | mS ⊔ MeasurableSpace.comap x inferInstance] =ᵐ[μ] toJointPolicy.postMean i
  hOpt :
    letI := mΩ
    ∀ᵐ ω ∂μ, IsPolymatroidMax I.F (fun i => toJointPolicy.postMean i ω) (x ω)

/-- Joint persuasion policy with the `K`-bucket approximate receiver. -/
structure ApproxPolicy {n : ℕ} (I : Instance n) (ε : ℝ) extends JointPolicy I where
  hOpt :
    letI := mΩ
    ∀ᵐ ω ∂μ,
      IsPolymatroidMax I.F (fun i => approxMu I.V ε (toJointPolicy.postMean i ω)) (x ω)

/-- Exact-selection benchmark `B_k = sup_π L_k(U(π))`. -/
noncomputable def B_k {n : ℕ} (I : Instance n) (k : ℕ) : ℝ :=
  sSup { r : ℝ | ∃ π : ExactPolicy I, r = L_k π.toJointPolicy.utility k }

lemma compProd_compProd_map_fst_fst {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (P : Measure α) [IsProbabilityMeasure P]
    (κ : Kernel α β) [IsMarkovKernel κ]
    (τ : Kernel β γ) [IsMarkovKernel τ] :
    ((P ⊗ₘ κ) ⊗ₘ (τ.comap Prod.snd measurable_snd)).map (fun ω : (α × β) × γ => ω.1.1) = P := by
  have h1 : ((P ⊗ₘ κ) ⊗ₘ (τ.comap Prod.snd measurable_snd)).map (Prod.fst ∘ Prod.fst) =
      (((P ⊗ₘ κ) ⊗ₘ (τ.comap Prod.snd measurable_snd)).map Prod.fst).map Prod.fst :=
    (Measure.map_map measurable_fst measurable_fst).symm
  change ((P ⊗ₘ κ) ⊗ₘ (τ.comap Prod.snd measurable_snd)).map (Prod.fst ∘ Prod.fst) = P
  rw [h1]
  have h2 : ((P ⊗ₘ κ) ⊗ₘ (τ.comap Prod.snd measurable_snd)).map Prod.fst = P ⊗ₘ κ :=
    Measure.fst_compProd (P ⊗ₘ κ) (τ.comap Prod.snd measurable_snd)
  rw [h2]
  exact Measure.fst_compProd P κ

/-- Explicit Markov-kernel formulation of an approximate-receiver policy (`κ` signal kernel,
`τ` randomized tie-breaking kernel), matching the literal wording of `specs/255.md`. -/
structure KernelApproxPolicy {n : ℕ} (I : Instance n) (ε : ℝ) where
  S : Type
  mS : MeasurableSpace S
  κ : @Kernel (Fin n → ℝ) S inferInstance mS
  hκ : @IsMarkovKernel (Fin n → ℝ) S inferInstance mS κ
  τ : @Kernel S (Fin n → ℝ) mS inferInstance
  hτ : @IsMarkovKernel S (Fin n → ℝ) mS inferInstance τ
  hFeas :
    letI := mS
    haveI := hκ
    haveI := hτ
    let Q := (I.priorLaw ⊗ₘ κ) ⊗ₘ (τ.comap Prod.snd measurable_snd)
    ∀ᵐ ω ∂Q, ω.2 ∈ Polymatroid I.F
  hOpt :
    letI := mS
    haveI := hκ
    haveI := hτ
    let Q := (I.priorLaw ⊗ₘ κ) ⊗ₘ (τ.comap Prod.snd measurable_snd)
    let mSig : MeasurableSpace (((Fin n → ℝ) × S) × (Fin n → ℝ)) :=
      MeasurableSpace.comap (fun ω => ω.1.2) mS
    ∀ᵐ ω ∂Q, IsPolymatroidMax I.F
      (fun i => approxMu I.V ε (Q[fun ω' => ω'.1.1 i | mSig] ω)) ω.2

/-- Every explicit Markov-kernel approximate policy yields an `ApproxPolicy` with the same utilities. -/
noncomputable def KernelApproxPolicy.toApproxPolicy {n : ℕ} {I : Instance n} {ε : ℝ}
    (σ : KernelApproxPolicy I ε) : ApproxPolicy I ε :=
  letI := σ.mS
  haveI := σ.hκ
  haveI := σ.hτ
  { Ω := ((Fin n → ℝ) × σ.S) × (Fin n → ℝ)
    mΩ := inferInstance
    μ := (I.priorLaw ⊗ₘ σ.κ) ⊗ₘ (σ.τ.comap Prod.snd measurable_snd)
    hProb := inferInstance
    v := fun ω => ω.1.1
    hv_meas := measurable_fst.comp measurable_fst
    hv_law := compProd_compProd_map_fst_fst I.priorLaw σ.κ σ.τ
    mS := MeasurableSpace.comap (fun ω => ω.1.2) σ.mS
    hmS := (measurable_snd.comp measurable_fst).comap_le
    x := fun ω => ω.2
    hx_meas := measurable_snd
    hx_feas := σ.hFeas
    hOpt := σ.hOpt }

lemma JointPolicy.ae_v_mem_Icc {n : ℕ} {I : Instance n} (π : JointPolicy I) (i : Fin n) :
    ∀ᵐ ω ∂π.μ, π.v ω i ∈ Set.Icc 1 I.V := by
  let _ := π.mΩ
  have _ := π.hProb
  have hmeas_eval : Measurable (fun f : Fin n → ℝ => f i) := measurable_pi_apply i
  have hmap_i : π.μ.map (fun ω => π.v ω i) = I.marginal i := by
    change π.μ.map ((fun f : Fin n → ℝ => f i) ∘ π.v) = I.marginal i
    rw [← Measure.map_map hmeas_eval π.hv_meas, π.hv_law]
    exact (measurePreserving_eval I.marginal i).map_eq
  have hsupp : ∀ᵐ y ∂(π.μ.map (fun ω => π.v ω i)), y ∈ Set.Icc 1 I.V := by
    rw [hmap_i]; exact I.hSupport i
  exact ae_of_ae_map (hmeas_eval.comp π.hv_meas).aemeasurable hsupp

lemma JointPolicy.integrable_v {n : ℕ} {I : Instance n} (π : JointPolicy I) (i : Fin n) :
    letI := π.mΩ
    Integrable (fun ω => π.v ω i) π.μ := by
  let _ := π.mΩ
  have _ := π.hProb
  refine Integrable.of_bound ((measurable_pi_apply i).comp π.hv_meas).aestronglyMeasurable I.V ?_
  filter_upwards [π.ae_v_mem_Icc i] with ω hω
  rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [hω.1])]
  exact hω.2

lemma JointPolicy.integrable_vx {n : ℕ} {I : Instance n} (π : JointPolicy I) (i : Fin n) :
    letI := π.mΩ
    Integrable (fun ω => π.v ω i * π.x ω i) π.μ := by
  let _ := π.mΩ
  have _ := π.hProb
  have hm : Measurable (fun ω => π.v ω i * π.x ω i) :=
    ((measurable_pi_apply i).comp π.hv_meas).mul ((measurable_pi_apply i).comp π.hx_meas)
  refine Integrable.of_bound hm.aestronglyMeasurable (I.V * I.F.f Finset.univ) ?_
  filter_upwards [π.ae_v_mem_Icc i, π.hx_feas] with ω hωv hωx
  have hx0 : 0 ≤ π.x ω i := hωx.1 i
  have hxle : π.x ω i ≤ I.F.f Finset.univ := by
    calc π.x ω i = ∑ j ∈ ({i} : Finset (Fin n)), π.x ω j := by simp
      _ ≤ I.F.f {i} := hωx.2 {i}
      _ ≤ I.F.f Finset.univ := I.F.f_mono (Finset.subset_univ _)
  have hv0 : 0 ≤ π.v ω i := by linarith [hωv.1]
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hv0 hx0)]
  exact mul_le_mul hωv.2 hxle hx0 (by linarith [I.hV])

lemma exactPolicy_L_k_bddAbove {n : ℕ} (I : Instance n) {k : ℕ} (hk : k ≤ n) :
    BddAbove { r : ℝ | ∃ π : ExactPolicy I, r = L_k π.toJointPolicy.utility k } := by
  refine ⟨(k : ℝ) * (I.V * I.F.f Finset.univ), ?_⟩
  rintro r ⟨π, rfl⟩
  let _ := π.mΩ
  have _ := π.hProb
  obtain ⟨S, hS⟩ := powersetCard_univ_nonempty (n := n) hk
  have hScard : S.card = k := (Finset.mem_powersetCard.mp hS).2
  have hU_le : ∀ i, π.toJointPolicy.utility i ≤ I.V * I.F.f Finset.univ := by
    intro i
    unfold JointPolicy.utility
    have hle : (fun ω => π.v ω i * π.x ω i) ≤ᵐ[π.μ] fun _ => I.V * I.F.f Finset.univ := by
      filter_upwards [π.toJointPolicy.ae_v_mem_Icc i, π.hx_feas] with ω hωv hωx
      have hx0 : 0 ≤ π.x ω i := hωx.1 i
      have hxle : π.x ω i ≤ I.F.f Finset.univ := by
        calc π.x ω i = ∑ j ∈ ({i} : Finset (Fin n)), π.x ω j := by simp
          _ ≤ I.F.f {i} := hωx.2 {i}
          _ ≤ I.F.f Finset.univ := I.F.f_mono (Finset.subset_univ _)
      exact mul_le_mul hωv.2 hxle hx0 (by linarith [I.hV])
    calc ∫ ω, π.v ω i * π.x ω i ∂π.μ
        ≤ ∫ _ : π.Ω, I.V * I.F.f Finset.univ ∂π.μ :=
          integral_mono_ae (π.toJointPolicy.integrable_vx i) (integrable_const _) hle
      _ = I.V * I.F.f Finset.univ := by simp
  calc L_k π.toJointPolicy.utility k
      ≤ ∑ i ∈ S, π.toJointPolicy.utility i := L_k_le_sum _ hScard
    _ ≤ ∑ _ ∈ S, (I.V * I.F.f Finset.univ) := Finset.sum_le_sum fun i _ => hU_le i
    _ = (k : ℝ) * (I.V * I.F.f Finset.univ) := by simp [hScard]

/-! Section 3: Star Correlated-Persuasion Bottleneck `I(M, ε)` and Lemma 1 -/

/-- Hub agent `h = 0 ∈ Fin (2M + 1)`. -/
def hub (M : ℕ) : Fin (2 * M + 1) := ⟨0, by omega⟩

/-- Leaf agent `q_t = t + 1 ∈ Fin (2M + 1)` for `t : Fin M`. -/
def leaf (M : ℕ) (t : Fin M) : Fin (2 * M + 1) := ⟨t.val + 1, by omega⟩

/-- Target agent `g_r = M + 1 + r ∈ Fin (2M + 1)` for `r : Fin M`. -/
def targ (M : ℕ) (r : Fin M) : Fin (2 * M + 1) := ⟨M + 1 + r.val, by omega⟩

/-- Blocker star `Q = {0, ..., M}`. -/
def Q_set (M : ℕ) : Finset (Fin (2 * M + 1)) :=
  Finset.univ.filter (fun i => i.val ≤ M)

/-- Target ladder `G = {M + 1, ..., 2M}`. -/
def G_set (M : ℕ) : Finset (Fin (2 * M + 1)) :=
  Finset.univ.filter (fun i => M < i.val)

/-- Star blocker pair `C_t = {h, q_t}`. -/
def C_pair (M : ℕ) (t : Fin M) : Finset (Fin (2 * M + 1)) :=
  {hub M, leaf M t}

/-- First `t + 1` targets `S_t = {g_0, ..., g_t}`. -/
def targPrefix (M : ℕ) (t : Fin M) : Finset (Fin (2 * M + 1)) :=
  (Finset.univ.filter (fun r : Fin M => r.val ≤ t.val)).image (targ M)

lemma leaf_injective (M : ℕ) : Function.Injective (leaf M) := by
  intro a b h
  exact Fin.ext (by have := congrArg Fin.val h; simp [leaf] at this; omega)

lemma targ_injective (M : ℕ) : Function.Injective (targ M) := by
  intro a b h
  exact Fin.ext (by have := congrArg Fin.val h; simp [targ] at this; omega)

lemma hub_ne_leaf (M : ℕ) (t : Fin M) : hub M ≠ leaf M t := by
  intro h; have := congrArg Fin.val h; simp [hub, leaf] at this

lemma hub_ne_targ (M : ℕ) (r : Fin M) : hub M ≠ targ M r := by
  intro h; have := congrArg Fin.val h; simp [hub, targ] at this; omega

lemma leaf_ne_targ (M : ℕ) (t r : Fin M) : leaf M t ≠ targ M r := by
  intro h; have := congrArg Fin.val h; simp [leaf, targ] at this; omega

lemma hub_mem_Q (M : ℕ) : hub M ∈ Q_set M := by simp [Q_set, hub]
lemma leaf_mem_Q (M : ℕ) (t : Fin M) : leaf M t ∈ Q_set M := by simp [Q_set, leaf]
lemma targ_not_mem_Q (M : ℕ) (r : Fin M) : targ M r ∉ Q_set M := by simp [Q_set, targ]; omega
lemma targ_mem_G (M : ℕ) (r : Fin M) : targ M r ∈ G_set M := by simp [G_set, targ]; omega
lemma hub_not_mem_G (M : ℕ) : hub M ∉ G_set M := by simp [G_set, hub]
lemma leaf_not_mem_G (M : ℕ) (t : Fin M) : leaf M t ∉ G_set M := by simp [G_set, leaf]

lemma C_pair_subset_Q (M : ℕ) (t : Fin M) : C_pair M t ⊆ Q_set M := by
  intro i hi
  simp only [C_pair, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · exact hub_mem_Q M
  · exact leaf_mem_Q M t

lemma targPrefix_subset_G (M : ℕ) (t : Fin M) : targPrefix M t ⊆ G_set M := by
  intro i hi
  simp only [targPrefix, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  rcases hi with ⟨r, _, rfl⟩
  exact targ_mem_G M r

lemma disjoint_Q_G (M : ℕ) : Disjoint (Q_set M) (G_set M) := by
  rw [Finset.disjoint_left]
  intro i hiQ hiG
  simp only [Q_set, G_set, Finset.mem_filter, Finset.mem_univ, true_and] at hiQ hiG
  omega

lemma card_filter_le (M : ℕ) (t : Fin M) :
    (Finset.univ.filter (fun r : Fin M => r.val ≤ t.val)).card = t.val + 1 := by
  have himg : (Finset.univ.filter (fun r : Fin M => r.val ≤ t.val)).image Fin.val =
      Finset.range (t.val + 1) := by
    ext k
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro ⟨r, hr, rfl⟩; omega
    · intro hk; exact ⟨⟨k, by omega⟩, by dsimp; omega, rfl⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Finset.card_range]

lemma card_filter_lt (M : ℕ) (t : Fin M) :
    (Finset.univ.filter (fun r : Fin M => r.val < t.val)).card = t.val := by
  have himg : (Finset.univ.filter (fun r : Fin M => r.val < t.val)).image Fin.val =
      Finset.range t.val := by
    ext k
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro ⟨r, hr, rfl⟩; exact hr
    · intro hk; exact ⟨⟨k, by omega⟩, hk, rfl⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Finset.card_range]

lemma card_filter_ge (M : ℕ) (l : Fin M) :
    (Finset.univ.filter (fun r : Fin M => l.val ≤ r.val)).card = M - l.val := by
  have himg : (Finset.univ.filter (fun r : Fin M => l.val ≤ r.val)).image Fin.val =
      Finset.Ico l.val M := by
    ext k
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
    constructor
    · rintro ⟨r, hr, rfl⟩; exact ⟨hr, r.isLt⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨k, h2⟩, h1, rfl⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Nat.card_Ico]

lemma card_filter_Icc (M : ℕ) (l t : Fin M) :
    (Finset.univ.filter (fun r : Fin M => l.val ≤ r.val ∧ r.val ≤ t.val)).card =
      t.val + 1 - l.val := by
  have himg : (Finset.univ.filter (fun r : Fin M => l.val ≤ r.val ∧ r.val ≤ t.val)).image Fin.val =
      Finset.Ico l.val (t.val + 1) := by
    ext k
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
    constructor
    · rintro ⟨r, ⟨h1, h2⟩, rfl⟩; omega
    · rintro ⟨h1, h2⟩; exact ⟨⟨k, by omega⟩, by dsimp; omega, rfl⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Nat.card_Ico]

lemma targPrefix_card (M : ℕ) (t : Fin M) : (targPrefix M t).card = t.val + 1 := by
  unfold targPrefix
  rw [Finset.card_image_of_injective _ (targ_injective M), card_filter_le]

/-- Parameters of `I(M, ε)`. -/
noncomputable def pVal (M : ℕ) : ℝ := 1 / ((M : ℝ) ^ 2)
def baseB (M : ℕ) : ℝ := (M : ℝ) ^ 4 + 1
def W (M : ℕ) (t : Fin M) : ℝ := (baseB M) ^ (t.val + 1)
def W_top (M : ℕ) : ℝ := (baseB M) ^ M
noncomputable def VVal (ε : ℝ) : ℝ := 1 + (3 / 2) * ε
noncomputable def vGVal (ε : ℝ) : ℝ := 1 + (3 / 4) * ε

lemma pVal_pos {M : ℕ} (hM : 2 ≤ M) : 0 < pVal M := by
  unfold pVal; positivity

lemma pVal_le_quarter {M : ℕ} (hM : 2 ≤ M) : pVal M ≤ 1 / 4 := by
  unfold pVal
  have hM' : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

lemma baseB_gt_one {M : ℕ} (hM : 2 ≤ M) : 1 < baseB M := by
  unfold baseB
  have hM' : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  nlinarith [pow_pos (by linarith : (0 : ℝ) < M) 4]

lemma W_pos (M : ℕ) (t : Fin M) : 0 < W M t := by
  unfold W baseB; positivity

lemma W_top_pos (M : ℕ) : 0 < W_top M := by
  unfold W_top baseB; positivity

lemma W_le_W_top (M : ℕ) (t : Fin M) : W M t ≤ W_top M := by
  unfold W W_top
  have hB : 1 ≤ baseB M := by
    unfold baseB
    linarith [pow_nonneg (Nat.cast_nonneg M : (0 : ℝ) ≤ M) 4]
  exact pow_le_pow_right₀ hB (by omega)

lemma vGVal_pos {ε : ℝ} (hε0 : 0 < ε) : 0 < vGVal ε := by
  unfold vGVal; linarith

lemma VVal_gt_one {ε : ℝ} (hε0 : 0 < ε) : 1 < VVal ε := by
  unfold VVal; linarith

/-- Submodular function `f` of `I(M, ε)`. -/
def starF (M : ℕ) (S : Finset (Fin (2 * M + 1))) : ℝ :=
  W_top M * ((S ∩ Q_set M).card : ℝ) +
  ∑ l : Fin M, W M l *
    ∑ r ∈ Finset.univ.filter (fun r : Fin M => l.val ≤ r.val),
      if (S ∩ (C_pair M l ∪ {targ M r})).Nonempty then (1 : ℝ) else 0

lemma covInd_mono {n : ℕ} (D A B : Finset (Fin n)) (hAB : A ⊆ B) :
    (if (A ∩ D).Nonempty then (1 : ℝ) else 0) ≤
    (if (B ∩ D).Nonempty then (1 : ℝ) else 0) := by
  by_cases hA : (A ∩ D).Nonempty
  · have hB : (B ∩ D).Nonempty := hA.mono (Finset.inter_subset_inter_right hAB)
    simp only [hA, hB, ↓reduceIte, le_rfl]
  · by_cases hB : (B ∩ D).Nonempty
    · simp only [hA, hB, ↓reduceIte]; norm_num
    · simp only [hA, hB, ↓reduceIte, le_rfl]

lemma covInd_submod {n : ℕ} (D A B : Finset (Fin n)) :
    (if ((A ∪ B) ∩ D).Nonempty then (1 : ℝ) else 0) +
    (if ((A ∩ B) ∩ D).Nonempty then (1 : ℝ) else 0) ≤
    (if (A ∩ D).Nonempty then (1 : ℝ) else 0) +
    (if (B ∩ D).Nonempty then (1 : ℝ) else 0) := by
  by_cases hA : (A ∩ D).Nonempty <;> by_cases hB : (B ∩ D).Nonempty
  · have hU : ((A ∪ B) ∩ D).Nonempty := by
      rw [Finset.union_inter_distrib_right]
      exact hA.mono Finset.subset_union_left
    by_cases hI : ((A ∩ B) ∩ D).Nonempty
    · simp only [hA, hB, hU, hI, ↓reduceIte, le_rfl]
    · simp only [hA, hB, hU, hI, ↓reduceIte]; norm_num
  · have hU : ((A ∪ B) ∩ D).Nonempty := by
      rw [Finset.union_inter_distrib_right]
      exact hA.mono Finset.subset_union_left
    have hI : ¬ ((A ∩ B) ∩ D).Nonempty := by
      intro ⟨x, hx⟩
      apply hB
      exact ⟨x, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp hx).1).2,
        (Finset.mem_inter.mp hx).2⟩⟩
    simp only [hA, hB, hU, hI, ↓reduceIte, le_rfl]
  · have hU : ((A ∪ B) ∩ D).Nonempty := by
      rw [Finset.union_inter_distrib_right]
      exact hB.mono Finset.subset_union_right
    have hI : ¬ ((A ∩ B) ∩ D).Nonempty := by
      intro ⟨x, hx⟩
      apply hA
      exact ⟨x, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp hx).1).1,
        (Finset.mem_inter.mp hx).2⟩⟩
    simp only [hA, hB, hU, hI, ↓reduceIte]; norm_num
  · have hU : ¬ ((A ∪ B) ∩ D).Nonempty := by
      rw [Finset.union_inter_distrib_right]
      intro ⟨x, hx⟩
      rcases Finset.mem_union.mp hx with h | h
      · exact hA ⟨x, h⟩
      · exact hB ⟨x, h⟩
    have hI : ¬ ((A ∩ B) ∩ D).Nonempty := by
      intro ⟨x, hx⟩
      apply hA
      exact ⟨x, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp hx).1).1,
        (Finset.mem_inter.mp hx).2⟩⟩
    simp only [hA, hB, hU, hI, ↓reduceIte, le_rfl]

/-- `starSubmodular M` satisfies all submodular-function requirements (Lemma 1, part 1). -/
def starSubmodular (M : ℕ) : SubmodularFn (2 * M + 1) where
  f := starF M
  f_empty := by simp [starF]
  f_nonneg := fun S => by
    unfold starF
    refine add_nonneg (mul_nonneg (W_top_pos M).le (Nat.cast_nonneg _)) ?_
    refine Finset.sum_nonneg fun l _ => mul_nonneg (W_pos M l).le ?_
    refine Finset.sum_nonneg fun r _ => ?_
    split_ifs <;> norm_num
  f_mono := fun A B hAB => by
    unfold starF
    refine add_le_add ?_ ?_
    · exact mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (Finset.card_le_card (Finset.inter_subset_inter_right hAB)))
        (W_top_pos M).le
    · refine Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left ?_ (W_pos M l).le
      refine Finset.sum_le_sum fun r _ => covInd_mono _ A B hAB
  f_submod := fun A B => by
    unfold starF
    have hcard :
        ((A ∪ B) ∩ Q_set M).card + ((A ∩ B) ∩ Q_set M).card =
        (A ∩ Q_set M).card + (B ∩ Q_set M).card := by
      have h1 : (A ∪ B) ∩ Q_set M = (A ∩ Q_set M) ∪ (B ∩ Q_set M) :=
        Finset.union_inter_distrib_right A B (Q_set M)
      have h2 : (A ∩ B) ∩ Q_set M = (A ∩ Q_set M) ∩ (B ∩ Q_set M) := by
        ext x; simp only [Finset.mem_inter]; tauto
      rw [h1, h2]
      exact Finset.card_union_add_card_inter (A ∩ Q_set M) (B ∩ Q_set M)
    have hmod :
        W_top M * (((A ∪ B) ∩ Q_set M).card : ℝ) + W_top M * (((A ∩ B) ∩ Q_set M).card : ℝ) =
        W_top M * ((A ∩ Q_set M).card : ℝ) + W_top M * ((B ∩ Q_set M).card : ℝ) := by
      have hc : (((A ∪ B) ∩ Q_set M).card : ℝ) + (((A ∩ B) ∩ Q_set M).card : ℝ) =
          ((A ∩ Q_set M).card : ℝ) + ((B ∩ Q_set M).card : ℝ) := by exact_mod_cast hcard
      calc W_top M * (((A ∪ B) ∩ Q_set M).card : ℝ) + W_top M * (((A ∩ B) ∩ Q_set M).card : ℝ)
          = W_top M * ((((A ∪ B) ∩ Q_set M).card : ℝ) + (((A ∩ B) ∩ Q_set M).card : ℝ)) := by ring
        _ = W_top M * (((A ∩ Q_set M).card : ℝ) + ((B ∩ Q_set M).card : ℝ)) := by rw [hc]
        _ = W_top M * ((A ∩ Q_set M).card : ℝ) + W_top M * ((B ∩ Q_set M).card : ℝ) := by ring
    have hsum :
        (∑ l : Fin M, W M l * ∑ r ∈ Finset.univ.filter (fun r : Fin M => l.val ≤ r.val),
          if ((A ∪ B) ∩ (C_pair M l ∪ {targ M r})).Nonempty then (1 : ℝ) else 0) +
        (∑ l : Fin M, W M l * ∑ r ∈ Finset.univ.filter (fun r : Fin M => l.val ≤ r.val),
          if ((A ∩ B) ∩ (C_pair M l ∪ {targ M r})).Nonempty then (1 : ℝ) else 0) ≤
        (∑ l : Fin M, W M l * ∑ r ∈ Finset.univ.filter (fun r : Fin M => l.val ≤ r.val),
          if (A ∩ (C_pair M l ∪ {targ M r})).Nonempty then (1 : ℝ) else 0) +
        (∑ l : Fin M, W M l * ∑ r ∈ Finset.univ.filter (fun r : Fin M => l.val ≤ r.val),
          if (B ∩ (C_pair M l ∪ {targ M r})).Nonempty then (1 : ℝ) else 0) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun l _ => ?_
      rw [← mul_add, ← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (W_pos M l).le
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun r _ => covInd_submod _ A B
    linarith

/-- Independent quality marginals of `I(M, ε)`. -/
noncomputable def starMarginal (M : ℕ) (ε : ℝ) (i : Fin (2 * M + 1)) : Measure ℝ :=
  if i.val ≤ M then
    ENNReal.ofReal (pVal M) • Measure.dirac (1 : ℝ) +
    ENNReal.ofReal (1 - pVal M) • Measure.dirac (VVal ε)
  else
    Measure.dirac (vGVal ε)

lemma starMarginal_isProb {M : ℕ} (hM : 2 ≤ M) (ε : ℝ) (i : Fin (2 * M + 1)) :
    IsProbabilityMeasure (starMarginal M ε i) := by
  constructor
  unfold starMarginal
  split_ifs with hi
  · have hp0 : 0 ≤ pVal M := (pVal_pos hM).le
    have hp1 : 0 ≤ 1 - pVal M := by linarith [pVal_le_quarter hM]
    simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
    rw [← ENNReal.ofReal_add hp0 hp1]
    norm_num
  · simp

lemma starMarginal_support {M : ℕ} (_hM : 2 ≤ M) {ε : ℝ} (hε0 : 0 < ε) (i : Fin (2 * M + 1)) :
    ∀ᵐ y ∂(starMarginal M ε i), y ∈ Set.Icc 1 (VVal ε) := by
  rw [ae_iff]
  unfold starMarginal
  have hmeas : MeasurableSet {a : ℝ | a ∉ Set.Icc 1 (VVal ε)} := measurableSet_Icc.compl
  have h1 : (1 : ℝ) ∈ Set.Icc 1 (VVal ε) := ⟨le_rfl, (VVal_gt_one hε0).le⟩
  have hV : VVal ε ∈ Set.Icc 1 (VVal ε) := ⟨(VVal_gt_one hε0).le, le_rfl⟩
  have hvG : vGVal ε ∈ Set.Icc 1 (VVal ε) := by unfold vGVal VVal; constructor <;> linarith
  split_ifs with hi
  · simp only [add_apply, smul_apply, smul_eq_mul]
    rw [Measure.dirac_apply' _ hmeas, Measure.dirac_apply' _ hmeas]
    have hc1 : (1 : ℝ) ∉ {a | a ∉ Set.Icc 1 (VVal ε)} := by simpa using h1
    have hcV : VVal ε ∉ {a | a ∉ Set.Icc 1 (VVal ε)} := by simpa using hV
    rw [Set.indicator_of_notMem hc1, Set.indicator_of_notMem hcV]
    simp
  · rw [Measure.dirac_apply' _ hmeas]
    have hcg : vGVal ε ∉ {a | a ∉ Set.Icc 1 (VVal ε)} := by simpa using hvG
    rw [Set.indicator_of_notMem hcg]

/-- The Star Correlated-Persuasion Bottleneck instance `I(M, ε)`. -/
noncomputable def starInstance (M : ℕ) (hM : 2 ≤ M) (ε : ℝ) (hε0 : 0 < ε) (_hε1 : ε ≤ 1) :
    Instance (2 * M + 1) where
  hn := by omega
  F := starSubmodular M
  V := VVal ε
  hV := VVal_gt_one hε0
  marginal := starMarginal M ε
  hProb := starMarginal_isProb hM ε
  hSupport := starMarginal_support hM hε0

/-- Lemma 1 (part 2): `K = 2` for `V = 1 + 3ε/2` and every `ε ∈ (0, 1]`. -/
lemma star_K_eq_two {ε : ℝ} (hε0 : 0 < ε) : approxK (VVal ε) ε = 2 := by
  unfold approxK
  have hlog_pos : 0 < Real.log (1 + ε) := Real.log_pos (by linarith)
  have h1 : 1 + ε < VVal ε := by unfold VVal; linarith
  have h2 : VVal ε < (1 + ε) ^ 2 := by unfold VVal; nlinarith
  have hlog1 : Real.log (1 + ε) < Real.log (VVal ε) := Real.log_lt_log (by linarith) h1
  have hlog2 : Real.log (VVal ε) < 2 * Real.log (1 + ε) := by
    have h := Real.log_lt_log (by unfold VVal; linarith) h2
    rw [Real.log_pow] at h
    simpa using h
  have hgt1 : (1 : ℝ) < Real.log (VVal ε) / Real.log (1 + ε) :=
    (lt_div_iff₀ hlog_pos).mpr (by linarith)
  have hlt2 : Real.log (VVal ε) / Real.log (1 + ε) < (2 : ℝ) :=
    (div_lt_iff₀ hlog_pos).mpr (by linarith)
  have hceil : ⌈Real.log (VVal ε) / Real.log (1 + ε)⌉₊ = 2 := by
    rw [Nat.ceil_eq_iff (by norm_num)]
    norm_num
    exact ⟨hgt1, hlt2.le⟩
  rw [hceil]
  norm_num

/-- Explicit evaluation of `approxMu` on `[1, V]` for `V = 1 + 3ε/2`. -/
lemma star_approxMu_eq {ε μ : ℝ} (hε0 : 0 < ε) (hμ1 : 1 ≤ μ) :
    approxMu (VVal ε) ε μ = if 1 + ε ≤ μ then 1 + ε else 1 := by
  unfold approxMu
  rw [star_K_eq_two hε0]
  have hlog_pos : 0 < Real.log (1 + ε) := Real.log_pos (by linarith)
  by_cases h : 1 + ε ≤ μ
  · simp only [h, ↓reduceIte]
    have hlog : Real.log (1 + ε) ≤ Real.log μ := Real.log_le_log (by linarith) h
    have hge1 : (1 : ℝ) ≤ Real.log μ / Real.log (1 + ε) := (le_div_iff₀ hlog_pos).mpr (by linarith)
    have hfl : 1 ≤ ⌊Real.log μ / Real.log (1 + ε)⌋₊ := Nat.le_floor (by simpa using hge1)
    have hmin : min (2 - 1) ⌊Real.log μ / Real.log (1 + ε)⌋₊ = 1 := by omega
    rw [hmin, pow_one]
  · simp only [h, ↓reduceIte]
    push Not at h
    have hlog : Real.log μ < Real.log (1 + ε) := Real.log_lt_log (by linarith) h
    have hlt1 : Real.log μ / Real.log (1 + ε) < 1 := (div_lt_iff₀ hlog_pos).mpr (by linarith)
    have hfl : ⌊Real.log μ / Real.log (1 + ε)⌋₊ = 0 := Nat.floor_eq_zero.mpr hlt1
    have hmin : min (2 - 1) ⌊Real.log μ / Real.log (1 + ε)⌋₊ = 0 := by omega
    rw [hmin, pow_zero]

/-! Section 4: Lemma 3 — Exact-Selection Lower Bound on `B_t` -/

lemma starMarginal_Q_eval_one {M : ℕ} {ε : ℝ} (hε0 : 0 < ε)
    {i : Fin (2 * M + 1)} (hi : i ∈ Q_set M) :
    starMarginal M ε i {1} = ENNReal.ofReal (pVal M) := by
  have hle : i.val ≤ M := (Finset.mem_filter.mp hi).2
  unfold starMarginal
  simp only [hle, ↓reduceIte, add_apply, smul_apply, smul_eq_mul]
  have hne : (VVal ε) ∉ ({1} : Set ℝ) := by
    simp only [Set.mem_singleton_iff]
    linarith [VVal_gt_one hε0]
  rw [Measure.dirac_apply_of_mem (Set.mem_singleton 1),
      Measure.dirac_apply' _ (measurableSet_singleton 1),
      Set.indicator_of_notMem hne]
  simp

lemma starMarginal_Q_eval_V {M : ℕ} {ε : ℝ} (hε0 : 0 < ε)
    {i : Fin (2 * M + 1)} (hi : i ∈ Q_set M) :
    starMarginal M ε i {VVal ε} = ENNReal.ofReal (1 - pVal M) := by
  have hle : i.val ≤ M := (Finset.mem_filter.mp hi).2
  unfold starMarginal
  simp only [hle, ↓reduceIte, add_apply, smul_apply, smul_eq_mul]
  have hne : (1 : ℝ) ∉ ({VVal ε} : Set ℝ) := by
    simp only [Set.mem_singleton_iff]
    linarith [VVal_gt_one hε0]
  rw [Measure.dirac_apply_of_mem (Set.mem_singleton (VVal ε)),
      Measure.dirac_apply' _ (measurableSet_singleton (VVal ε)),
      Set.indicator_of_notMem hne]
  simp

lemma starMarginal_Q_ae_two_point {M : ℕ} (ε : ℝ) {i : Fin (2 * M + 1)} (hi : i ∈ Q_set M) :
    ∀ᵐ y ∂(starMarginal M ε i), y = 1 ∨ y = VVal ε := by
  have hle : i.val ≤ M := (Finset.mem_filter.mp hi).2
  rw [ae_iff]
  unfold starMarginal
  simp only [hle, ↓reduceIte, add_apply, smul_apply, smul_eq_mul]
  have hmeas : MeasurableSet {y : ℝ | ¬ (y = 1 ∨ y = VVal ε)} :=
    ((measurableSet_singleton 1).union (measurableSet_singleton (VVal ε))).compl
  rw [Measure.dirac_apply' _ hmeas, Measure.dirac_apply' _ hmeas]
  simp

lemma starMarginal_G_ae_eq {M : ℕ} (ε : ℝ) {i : Fin (2 * M + 1)} (hi : i ∈ G_set M) :
    ∀ᵐ y ∂(starMarginal M ε i), y = vGVal ε := by
  have hgt : M < i.val := (Finset.mem_filter.mp hi).2
  have hnot : ¬ (i.val ≤ M) := by omega
  rw [ae_iff]
  unfold starMarginal
  simp only [hnot, ↓reduceIte]
  have hmeas : MeasurableSet {a : ℝ | ¬ a = vGVal ε} := (measurableSet_singleton (vGVal ε)).compl
  rw [Measure.dirac_apply' _ hmeas]
  simp

lemma pi_coord_eq {n : ℕ} (ν : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
    (i : Fin n) (s : Set ℝ) :
    Measure.pi ν {v : Fin n → ℝ | v i ∈ s} = ν i s := by
  have heq : {v : Fin n → ℝ | v i ∈ s} = (({i} : Finset (Fin n)) : Set (Fin n)).pi (fun _ => s) := by
    ext v; simp
  rw [heq, Measure.pi_pi_finset]
  simp

lemma pi_two_coords {n : ℕ} (ν : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
    {i j : Fin n} (hij : i ≠ j) (s₁ s₂ : Set ℝ) :
    Measure.pi ν {v : Fin n → ℝ | v i ∈ s₁ ∧ v j ∈ s₂} = ν i s₁ * ν j s₂ := by
  classical
  have heq : {v : Fin n → ℝ | v i ∈ s₁ ∧ v j ∈ s₂} =
      (({i, j} : Finset (Fin n)) : Set (Fin n)).pi (fun k => if k = i then s₁ else s₂) := by
    ext v
    simp only [Set.mem_ofPred_eq, Finset.coe_insert, Finset.coe_singleton, Set.mem_pi,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h1, h2⟩ k (rfl | rfl)
      · simpa using h1
      · simpa [hij.symm] using h2
    · intro h
      refine ⟨by simpa using h i (Or.inl rfl), by simpa [hij.symm] using h j (Or.inr rfl)⟩
  rw [heq, Measure.pi_pi_finset, Finset.prod_pair hij]
  simp [hij.symm]

lemma pi_three_coords {n : ℕ} (ν : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
    {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (s₁ s₂ s₃ : Set ℝ) :
    Measure.pi ν {v : Fin n → ℝ | v i ∈ s₁ ∧ v j ∈ s₂ ∧ v k ∈ s₃} =
      ν i s₁ * ν j s₂ * ν k s₃ := by
  classical
  let f : Fin n → Set ℝ := fun m => if m = i then s₁ else if m = j then s₂ else s₃
  have heq : {v : Fin n → ℝ | v i ∈ s₁ ∧ v j ∈ s₂ ∧ v k ∈ s₃} =
      (({i, j, k} : Finset (Fin n)) : Set (Fin n)).pi f := by
    ext v
    simp only [Set.mem_ofPred_eq, Finset.coe_insert, Finset.coe_singleton, Set.mem_pi,
      Set.mem_insert_iff, Set.mem_singleton_iff, f]
    constructor
    · rintro ⟨h1, h2, h3⟩ m (rfl | rfl | rfl)
      · simpa using h1
      · simpa [hij.symm] using h2
      · simpa [hik.symm, hjk.symm] using h3
    · intro h
      refine ⟨by simpa using h i (Or.inl rfl),
              by simpa [hij.symm] using h j (Or.inr (Or.inl rfl)),
              by simpa [hik.symm, hjk.symm] using h k (Or.inr (Or.inr rfl))⟩
  rw [heq, Measure.pi_pi_finset]
  have hi : i ∉ ({j, k} : Finset (Fin n)) := by simp [hij, hik]
  rw [Finset.prod_insert hi, Finset.prod_pair hjk]
  simp [f, hij.symm, hik.symm, hjk.symm, mul_assoc]

/-- Exact allocation `x(GOOD)` for the witness policy `π_t`. -/
def xGood (M : ℕ) (t : Fin M) (i : Fin (2 * M + 1)) : ℝ :=
  if hi : i.val = 0 then W_top M
  else if hle : i.val ≤ M then
    let l : Fin M := ⟨i.val - 1, by omega⟩
    if l = t then W_top M else W_top M + ((M - l.val : ℕ) : ℝ) * W M l
  else
    let r : Fin M := ⟨i.val - (M + 1), by omega⟩
    if t.val ≤ r.val then W M t else 0

/-- Exact allocation `x(BAD)` for the witness policy `π_t`. -/
def xBad (M : ℕ) (i : Fin (2 * M + 1)) : ℝ :=
  if i.val = 0 then
    W_top M + ∑ l : Fin M, ((M - l.val : ℕ) : ℝ) * W M l
  else if i.val ≤ M then
    W_top M
  else
    0

lemma xGood_hub (M : ℕ) (t : Fin M) : xGood M t (hub M) = W_top M := by
  simp [xGood, hub]

lemma xGood_leaf (M : ℕ) (t l : Fin M) :
    xGood M t (leaf M l) =
      if l = t then W_top M else W_top M + ((M - l.val : ℕ) : ℝ) * W M l := by
  unfold xGood leaf
  have h1 : ¬ (l.val + 1 = 0) := by omega
  have h2 : l.val + 1 ≤ M := by omega
  simp only [h1, ↓reduceDIte, h2, Nat.add_sub_cancel]

lemma xGood_targ (M : ℕ) (t r : Fin M) :
    xGood M t (targ M r) = if t.val ≤ r.val then W M t else 0 := by
  unfold xGood targ
  have h1 : ¬ (M + 1 + r.val = 0) := by omega
  have h2 : ¬ (M + 1 + r.val ≤ M) := by omega
  simp only [h1, ↓reduceDIte, h2, Nat.add_sub_cancel_left]

lemma xBad_hub (M : ℕ) :
    xBad M (hub M) = W_top M + ∑ l : Fin M, ((M - l.val : ℕ) : ℝ) * W M l := by
  simp [xBad, hub]

lemma xBad_leaf (M : ℕ) (l : Fin M) : xBad M (leaf M l) = W_top M := by
  unfold xBad leaf
  have h2 : l.val + 1 ≤ M := by omega
  simp [h2]

lemma xBad_targ (M : ℕ) (r : Fin M) : xBad M (targ M r) = 0 := by
  unfold xBad targ
  have h2 : ¬ (M + 1 + r.val ≤ M) := by omega
  simp [h2]

lemma xGood_nonneg (M : ℕ) (t : Fin M) (i : Fin (2 * M + 1)) : 0 ≤ xGood M t i := by
  unfold xGood
  split_ifs with h0 hle
  · exact (W_top_pos M).le
  · dsimp only
    split_ifs
    · exact (W_top_pos M).le
    · exact add_nonneg (W_top_pos M).le (mul_nonneg (Nat.cast_nonneg _) (W_pos M _).le)
  · dsimp only
    split_ifs
    · exact (W_pos M t).le
    · exact le_rfl

lemma xBad_nonneg (M : ℕ) (i : Fin (2 * M + 1)) : 0 ≤ xBad M i := by
  unfold xBad
  split_ifs
  · refine add_nonneg (W_top_pos M).le ?_
    exact Finset.sum_nonneg fun l _ => mul_nonneg (Nat.cast_nonneg _) (W_pos M l).le
  · exact (W_top_pos M).le
  · exact le_rfl

/-- Partitioning a sum over `S : Finset (Fin (2M + 1))` into hub, leaves, and targets. -/
lemma sum_fin_split (M : ℕ) (S : Finset (Fin (2 * M + 1))) (g : Fin (2 * M + 1) → ℝ) :
    ∑ i ∈ S, g i =
      (if hub M ∈ S then g (hub M) else 0) +
      (∑ l : Fin M, if leaf M l ∈ S then g (leaf M l) else 0) +
      (∑ r : Fin M, if targ M r ∈ S then g (targ M r) else 0) := by
  have hU : ∑ i ∈ S, g i = ∑ i : Fin (2 * M + 1), if i ∈ S then g i else 0 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [hU]
  let φ : Fin (2 * M + 1) → ℝ := fun i => if i ∈ S then g i else 0
  have hQ : (Q_set M) = insert (hub M) (Finset.univ.image (leaf M)) := by
    ext i
    simp only [Q_set, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_image]
    constructor
    · intro hi
      by_cases h0 : i.val = 0
      · left; exact Fin.ext h0
      · right; exact ⟨⟨i.val - 1, by omega⟩, Fin.ext (by simp [leaf]; omega)⟩
    · rintro (rfl | ⟨l, rfl⟩)
      · simp [hub]
      · simp [leaf]
  have hG : (G_set M) = Finset.univ.image (targ M) := by
    ext i
    simp only [G_set, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hi; exact ⟨⟨i.val - (M + 1), by omega⟩, Fin.ext (by simp [targ]; omega)⟩
    · rintro ⟨r, rfl⟩; simp [targ]; omega
  have hQG : Q_set M ∪ G_set M = Finset.univ := by
    ext i
    simp only [Q_set, G_set, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    exact le_or_gt i.val M
  have hhub_not : hub M ∉ Finset.univ.image (leaf M) := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro l h; exact hub_ne_leaf M l h.symm
  calc ∑ i : Fin (2 * M + 1), φ i
      = ∑ i ∈ Q_set M ∪ G_set M, φ i := by rw [hQG]
    _ = (∑ i ∈ Q_set M, φ i) + (∑ i ∈ G_set M, φ i) := Finset.sum_union (disjoint_Q_G M)
    _ = (φ (hub M) + ∑ l : Fin M, φ (leaf M l)) + (∑ r : Fin M, φ (targ M r)) := by
        rw [hQ, Finset.sum_insert hhub_not, Finset.sum_image (fun a _ b _ h => leaf_injective M h),
            hG, Finset.sum_image (fun a _ b _ h => targ_injective M h)]

lemma card_inter_Q_split (M : ℕ) (S : Finset (Fin (2 * M + 1))) :
    ((S ∩ Q_set M).card : ℝ) =
      (if hub M ∈ S then (1 : ℝ) else 0) +
      ∑ l : Fin M, if leaf M l ∈ S then (1 : ℝ) else 0 := by
  have h1 : ((S ∩ Q_set M).card : ℝ) = ∑ i ∈ S, if i ∈ Q_set M then (1 : ℝ) else 0 := by
    rw [Finset.sum_ite_mem, Finset.card_eq_sum_ones, Nat.cast_sum]
    simp
  rw [h1, sum_fin_split M S]
  have hhub : (if hub M ∈ S then (if hub M ∈ Q_set M then (1 : ℝ) else 0) else 0) =
      if hub M ∈ S then 1 else 0 := by simp [hub_mem_Q]
  have hleaf : ∀ l : Fin M, (if leaf M l ∈ S then (if leaf M l ∈ Q_set M then (1 : ℝ) else 0) else 0) =
      if leaf M l ∈ S then 1 else 0 := fun l => by simp [leaf_mem_Q]
  have htarg : ∀ r : Fin M, (if targ M r ∈ S then (if targ M r ∈ Q_set M then (1 : ℝ) else 0) else 0) = 0 :=
    fun r => by simp [targ_not_mem_Q]
  simp [hhub, hleaf, htarg]

lemma xGood_mem_polymatroid (M : ℕ) (t : Fin M) :
    xGood M t ∈ Polymatroid (starSubmodular M) := by
  refine ⟨xGood_nonneg M t, fun S => ?_⟩
  change ∑ i ∈ S, xGood M t i ≤ starF M S
  rw [sum_fin_split M S (xGood M t)]
  simp only [xGood_hub, xGood_leaf, xGood_targ]
  unfold starF
  rw [card_inter_Q_split M S, mul_add, Finset.mul_sum]
  have hleaves :
      ∑ l : Fin M, (if leaf M l ∈ S then
        (if l = t then W_top M else W_top M + ((M - l.val : ℕ) : ℝ) * W M l) else 0) =
      (∑ l : Fin M, W_top M * if leaf M l ∈ S then (1 : ℝ) else 0) +
      (∑ l : Fin M, if l ≠ t ∧ leaf M l ∈ S then ((M - l.val : ℕ) : ℝ) * W M l else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hS : leaf M l ∈ S <;> by_cases hlt : l = t <;> simp [hS, hlt]
  have hhub : (if hub M ∈ S then W_top M else 0) = W_top M * if hub M ∈ S then 1 else 0 := by
    split_ifs <;> ring
  rw [hhub, hleaves]
  have hcov :
      (∑ l : Fin M, if l ≠ t ∧ leaf M l ∈ S then ((M - l.val : ℕ) : ℝ) * W M l else 0) +
      (∑ r : Fin M, if targ M r ∈ S then (if t.val ≤ r.val then W M t else 0) else 0) ≤
      ∑ l : Fin M, W M l *
        ∑ r ∈ Finset.univ.filter (fun r : Fin M => l.val ≤ r.val),
          if (S ∩ (C_pair M l ∪ {targ M r})).Nonempty then (1 : ℝ) else 0 := by
    have htarg_eq :
        (∑ r : Fin M, if targ M r ∈ S then (if t.val ≤ r.val then W M t else 0) else 0) =
        ∑ l : Fin M, if l = t then
          W M l * ∑ r ∈ Finset.univ.filter (fun r : Fin M => l.val ≤ r.val),
            if targ M r ∈ S then (1 : ℝ) else 0
        else 0 := by
      rw [Finset.sum_ite_eq' Finset.univ t]
      simp only [Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hrS : targ M r ∈ S <;> by_cases htr : t.val ≤ r.val <;> simp [hrS, htr]
    rw [htarg_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun l _ => ?_
    by_cases hlt : l = t
    · subst hlt
      simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, zero_add]
      refine mul_le_mul_of_nonneg_left ?_ (W_pos M l).le
      refine Finset.sum_le_sum fun r _ => ?_
      by_cases hrS : targ M r ∈ S
      · have hne : (S ∩ (C_pair M l ∪ {targ M r})).Nonempty :=
          ⟨targ M r, Finset.mem_inter.mpr ⟨hrS, Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩⟩
        simp only [hrS, hne, ↓reduceIte, le_rfl]
      · simp only [hrS, ↓reduceIte]
        split_ifs <;> norm_num
    · simp only [hlt, ↓reduceIte, add_zero]
      by_cases hlS : leaf M l ∈ S
      · simp only [ne_eq, hlt, not_false_eq_true, hlS, and_self, ↓reduceIte]
        have hsum_one :
            ∑ r ∈ Finset.univ.filter (fun r : Fin M => l.val ≤ r.val),
              (if (S ∩ (C_pair M l ∪ {targ M r})).Nonempty then (1 : ℝ) else 0) =
            ((M - l.val : ℕ) : ℝ) := by
          have h1 : ∀ r ∈ Finset.univ.filter (fun r : Fin M => l.val ≤ r.val),
              (if (S ∩ (C_pair M l ∪ {targ M r})).Nonempty then (1 : ℝ) else 0) = 1 := by
            intro r _
            have hne : (S ∩ (C_pair M l ∪ {targ M r})).Nonempty :=
              ⟨leaf M l, Finset.mem_inter.mpr ⟨hlS, Finset.mem_union_left _
                (by simp [C_pair])⟩⟩
            simp only [hne, ↓reduceIte]
          rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one, card_filter_ge]
        rw [hsum_one, mul_comm]
      · simp only [hlS, and_false, ↓reduceIte]
        refine mul_nonneg (W_pos M l).le (Finset.sum_nonneg fun r _ => ?_)
        split_ifs <;> norm_num
  linarith

lemma xBad_mem_polymatroid (M : ℕ) : xBad M ∈ Polymatroid (starSubmodular M) := by
  refine ⟨xBad_nonneg M, fun S => ?_⟩
  change ∑ i ∈ S, xBad M i ≤ starF M S
  rw [sum_fin_split M S (xBad M)]
  simp only [xBad_hub, xBad_leaf, xBad_targ, ite_self, Finset.sum_const_zero, add_zero]
  unfold starF
  rw [card_inter_Q_split M S, mul_add, Finset.mul_sum]
  have hleaves :
      ∑ l : Fin M, (if leaf M l ∈ S then W_top M else 0) =
      ∑ l : Fin M, W_top M * if leaf M l ∈ S then 1 else 0 := by
    refine Finset.sum_congr rfl fun l _ => ?_
    split_ifs <;> ring
  rw [hleaves]
  by_cases hhS : hub M ∈ S
  · simp only [hhS, ↓reduceIte, mul_one]
    have hcov :
        ∑ l : Fin M, ((M - l.val : ℕ) : ℝ) * W M l =
        ∑ l : Fin M, W M l *
          ∑ r ∈ Finset.univ.filter (fun r : Fin M => l.val ≤ r.val),
            if (S ∩ (C_pair M l ∪ {targ M r})).Nonempty then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun l _ => ?_
      have h1 : ∀ r ∈ Finset.univ.filter (fun r : Fin M => l.val ≤ r.val),
          (if (S ∩ (C_pair M l ∪ {targ M r})).Nonempty then (1 : ℝ) else 0) = 1 := by
        intro r _
        have hne : (S ∩ (C_pair M l ∪ {targ M r})).Nonempty :=
          ⟨hub M, Finset.mem_inter.mpr ⟨hhS, Finset.mem_union_left _ (by simp [C_pair])⟩⟩
        simp only [hne, ↓reduceIte]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one, card_filter_ge, mul_comm]
    linarith
  · simp only [hhS, ↓reduceIte, mul_zero, zero_add]
    have hnonneg :
        0 ≤ ∑ l : Fin M, W M l *
          ∑ r ∈ Finset.univ.filter (fun r : Fin M => l.val ≤ r.val),
            if (S ∩ (C_pair M l ∪ {targ M r})).Nonempty then (1 : ℝ) else 0 := by
      refine Finset.sum_nonneg fun l _ => mul_nonneg (W_pos M l).le (Finset.sum_nonneg fun r _ => ?_)
      split_ifs <;> norm_num
    linarith

/-- Exact level-set tightness for `xGood M t` on `S₁ = Q \ C_t`, `S₂ = (Q \ C_t) ∪ G`, `S₃ = univ`. -/
lemma xGood_tight_S1 (M : ℕ) (t : Fin M) :
    ∑ i ∈ Q_set M \ C_pair M t, xGood M t i = starF M (Q_set M \ C_pair M t) := by
  set S1 := Q_set M \ C_pair M t
  have hhub : hub M ∉ S1 := by simp [S1, C_pair]
  have hleaf : ∀ l : Fin M, leaf M l ∈ S1 ↔ l ≠ t := by
    intro l
    simp only [S1, Finset.mem_sdiff, leaf_mem_Q, true_and, C_pair, Finset.mem_insert,
      Finset.mem_singleton, not_or]
    exact ⟨fun h hlt => h.2 (congrArg (leaf M) hlt),
           fun h => ⟨(hub_ne_leaf M l).symm, fun heq => h (leaf_injective M heq)⟩⟩
  have htarg : ∀ r : Fin M, targ M r ∉ S1 := fun r h => targ_not_mem_Q M r (Finset.mem_sdiff.mp h).1
  rw [sum_fin_split M S1 (xGood M t)]
  simp only [hhub, ↓reduceIte, zero_add, htarg, Finset.sum_const_zero, add_zero, xGood_leaf]
  unfold starF
  rw [card_inter_Q_split M S1]
  simp only [hhub, ↓reduceIte, zero_add]
  rw [Finset.mul_sum]
  have hcov : ∀ l : Fin M,
      (∑ r ∈ Finset.univ.filter (fun r : Fin M => l.val ≤ r.val),
        if (S1 ∩ (C_pair M l ∪ {targ M r})).Nonempty then (1 : ℝ) else 0) =
      if l ≠ t then ((M - l.val : ℕ) : ℝ) else 0 := by
    intro l
    by_cases hlt : l = t
    · subst hlt
      simp only [ne_eq, not_true_eq_false, ↓reduceIte]
      refine Finset.sum_eq_zero fun r _ => ?_
      have hempty : ¬ (S1 ∩ (C_pair M l ∪ {targ M r})).Nonempty := by
        intro ⟨x, hx⟩
        obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
        rcases Finset.mem_union.mp hx2 with hC | hT
        · exact (Finset.mem_sdiff.mp hx1).2 hC
        · rw [Finset.mem_singleton.mp hT] at hx1
          exact htarg r hx1
      simp only [hempty, ↓reduceIte]
    · simp only [ne_eq, hlt, not_false_eq_true, ↓reduceIte]
      have h1 : ∀ r ∈ Finset.univ.filter (fun r : Fin M => l.val ≤ r.val),
          (if (S1 ∩ (C_pair M l ∪ {targ M r})).Nonempty then (1 : ℝ) else 0) = 1 := by
        intro r _
        have hne : (S1 ∩ (C_pair M l ∪ {targ M r})).Nonempty :=
          ⟨leaf M l, Finset.mem_inter.mpr ⟨(hleaf l).mpr hlt,
            Finset.mem_union_left _ (by simp [C_pair])⟩⟩
        simp only [hne, ↓reduceIte]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one, card_filter_ge]
  simp_rw [hcov]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hlt : l = t
  · simp [hleaf, hlt]
  · have hmem : leaf M l ∈ S1 := (hleaf l).mpr hlt
    simp [hmem, hlt]; ring

lemma xGood_tight_S2 (M : ℕ) (t : Fin M) :
    ∑ i ∈ (Q_set M \ C_pair M t) ∪ G_set M, xGood M t i =
      starF M ((Q_set M \ C_pair M t) ∪ G_set M) := by
  set S2 := (Q_set M \ C_pair M t) ∪ G_set M
  have hhub : hub M ∉ S2 := by simp [S2, C_pair, hub_not_mem_G]
  have hleaf : ∀ l : Fin M, leaf M l ∈ S2 ↔ l ≠ t := by
    intro l
    simp only [S2, Finset.mem_union, Finset.mem_sdiff, leaf_mem_Q, true_and, C_pair,
      Finset.mem_insert, Finset.mem_singleton, not_or, leaf_not_mem_G, or_false]
    exact ⟨fun h hlt => h.2 (congrArg (leaf M) hlt),
           fun h => ⟨(hub_ne_leaf M l).symm, fun heq => h (leaf_injective M heq)⟩⟩
  have htarg : ∀ r : Fin M, targ M r ∈ S2 := fun r => Finset.mem_union_right _ (targ_mem_G M r)
  rw [sum_fin_split M S2 (xGood M t)]
  simp only [hhub, ↓reduceIte, zero_add, htarg, xGood_leaf, xGood_targ]
  unfold starF
  rw [card_inter_Q_split M S2]
  simp only [hhub, ↓reduceIte, zero_add]
  rw [Finset.mul_sum]
  have hcov : ∀ l : Fin M,
      (∑ r ∈ Finset.univ.filter (fun r : Fin M => l.val ≤ r.val),
        if (S2 ∩ (C_pair M l ∪ {targ M r})).Nonempty then (1 : ℝ) else 0) =
      ((M - l.val : ℕ) : ℝ) := by
    intro l
    have h1 : ∀ r ∈ Finset.univ.filter (fun r : Fin M => l.val ≤ r.val),
        (if (S2 ∩ (C_pair M l ∪ {targ M r})).Nonempty then (1 : ℝ) else 0) = 1 := by
      intro r _
      have hne : (S2 ∩ (C_pair M l ∪ {targ M r})).Nonempty :=
        ⟨targ M r, Finset.mem_inter.mpr ⟨htarg r, Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩⟩
      simp only [hne, ↓reduceIte]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one, card_filter_ge]
  simp_rw [hcov]
  have htarg_sum :
      (∑ r : Fin M, if t.val ≤ r.val then W M t else 0) = ((M - t.val : ℕ) : ℝ) * W M t := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_filter_ge]
  rw [htarg_sum]
  have hsplit :
      (∑ l : Fin M, W M l * ((M - l.val : ℕ) : ℝ)) =
      W M t * ((M - t.val : ℕ) : ℝ) +
      ∑ l : Fin M, if l = t then 0 else W M l * ((M - l.val : ℕ) : ℝ) := by
    rw [← Finset.add_sum_erase Finset.univ (fun l => W M l * ((M - l.val : ℕ) : ℝ)) (Finset.mem_univ t)]
    congr 1
    have hr : (∑ l : Fin M, if l = t then (0 : ℝ) else W M l * ((M - l.val : ℕ) : ℝ)) =
        ∑ l : Fin M, if l ≠ t then W M l * ((M - l.val : ℕ) : ℝ) else 0 :=
      Finset.sum_congr rfl fun l _ => by by_cases h : l = t <;> simp [h]
    rw [hr, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext l; simp [Finset.mem_erase]
  rw [hsplit]
  have hL :
      (∑ l : Fin M, if leaf M l ∈ S2 then
        (if l = t then W_top M else W_top M + ((M - l.val : ℕ) : ℝ) * W M l) else 0) =
      (∑ l : Fin M, W_top M * if leaf M l ∈ S2 then (1 : ℝ) else 0) +
      (∑ l : Fin M, if l = t then 0 else W M l * ((M - l.val : ℕ) : ℝ)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hlt : l = t
    · simp [hleaf, hlt]
    · have hmem : leaf M l ∈ S2 := (hleaf l).mpr hlt
      simp [hmem, hlt]; ring
  rw [hL]
  ring

lemma xGood_tight_univ (M : ℕ) (t : Fin M) :
    ∑ i : Fin (2 * M + 1), xGood M t i = starF M Finset.univ := by
  have hS2 := xGood_tight_S2 M t
  have huniv : Finset.univ = ((Q_set M \ C_pair M t) ∪ G_set M) ∪ C_pair M t := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_sdiff, Q_set, G_set,
      Finset.mem_filter, true_and, true_iff]
    by_cases hi : i ∈ C_pair M t
    · exact Or.inr hi
    · by_cases hle : i.val ≤ M
      · exact Or.inl (Or.inl ⟨hle, hi⟩)
      · exact Or.inl (Or.inr (by omega))
  have hdisj : Disjoint ((Q_set M \ C_pair M t) ∪ G_set M) (C_pair M t) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    rcases Finset.mem_union.mp hi1 with h1 | h2
    · exact (Finset.mem_sdiff.mp h1).2 hi2
    · exact Finset.disjoint_left.mp (disjoint_Q_G M) (C_pair_subset_Q M t hi2) h2
  conv_lhs => rw [huniv, Finset.sum_union hdisj, hS2]
  have hCsum : ∑ i ∈ C_pair M t, xGood M t i = 2 * W_top M := by
    rw [C_pair, Finset.sum_pair (hub_ne_leaf M t), xGood_hub, xGood_leaf]
    simp; ring
  rw [hCsum]
  unfold starF
  have hcard :
      ((Finset.univ : Finset (Fin (2 * M + 1))) ∩ Q_set M).card =
      (((Q_set M \ C_pair M t) ∪ G_set M) ∩ Q_set M).card + 2 := by
    have h1 : ((Q_set M \ C_pair M t) ∪ G_set M) ∩ Q_set M = Q_set M \ C_pair M t := by
      ext i
      simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
      constructor
      · rintro ⟨h1 | h2, hQ⟩
        · exact h1
        · exact absurd h2 (Finset.disjoint_left.mp (disjoint_Q_G M) hQ)
      · intro h; exact ⟨Or.inl h, h.1⟩
    rw [Finset.univ_inter, h1]
    have hsub := C_pair_subset_Q M t
    have hCcard : (C_pair M t).card = 2 := Finset.card_pair (hub_ne_leaf M t)
    have hadd := Finset.card_sdiff_add_card_eq_card hsub
    omega
  have hcov_eq : ∀ l : Fin M,
      (∑ r ∈ Finset.univ.filter (fun r : Fin M => l.val ≤ r.val),
        if (((Q_set M \ C_pair M t) ∪ G_set M) ∩ (C_pair M l ∪ {targ M r})).Nonempty
        then (1 : ℝ) else 0) =
      (∑ r ∈ Finset.univ.filter (fun r : Fin M => l.val ≤ r.val),
        if (Finset.univ ∩ (C_pair M l ∪ {targ M r})).Nonempty then (1 : ℝ) else 0) := by
    intro l
    refine Finset.sum_congr rfl fun r _ => ?_
    have hne1 : (((Q_set M \ C_pair M t) ∪ G_set M) ∩ (C_pair M l ∪ {targ M r})).Nonempty :=
      ⟨targ M r, Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (targ_mem_G M r),
        Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩⟩
    have hne2 : (Finset.univ ∩ (C_pair M l ∪ {targ M r})).Nonempty :=
      ⟨targ M r, Finset.mem_inter.mpr ⟨Finset.mem_univ _,
        Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩⟩
    simp only [hne1, hne2, ↓reduceIte]
  simp_rw [hcov_eq]
  have hcardR : (((Finset.univ : Finset (Fin (2 * M + 1))) ∩ Q_set M).card : ℝ) =
      ((((Q_set M \ C_pair M t) ∪ G_set M) ∩ Q_set M).card : ℝ) + 2 := by exact_mod_cast hcard
  rw [hcardR]
  ring

/-- Exact level-set tightness for `xBad M` on any `S` containing the hub (`C_t`, `Q`, `univ`). -/
lemma xBad_tight_of_hub_mem (M : ℕ) (S : Finset (Fin (2 * M + 1))) (hhS : hub M ∈ S) :
    ∑ i ∈ S, xBad M i = starF M S := by
  rw [sum_fin_split M S (xBad M)]
  simp only [hhS, ↓reduceIte, xBad_hub, xBad_leaf, xBad_targ, ite_self, Finset.sum_const_zero,
    add_zero]
  unfold starF
  rw [card_inter_Q_split M S]
  simp only [hhS, ↓reduceIte]
  rw [mul_add, mul_one, Finset.mul_sum]
  have hleaves :
      ∑ l : Fin M, (if leaf M l ∈ S then W_top M else 0) =
      ∑ l : Fin M, W_top M * if leaf M l ∈ S then 1 else 0 := by
    refine Finset.sum_congr rfl fun l _ => ?_
    split_ifs <;> ring
  have hcov :
      ∑ l : Fin M, ((M - l.val : ℕ) : ℝ) * W M l =
      ∑ l : Fin M, W M l *
        ∑ r ∈ Finset.univ.filter (fun r : Fin M => l.val ≤ r.val),
          if (S ∩ (C_pair M l ∪ {targ M r})).Nonempty then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun l _ => ?_
    have h1 : ∀ r ∈ Finset.univ.filter (fun r : Fin M => l.val ≤ r.val),
        (if (S ∩ (C_pair M l ∪ {targ M r})).Nonempty then (1 : ℝ) else 0) = 1 := by
      intro r _
      have hne : (S ∩ (C_pair M l ∪ {targ M r})).Nonempty :=
        ⟨hub M, Finset.mem_inter.mpr ⟨hhS, Finset.mem_union_left _ (by simp [C_pair])⟩⟩
      simp only [hne, ↓reduceIte]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one, card_filter_ge, mul_comm]
  rw [hleaves, ← hcov]
  ring

/-- Posterior means of the binary witness signal `s = decide (v h = V ∧ v q_t = V)`. -/
noncomputable def mu1 (M : ℕ) (ε : ℝ) : ℝ := 1 + (3 / 2) * ε * (1 - pVal M)
noncomputable def mu3 (M : ℕ) (ε : ℝ) : ℝ := 1 + ((3 / 2) * ε * (1 - pVal M)) / (2 - pVal M)

noncomputable def muGood (M : ℕ) (ε : ℝ) (t : Fin M) (i : Fin (2 * M + 1)) : ℝ :=
  if i ∈ Q_set M \ C_pair M t then mu1 M ε
  else if i ∈ (Q_set M \ C_pair M t) ∪ G_set M then vGVal ε
  else mu3 M ε

noncomputable def muBad (M : ℕ) (ε : ℝ) (t : Fin M) (i : Fin (2 * M + 1)) : ℝ :=
  if i ∈ C_pair M t then VVal ε
  else if i ∈ Q_set M then mu1 M ε
  else vGVal ε

lemma mu_order {M : ℕ} (hM : 2 ≤ M) {ε : ℝ} (hε0 : 0 < ε) :
    0 < mu3 M ε ∧ mu3 M ε < vGVal ε ∧ vGVal ε < mu1 M ε ∧ mu1 M ε < VVal ε := by
  have hp0 : 0 < pVal M := pVal_pos hM
  have hp4 : pVal M ≤ 1 / 4 := pVal_le_quarter hM
  have h2p : 0 < 2 - pVal M := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold mu3
    have hnn : 0 ≤ ((3 / 2) * ε * (1 - pVal M)) / (2 - pVal M) :=
      div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hε0.le) (by linarith)) h2p.le
    linarith
  · unfold mu3 vGVal
    have hfrac : ((3 / 2) * ε * (1 - pVal M)) / (2 - pVal M) < (3 / 4) * ε := by
      rw [div_lt_iff₀ h2p]
      nlinarith
    linarith
  · unfold vGVal mu1; nlinarith
  · unfold mu1 VVal; nlinarith

/-- Binary signal function for `π_t`: `true` on `BAD = {v h = V ∧ v q_t = V}`, `false` on `GOOD`. -/
noncomputable def sigFn (M : ℕ) (ε : ℝ) (t : Fin M) (v : Fin (2 * M + 1) → ℝ) : Bool := by
  classical
  exact decide (v (hub M) = VVal ε ∧ v (leaf M t) = VVal ε)

def badEvent (M : ℕ) (ε : ℝ) (t : Fin M) : Set (Fin (2 * M + 1) → ℝ) :=
  {v | v (hub M) = VVal ε ∧ v (leaf M t) = VVal ε}

lemma measurableSet_coord_eq {n : ℕ} (i : Fin n) (c : ℝ) :
    MeasurableSet {v : Fin n → ℝ | v i = c} :=
  measurableSet_eq_fun (measurable_pi_apply i) measurable_const

lemma measurableSet_badEvent (M : ℕ) (ε : ℝ) (t : Fin M) :
    MeasurableSet (badEvent M ε t) :=
  (measurableSet_coord_eq (hub M) (VVal ε)).inter (measurableSet_coord_eq (leaf M t) (VVal ε))

lemma measurable_sigFn (M : ℕ) (ε : ℝ) (t : Fin M) : Measurable (sigFn M ε t) := by
  classical
  intro s _
  have hpre : sigFn M ε t ⁻¹' s =
      (if true ∈ s then badEvent M ε t else ∅) ∪
      (if false ∈ s then (badEvent M ε t)ᶜ else ∅) := by
    ext v
    simp only [Set.mem_preimage, Set.mem_union, sigFn, badEvent]
    by_cases hv : v (hub M) = VVal ε ∧ v (leaf M t) = VVal ε
    · by_cases ht : true ∈ s <;> by_cases hf : false ∈ s <;> simp [ht, hf, hv]
    · by_cases ht : true ∈ s <;> by_cases hf : false ∈ s <;> simp [ht, hf, hv]
  rw [hpre]
  refine MeasurableSet.union ?_ ?_
  · split_ifs
    · exact measurableSet_badEvent M ε t
    · exact MeasurableSet.empty
  · split_ifs
    · exact (measurableSet_badEvent M ε t).compl
    · exact MeasurableSet.empty

lemma priorLaw_badEvent_real {M : ℕ} (hM : 2 ≤ M) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (t : Fin M) :
    (starInstance M hM ε hε0 hε1).priorLaw.real (badEvent M ε t) = (1 - pVal M) ^ 2 := by
  have _ : ∀ i, IsProbabilityMeasure (starMarginal M ε i) := starMarginal_isProb hM ε
  have hp1 : 0 ≤ 1 - pVal M := by linarith [pVal_le_quarter hM]
  unfold Instance.priorLaw starInstance badEvent
  simp only [Measure.real]
  have h := pi_two_coords (starMarginal M ε) (hub_ne_leaf M t) {VVal ε} {VVal ε}
  change (Measure.pi (starMarginal M ε) {v | v (hub M) ∈ ({VVal ε} : Set ℝ) ∧
    v (leaf M t) ∈ ({VVal ε} : Set ℝ)}).toReal = (1 - pVal M) ^ 2
  rw [h, starMarginal_Q_eval_V hε0 (hub_mem_Q M),
      starMarginal_Q_eval_V hε0 (leaf_mem_Q M t),
      ← ENNReal.ofReal_mul hp1, ENNReal.toReal_ofReal (mul_nonneg hp1 hp1)]
  ring

lemma priorLaw_goodEvent_real {M : ℕ} (hM : 2 ≤ M) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (t : Fin M) :
    (starInstance M hM ε hε0 hε1).priorLaw.real (badEvent M ε t)ᶜ =
      2 * pVal M - (pVal M) ^ 2 := by
  have hcompl := probReal_compl_eq_one_sub (μ := (starInstance M hM ε hε0 hε1).priorLaw)
    (measurableSet_badEvent M ε t)
  rw [hcompl, priorLaw_badEvent_real hM hε0 hε1 t]
  ring

lemma setIntegral_coord_Q_prior {M : ℕ} (hM : 2 ≤ M) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {E : Set (Fin (2 * M + 1) → ℝ)} (_hE : MeasurableSet E)
    {i : Fin (2 * M + 1)} (hi : i ∈ Q_set M) :
    let P := (starInstance M hM ε hε0 hε1).priorLaw
    ∫ v in E, v i ∂P =
      1 * P.real (E ∩ {v | v i = 1}) + VVal ε * P.real (E ∩ {v | v i = VVal ε}) := by
  intro P
  have _ : ∀ k, IsProbabilityMeasure (starMarginal M ε k) := starMarginal_isProb hM ε
  have h1 : MeasurableSet {v : Fin (2 * M + 1) → ℝ | v i = 1} := measurableSet_coord_eq i 1
  have hV : MeasurableSet {v : Fin (2 * M + 1) → ℝ | v i = VVal ε} :=
    measurableSet_coord_eq i (VVal ε)
  have hae : ∀ᵐ v ∂P, v i = 1 ∨ v i = VVal ε := by
    have hmap : P.map (fun v => v i) = starMarginal M ε i :=
      (measurePreserving_eval (starMarginal M ε) i).map_eq
    have hsupp : ∀ᵐ y ∂(P.map (fun v => v i)), y = 1 ∨ y = VVal ε := by
      rw [hmap]; exact starMarginal_Q_ae_two_point ε hi
    exact ae_of_ae_map (measurable_pi_apply i).aemeasurable hsupp
  have hne : (1 : ℝ) ≠ VVal ε := ne_of_lt (VVal_gt_one hε0)
  have hcongr :
      (fun v : Fin (2 * M + 1) → ℝ => v i) =ᵐ[P.restrict E]
      fun v =>
        ({v | v i = 1}).indicator (fun _ => (1 : ℝ)) v +
        ({v | v i = VVal ε}).indicator (fun _ => VVal ε) v := by
    filter_upwards [ae_restrict_of_ae hae] with v hv
    rcases hv with h | h
    · simp [h, hne]
    · simp [h, hne.symm]
  have hint1 : Integrable (({v : Fin (2 * M + 1) → ℝ | v i = 1}).indicator (fun _ => (1 : ℝ)))
      (P.restrict E) := (integrable_const 1).indicator h1
  have hintV : Integrable (({v : Fin (2 * M + 1) → ℝ | v i = VVal ε}).indicator (fun _ => VVal ε))
      (P.restrict E) := (integrable_const (VVal ε)).indicator hV
  rw [integral_congr_ae hcongr, integral_add hint1 hintV,
      integral_indicator h1, integral_indicator hV,
      setIntegral_const, setIntegral_const,
      measureReal_restrict_apply h1, measureReal_restrict_apply hV,
      Set.inter_comm _ E, Set.inter_comm _ E]
  simp [smul_eq_mul, mul_comm]

lemma priorLaw_setIntegral_bad {M : ℕ} (hM : 2 ≤ M) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (t : Fin M) (i : Fin (2 * M + 1)) :
    let P := (starInstance M hM ε hε0 hε1).priorLaw
    ∫ v in badEvent M ε t, v i ∂P = muBad M ε t i * P.real (badEvent M ε t) := by
  intro P
  have _ : ∀ k, IsProbabilityMeasure (starMarginal M ε k) := starMarginal_isProb hM ε
  have hp0 : 0 ≤ pVal M := (pVal_pos hM).le
  have hp1 : 0 ≤ 1 - pVal M := by linarith [pVal_le_quarter hM]
  have hbad := priorLaw_badEvent_real hM hε0 hε1 t
  by_cases hiQ : i ∈ Q_set M
  · rw [setIntegral_coord_Q_prior hM hε0 hε1 (measurableSet_badEvent M ε t) hiQ]
    by_cases hiC : i ∈ C_pair M t
    · have hsub : badEvent M ε t ⊆ {v | v i = VVal ε} := by
        intro v hv
        simp only [C_pair, Finset.mem_insert, Finset.mem_singleton] at hiC
        rcases hiC with rfl | rfl
        · exact hv.1
        · exact hv.2
      have hdisj : badEvent M ε t ∩ {v | v i = 1} = ∅ := by
        ext v
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro hv hv1
        have hvV : v i = VVal ε := hsub hv
        linarith [VVal_gt_one hε0]
      have hinterV : badEvent M ε t ∩ {v | v i = VVal ε} = badEvent M ε t :=
        Set.inter_eq_left.mpr hsub
      rw [hdisj, hinterV, measureReal_empty, mul_zero, zero_add]
      simp [muBad, hiC, P]
    · have hih : hub M ≠ i := fun h => hiC (by rw [← h]; simp [C_pair])
      have hiq : leaf M t ≠ i := fun h => hiC (by rw [← h]; simp [C_pair])
      have hm1 : P.real (badEvent M ε t ∩ {v | v i = 1}) = (1 - pVal M) ^ 2 * pVal M := by
        have heq : badEvent M ε t ∩ {v | v i = 1} =
            {v | v (hub M) ∈ ({VVal ε} : Set ℝ) ∧ v (leaf M t) ∈ ({VVal ε} : Set ℝ) ∧
              v i ∈ ({1} : Set ℝ)} := by
          ext v; simp [badEvent, and_assoc]
        rw [heq, Measure.real]
        change (Measure.pi (starMarginal M ε) _).toReal = _
        rw [pi_three_coords (starMarginal M ε) (hub_ne_leaf M t) hih hiq,
            starMarginal_Q_eval_V hε0 (hub_mem_Q M),
            starMarginal_Q_eval_V hε0 (leaf_mem_Q M t),
            starMarginal_Q_eval_one hε0 hiQ,
            ← ENNReal.ofReal_mul hp1, ← ENNReal.ofReal_mul (mul_nonneg hp1 hp1),
            ENNReal.toReal_ofReal (by positivity)]
        ring
      have hmV : P.real (badEvent M ε t ∩ {v | v i = VVal ε}) = (1 - pVal M) ^ 2 * (1 - pVal M) := by
        have heq : badEvent M ε t ∩ {v | v i = VVal ε} =
            {v | v (hub M) ∈ ({VVal ε} : Set ℝ) ∧ v (leaf M t) ∈ ({VVal ε} : Set ℝ) ∧
              v i ∈ ({VVal ε} : Set ℝ)} := by
          ext v; simp [badEvent, and_assoc]
        rw [heq, Measure.real]
        change (Measure.pi (starMarginal M ε) _).toReal = _
        rw [pi_three_coords (starMarginal M ε) (hub_ne_leaf M t) hih hiq,
            starMarginal_Q_eval_V hε0 (hub_mem_Q M),
            starMarginal_Q_eval_V hε0 (leaf_mem_Q M t),
            starMarginal_Q_eval_V hε0 hiQ,
            ← ENNReal.ofReal_mul hp1, ← ENNReal.ofReal_mul (mul_nonneg hp1 hp1),
            ENNReal.toReal_ofReal (by positivity)]
        ring
      rw [hm1, hmV, hbad]
      simp only [muBad, hiC, hiQ, ↓reduceIte, mu1, VVal]
      ring
  · have hiG : i ∈ G_set M := by
      simp only [Q_set, G_set, Finset.mem_filter, Finset.mem_univ, true_and] at hiQ ⊢
      omega
    have hiC : i ∉ C_pair M t := fun h => hiQ (C_pair_subset_Q M t h)
    have hae : ∀ᵐ v ∂P, v i = vGVal ε := by
      have hmap : P.map (fun v => v i) = starMarginal M ε i :=
        (measurePreserving_eval (starMarginal M ε) i).map_eq
      have hsupp : ∀ᵐ y ∂(P.map (fun v => v i)), y = vGVal ε := by
        rw [hmap]; exact starMarginal_G_ae_eq ε hiG
      exact ae_of_ae_map (measurable_pi_apply i).aemeasurable hsupp
    rw [setIntegral_congr_ae (measurableSet_badEvent M ε t) (hae.mono fun v hv _ => hv),
        setIntegral_const]
    simp [muBad, hiC, hiQ, smul_eq_mul, mul_comm]

lemma priorLaw_setIntegral_good {M : ℕ} (hM : 2 ≤ M) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (t : Fin M) (i : Fin (2 * M + 1)) :
    let P := (starInstance M hM ε hε0 hε1).priorLaw
    ∫ v in (badEvent M ε t)ᶜ, v i ∂P = muGood M ε t i * P.real (badEvent M ε t)ᶜ := by
  intro P
  have _ : ∀ k, IsProbabilityMeasure (starMarginal M ε k) := starMarginal_isProb hM ε
  have hp0 : 0 < pVal M := pVal_pos hM
  have hp1 : 0 ≤ 1 - pVal M := by linarith [pVal_le_quarter hM]
  have h2p : 2 - pVal M ≠ 0 := by linarith [pVal_le_quarter hM]
  have hbad := priorLaw_badEvent_real hM hε0 hε1 t
  have hgood := priorLaw_goodEvent_real hM hε0 hε1 t
  have hE : MeasurableSet (badEvent M ε t) := measurableSet_badEvent M ε t
  by_cases hiQ : i ∈ Q_set M
  · have hinter_compl : ∀ (A : Set (Fin (2 * M + 1) → ℝ)), MeasurableSet A →
        P.real ((badEvent M ε t)ᶜ ∩ A) = P.real A - P.real (badEvent M ε t ∩ A) := by
      intro A hA
      have hd : Disjoint (badEvent M ε t ∩ A) ((badEvent M ε t)ᶜ ∩ A) :=
        Set.disjoint_left.mpr fun _ h1 h2 => h2.1 h1.1
      have hu : (badEvent M ε t ∩ A) ∪ ((badEvent M ε t)ᶜ ∩ A) = A := by
        ext v; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]; tauto
      have hadd := measureReal_union (μ := P) hd (hE.compl.inter hA)
      rw [hu] at hadd
      linarith
    have h1_meas : MeasurableSet {v : Fin (2 * M + 1) → ℝ | v i = 1} := measurableSet_coord_eq i 1
    have hV_meas : MeasurableSet {v : Fin (2 * M + 1) → ℝ | v i = VVal ε} :=
      measurableSet_coord_eq i (VVal ε)
    have hP1 : P.real {v | v i = 1} = pVal M := by
      rw [Measure.real]
      change (Measure.pi (starMarginal M ε) {v | v i ∈ ({1} : Set ℝ)}).toReal = pVal M
      rw [pi_coord_eq, starMarginal_Q_eval_one hε0 hiQ, ENNReal.toReal_ofReal hp0.le]
    have hPV : P.real {v | v i = VVal ε} = 1 - pVal M := by
      rw [Measure.real]
      change (Measure.pi (starMarginal M ε) {v | v i ∈ ({VVal ε} : Set ℝ)}).toReal = 1 - pVal M
      rw [pi_coord_eq, starMarginal_Q_eval_V hε0 hiQ, ENNReal.toReal_ofReal hp1]
    rw [setIntegral_coord_Q_prior hM hε0 hε1 hE.compl hiQ,
        hinter_compl _ h1_meas, hinter_compl _ hV_meas, hP1, hPV]
    by_cases hiC : i ∈ C_pair M t
    · have hsub : badEvent M ε t ⊆ {v | v i = VVal ε} := by
        intro v hv
        simp only [C_pair, Finset.mem_insert, Finset.mem_singleton] at hiC
        rcases hiC with rfl | rfl
        · exact hv.1
        · exact hv.2
      have hdisj : badEvent M ε t ∩ {v | v i = 1} = ∅ := by
        ext v
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro hv hv1
        have hvV : v i = VVal ε := hsub hv
        linarith [VVal_gt_one hε0]
      have hinterV : badEvent M ε t ∩ {v | v i = VVal ε} = badEvent M ε t :=
        Set.inter_eq_left.mpr hsub
      rw [hdisj, hinterV, measureReal_empty, hbad, hgood]
      have hnotS1 : i ∉ Q_set M \ C_pair M t := by simp [hiC]
      have hnotG : i ∉ G_set M := Finset.disjoint_left.mp (disjoint_Q_G M) hiQ
      have hnotS2 : i ∉ (Q_set M \ C_pair M t) ∪ G_set M := by simp [hnotS1, hnotG]
      simp only [muGood, hnotS1, hnotS2, ↓reduceIte, mu3, VVal]
      field_simp [h2p]
      ring
    · have hih : hub M ≠ i := fun h => hiC (by rw [← h]; simp [C_pair])
      have hiq : leaf M t ≠ i := fun h => hiC (by rw [← h]; simp [C_pair])
      have hm1 : P.real (badEvent M ε t ∩ {v | v i = 1}) = (1 - pVal M) ^ 2 * pVal M := by
        have heq : badEvent M ε t ∩ {v | v i = 1} =
            {v | v (hub M) ∈ ({VVal ε} : Set ℝ) ∧ v (leaf M t) ∈ ({VVal ε} : Set ℝ) ∧
              v i ∈ ({1} : Set ℝ)} := by
          ext v; simp [badEvent, and_assoc]
        rw [heq, Measure.real]
        change (Measure.pi (starMarginal M ε) _).toReal = _
        rw [pi_three_coords (starMarginal M ε) (hub_ne_leaf M t) hih hiq,
            starMarginal_Q_eval_V hε0 (hub_mem_Q M),
            starMarginal_Q_eval_V hε0 (leaf_mem_Q M t),
            starMarginal_Q_eval_one hε0 hiQ,
            ← ENNReal.ofReal_mul hp1, ← ENNReal.ofReal_mul (mul_nonneg hp1 hp1),
            ENNReal.toReal_ofReal (by positivity)]
        ring
      have hmV : P.real (badEvent M ε t ∩ {v | v i = VVal ε}) = (1 - pVal M) ^ 2 * (1 - pVal M) := by
        have heq : badEvent M ε t ∩ {v | v i = VVal ε} =
            {v | v (hub M) ∈ ({VVal ε} : Set ℝ) ∧ v (leaf M t) ∈ ({VVal ε} : Set ℝ) ∧
              v i ∈ ({VVal ε} : Set ℝ)} := by
          ext v; simp [badEvent, and_assoc]
        rw [heq, Measure.real]
        change (Measure.pi (starMarginal M ε) _).toReal = _
        rw [pi_three_coords (starMarginal M ε) (hub_ne_leaf M t) hih hiq,
            starMarginal_Q_eval_V hε0 (hub_mem_Q M),
            starMarginal_Q_eval_V hε0 (leaf_mem_Q M t),
            starMarginal_Q_eval_V hε0 hiQ,
            ← ENNReal.ofReal_mul hp1, ← ENNReal.ofReal_mul (mul_nonneg hp1 hp1),
            ENNReal.toReal_ofReal (by positivity)]
        ring
      rw [hm1, hmV, hgood]
      have hmemS1 : i ∈ Q_set M \ C_pair M t := Finset.mem_sdiff.mpr ⟨hiQ, hiC⟩
      simp only [muGood, hmemS1, ↓reduceIte, mu1, VVal]
      ring
  · have hiG : i ∈ G_set M := by
      simp only [Q_set, G_set, Finset.mem_filter, Finset.mem_univ, true_and] at hiQ ⊢
      omega
    have hnotS1 : i ∉ Q_set M \ C_pair M t := fun h => hiQ (Finset.mem_sdiff.mp h).1
    have hmemS2 : i ∈ (Q_set M \ C_pair M t) ∪ G_set M := Finset.mem_union_right _ hiG
    have hae : ∀ᵐ v ∂P, v i = vGVal ε := by
      have hmap : P.map (fun v => v i) = starMarginal M ε i :=
        (measurePreserving_eval (starMarginal M ε) i).map_eq
      have hsupp : ∀ᵐ y ∂(P.map (fun v => v i)), y = vGVal ε := by
        rw [hmap]; exact starMarginal_G_ae_eq ε hiG
      exact ae_of_ae_map (measurable_pi_apply i).aemeasurable hsupp
    rw [setIntegral_congr_ae hE.compl (hae.mono fun v hv _ => hv), setIntegral_const]
    simp [muGood, hnotS1, hmemS2, smul_eq_mul, mul_comm]

/-- Signal σ-algebra generated by the binary signal `sigFn M ε t`. -/
noncomputable abbrev sigMeasSpace (M : ℕ) (ε : ℝ) (t : Fin M) :
    MeasurableSpace (Fin (2 * M + 1) → ℝ) :=
  MeasurableSpace.comap (sigFn M ε t) inferInstance

/-- Witness allocation map `v ↦ if sigFn M ε t v then xBad M else xGood M t`. -/
noncomputable def witnessAlloc (M : ℕ) (ε : ℝ) (t : Fin M) (v : Fin (2 * M + 1) → ℝ) :
    Fin (2 * M + 1) → ℝ :=
  if sigFn M ε t v then xBad M else xGood M t

lemma sigMeasSpace_le (M : ℕ) (ε : ℝ) (t : Fin M) :
    sigMeasSpace M ε t ≤ (inferInstance : MeasurableSpace (Fin (2 * M + 1) → ℝ)) :=
  (measurable_sigFn M ε t).comap_le

lemma measurable_witnessAlloc_sig (M : ℕ) (ε : ℝ) (t : Fin M) :
    @Measurable _ _ (sigMeasSpace M ε t) inferInstance (witnessAlloc M ε t) := by
  have h1 : @Measurable (Fin (2 * M + 1) → ℝ) Bool (sigMeasSpace M ε t) inferInstance (sigFn M ε t) :=
    comap_measurable (sigFn M ε t)
  have h2 : Measurable (fun b : Bool => if b then xBad M else xGood M t) :=
    measurable_of_countable _
  exact h2.comp h1

lemma measurable_witnessAlloc (M : ℕ) (ε : ℝ) (t : Fin M) :
    Measurable (witnessAlloc M ε t) :=
  (measurable_witnessAlloc_sig M ε t).mono (sigMeasSpace_le M ε t) le_rfl

lemma witnessAlloc_mem_polymatroid (M : ℕ) (ε : ℝ) (t : Fin M) (v : Fin (2 * M + 1) → ℝ) :
    witnessAlloc M ε t v ∈ Polymatroid (starSubmodular M) := by
  unfold witnessAlloc
  split_ifs
  · exact xBad_mem_polymatroid M
  · exact xGood_mem_polymatroid M t

/-- Base `JointPolicy` for the witness `π_t` on `I(M, ε)`. -/
noncomputable def starWitnessJointPolicy (M : ℕ) (hM : 2 ≤ M) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (t : Fin M) : JointPolicy (starInstance M hM ε hε0 hε1) where
  Ω := Fin (2 * M + 1) → ℝ
  mΩ := inferInstance
  μ := (starInstance M hM ε hε0 hε1).priorLaw
  hProb := inferInstance
  v := id
  hv_meas := measurable_id
  hv_law := Measure.map_id
  mS := sigMeasSpace M ε t
  hmS := sigMeasSpace_le M ε t
  x := witnessAlloc M ε t
  hx_meas := measurable_witnessAlloc M ε t
  hx_feas := Filter.Eventually.of_forall (witnessAlloc_mem_polymatroid M ε t)

lemma starWitness_postMean {M : ℕ} (hM : 2 ≤ M) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (t : Fin M) (i : Fin (2 * M + 1)) :
    let P := (starInstance M hM ε hε0 hε1).priorLaw
    (starWitnessJointPolicy M hM ε hε0 hε1 t).postMean i =ᵐ[P]
      fun v => if sigFn M ε t v then muBad M ε t i else muGood M ε t i := by
  intro P
  have hmS := sigMeasSpace_le M ε t
  have : IsFiniteMeasure (P.trim hmS) := isFiniteMeasure_trim hmS
  have hint_v : Integrable (fun v : Fin (2 * M + 1) → ℝ => v i) P :=
    (starWitnessJointPolicy M hM ε hε0 hε1 t).integrable_v i
  have hint_g : Integrable (fun v => if sigFn M ε t v then muBad M ε t i else muGood M ε t i) P := by
    have hmeas_g : Measurable (fun v => if sigFn M ε t v then muBad M ε t i else muGood M ε t i) :=
      (measurable_of_countable (fun b : Bool => if b then muBad M ε t i else muGood M ε t i)).comp
        (measurable_sigFn M ε t)
    refine Integrable.of_bound hmeas_g.aestronglyMeasurable
      (max |muBad M ε t i| |muGood M ε t i|) (Filter.Eventually.of_forall fun v => ?_)
    rw [Real.norm_eq_abs]
    split_ifs
    · exact le_max_left _ _
    · exact le_max_right _ _
  change P[fun v : Fin (2 * M + 1) → ℝ => v i | sigMeasSpace M ε t] =ᵐ[P] _
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hmS hint_v (fun _ _ _ => hint_g.integrableOn) ?_ ?_
  · intro s hs _
    rcases hs with ⟨T, -, rfl⟩
    have hE : MeasurableSet (badEvent M ε t) := measurableSet_badEvent M ε t
    have hpre_true : sigFn M ε t ⁻¹' {true} = badEvent M ε t := by
      ext v; classical simp [sigFn, badEvent]
    have hpre_false : sigFn M ε t ⁻¹' {false} = (badEvent M ε t)ᶜ := by
      ext v; classical simp [sigFn, badEvent]
    have hbad_eq :
        ∫ v in badEvent M ε t, (if sigFn M ε t v then muBad M ε t i else muGood M ε t i) ∂P =
        ∫ v in badEvent M ε t, v i ∂P := by
      rw [priorLaw_setIntegral_bad hM hε0 hε1 t i]
      have hcongr :
          (fun v => if sigFn M ε t v then muBad M ε t i else muGood M ε t i) =ᵐ[P.restrict (badEvent M ε t)]
          fun _ => muBad M ε t i := by
        refine (ae_restrict_mem hE).mono fun v hv => ?_
        have ht : sigFn M ε t v = true := by classical simp [sigFn, badEvent] at hv ⊢; exact hv
        simp [ht]
      rw [integral_congr_ae hcongr, setIntegral_const, smul_eq_mul, mul_comm]
    have hgood_eq :
        ∫ v in (badEvent M ε t)ᶜ, (if sigFn M ε t v then muBad M ε t i else muGood M ε t i) ∂P =
        ∫ v in (badEvent M ε t)ᶜ, v i ∂P := by
      rw [priorLaw_setIntegral_good hM hε0 hε1 t i]
      have hcongr :
          (fun v => if sigFn M ε t v then muBad M ε t i else muGood M ε t i) =ᵐ[P.restrict (badEvent M ε t)ᶜ]
          fun _ => muGood M ε t i := by
        refine (ae_restrict_mem hE.compl).mono fun v hv => ?_
        have hf : sigFn M ε t v = false := by classical simp [sigFn, badEvent] at hv ⊢; exact hv
        simp [hf]
      rw [integral_congr_ae hcongr, setIntegral_const, smul_eq_mul, mul_comm]
    by_cases hT : true ∈ T <;> by_cases hF : false ∈ T
    · have hTu : T = Set.univ := by ext b; cases b <;> simp [hT, hF]
      rw [hTu, Set.preimage_univ]
      have hu : (Set.univ : Set (Fin (2 * M + 1) → ℝ)) = badEvent M ε t ∪ (badEvent M ε t)ᶜ :=
        (Set.union_compl_self _).symm
      have hd : Disjoint (badEvent M ε t) (badEvent M ε t)ᶜ := disjoint_compl_right
      rw [hu, setIntegral_union hd hE.compl hint_g.integrableOn hint_g.integrableOn,
          setIntegral_union hd hE.compl hint_v.integrableOn hint_v.integrableOn,
          hbad_eq, hgood_eq]
    · have hTs : T = {true} := by ext b; cases b <;> simp [hT, hF]
      rw [hTs, hpre_true, hbad_eq]
    · have hTs : T = {false} := by ext b; cases b <;> simp [hT, hF]
      rw [hTs, hpre_false, hgood_eq]
    · have hTe : T = ∅ := by ext b; cases b <;> simp [hT, hF]
      rw [hTe, Set.preimage_empty, setIntegral_empty, setIntegral_empty]
  · have hmeas_mS : @Measurable _ _ (sigMeasSpace M ε t) inferInstance
        (fun v => if sigFn M ε t v then muBad M ε t i else muGood M ε t i) := by
      have h1 : @Measurable (Fin (2 * M + 1) → ℝ) Bool (sigMeasSpace M ε t) inferInstance (sigFn M ε t) :=
        comap_measurable (sigFn M ε t)
      have h2 : Measurable (fun b : Bool => if b then muBad M ε t i else muGood M ε t i) :=
        measurable_of_countable _
      exact h2.comp h1
    exact hmeas_mS.stronglyMeasurable.aestronglyMeasurable

/-- Construct the exact-selection witness policy `π_t` on `I(M, ε)`. -/
noncomputable def starWitnessPolicy (M : ℕ) (hM : 2 ≤ M) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (t : Fin M) : ExactPolicy (starInstance M hM ε hε0 hε1) where
  toJointPolicy := starWitnessJointPolicy M hM ε hε0 hε1 t
  hx_no_peek := fun i => by
    have hsup : sigMeasSpace M ε t ⊔ MeasurableSpace.comap (witnessAlloc M ε t) inferInstance =
        sigMeasSpace M ε t :=
      sup_eq_left.mpr (measurable_witnessAlloc_sig M ε t).comap_le
    change (starInstance M hM ε hε0 hε1).priorLaw[fun v => v i |
      sigMeasSpace M ε t ⊔ MeasurableSpace.comap (witnessAlloc M ε t) inferInstance] =ᵐ[_] _
    rw [hsup]
    exact Filter.EventuallyEq.rfl
  hOpt := by
    have hall : ∀ᵐ v ∂(starInstance M hM ε hε0 hε1).priorLaw,
        ∀ i, (starWitnessJointPolicy M hM ε hε0 hε1 t).postMean i v =
          if sigFn M ε t v then muBad M ε t i else muGood M ε t i :=
      ae_all_iff.mpr (starWitness_postMean hM hε0 hε1 t)
    filter_upwards [hall] with v hv
    have hfun : (fun i => (starWitnessJointPolicy M hM ε hε0 hε1 t).postMean i v) =
        fun i => if sigFn M ε t v then muBad M ε t i else muGood M ε t i :=
      funext hv
    rw [hfun]
    have hord := mu_order hM hε0
    change IsPolymatroidMax (starSubmodular M) _ (witnessAlloc M ε t v)
    unfold witnessAlloc
    by_cases hs : sigFn M ε t v = true
    · simp only [hs, ↓reduceIte]
      refine polymatroid_max_three_level (starSubmodular M) (C_pair_subset_Q M t)
        hord.2.2.2.le hord.2.2.1.le (vGVal_pos hε0).le
        (fun i => rfl) (xBad_mem_polymatroid M)
        (xBad_tight_of_hub_mem M (C_pair M t) (by simp [C_pair]))
        (xBad_tight_of_hub_mem M (Q_set M) (hub_mem_Q M))
        (xBad_tight_of_hub_mem M Finset.univ (Finset.mem_univ _))
    · have hsf : sigFn M ε t v = false := Bool.eq_false_iff.mpr hs
      simp only [hsf, Bool.false_eq_true, ↓reduceIte]
      refine polymatroid_max_three_level (starSubmodular M) Finset.subset_union_left
        hord.2.2.1.le hord.2.1.le hord.1.le
        (fun i => rfl) (xGood_mem_polymatroid M t)
        (xGood_tight_S1 M t) (xGood_tight_S2 M t) (xGood_tight_univ M t)

/-- Lemma 3: Exact-selection lower bound `B_{t+1} ≥ (1 + 3ε/4)(2p - p²) W_t > 0`. -/
lemma star_B_lower_bound {M : ℕ} (hM : 2 ≤ M) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (t : Fin M) :
    vGVal ε * (2 * pVal M - (pVal M) ^ 2) * W M t ≤
      B_k (starInstance M hM ε hε0 hε1) (t.val + 1) := by
  let I := starInstance M hM ε hε0 hε1
  let π := starWitnessPolicy M hM ε hε0 hε1 t
  have _ : ∀ k, IsProbabilityMeasure (starMarginal M ε k) := starMarginal_isProb hM ε
  have hle_n : t.val + 1 ≤ 2 * M + 1 := by omega
  refine le_trans ?_ (le_csSup (exactPolicy_L_k_bddAbove I hle_n) ⟨π, rfl⟩)
  let Z : Finset (Fin (2 * M + 1)) :=
    (Finset.univ.filter (fun r : Fin M => r.val < t.val)).image (targ M)
  have hZcard : Z.card < t.val + 1 := by
    rw [Finset.card_image_of_injective _ (targ_injective M), card_filter_lt]
    omega
  have hU0 : ∀ i, 0 ≤ π.toJointPolicy.utility i := by
    intro i
    change 0 ≤ ∫ v : Fin (2 * M + 1) → ℝ, v i * witnessAlloc M ε t v i ∂I.priorLaw
    refine integral_nonneg_of_ae ?_
    filter_upwards [π.toJointPolicy.ae_v_mem_Icc i, π.hx_feas] with v hv hx
    have hv1 : 1 ≤ v i := hv.1
    exact mul_nonneg (by linarith [hv1]) (hx.1 i)
  have hUc : ∀ j, j ∉ Z → vGVal ε * (2 * pVal M - (pVal M) ^ 2) * W M t ≤ π.toJointPolicy.utility j := by
    intro j hjZ
    by_cases hjQ : j ∈ Q_set M
    · have hW_ge : ∀ v : Fin (2 * M + 1) → ℝ, W_top M ≤ witnessAlloc M ε t v j := by
        intro v
        unfold witnessAlloc
        have hle : j.val ≤ M := (Finset.mem_filter.mp hjQ).2
        split_ifs
        · unfold xBad
          split_ifs
          · linarith [Finset.sum_nonneg fun l (_ : l ∈ Finset.univ) =>
              mul_nonneg (Nat.cast_nonneg (M - l.val)) (W_pos M l).le]
          · exact le_rfl
        · unfold xGood
          split_ifs with h0
          · exact le_rfl
          · dsimp only
            split_ifs
            · exact le_rfl
            · linarith [mul_nonneg (Nat.cast_nonneg (M - (j.val - 1))) (W_pos M ⟨j.val - 1, by omega⟩).le]
      have hge_top : W_top M ≤ π.toJointPolicy.utility j := by
        change W_top M ≤ ∫ v : Fin (2 * M + 1) → ℝ, v j * witnessAlloc M ε t v j ∂I.priorLaw
        have hae : (fun _ => W_top M) ≤ᵐ[I.priorLaw]
            fun v => v j * witnessAlloc M ε t v j := by
          filter_upwards [π.toJointPolicy.ae_v_mem_Icc j] with v hv
          have hv1 : 1 ≤ v j := hv.1
          calc W_top M = 1 * W_top M := (one_mul _).symm
            _ ≤ v j * witnessAlloc M ε t v j :=
              mul_le_mul hv1 (hW_ge v) (W_top_pos M).le (by linarith [hv1])
        calc W_top M = ∫ _ : Fin (2 * M + 1) → ℝ, W_top M ∂I.priorLaw := by simp
          _ ≤ ∫ v, v j * witnessAlloc M ε t v j ∂I.priorLaw :=
            integral_mono_ae (integrable_const _) (π.toJointPolicy.integrable_vx j) hae
      have hcoeff : vGVal ε * (2 * pVal M - (pVal M) ^ 2) ≤ 1 := by
        have hp0 : 0 < pVal M := pVal_pos hM
        have hp4 : pVal M ≤ 1 / 4 := pVal_le_quarter hM
        have hvle : vGVal ε ≤ 7 / 4 := by unfold vGVal; linarith
        have hv0 : 0 ≤ vGVal ε := (vGVal_pos hε0).le
        have hple : 2 * pVal M - (pVal M) ^ 2 ≤ 1 / 2 := by nlinarith
        nlinarith
      calc vGVal ε * (2 * pVal M - (pVal M) ^ 2) * W M t
          ≤ 1 * W_top M := mul_le_mul hcoeff (W_le_W_top M t) (W_pos M t).le (by norm_num)
        _ = W_top M := one_mul _
        _ ≤ π.toJointPolicy.utility j := hge_top
    · have hjG : j ∈ G_set M := by
        simp only [Q_set, G_set, Finset.mem_filter, Finset.mem_univ, true_and] at hjQ ⊢
        omega
      have hval_gt : M < j.val := (Finset.mem_filter.mp hjG).2
      let r : Fin M := ⟨j.val - (M + 1), by omega⟩
      have hj_eq : j = targ M r := Fin.ext (by simp [targ, r]; omega)
      have htr : t.val ≤ r.val := by
        by_contra hlt
        push Not at hlt
        apply hjZ
        rw [hj_eq]
        exact Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
      rw [hj_eq]
      have hx_eq : ∀ v : Fin (2 * M + 1) → ℝ,
          witnessAlloc M ε t v (targ M r) =
          ((badEvent M ε t)ᶜ).indicator (fun _ => W M t) v := by
        intro v
        unfold witnessAlloc
        by_cases hv : v ∈ badEvent M ε t
        · have hs : sigFn M ε t v = true := by classical simp [sigFn, badEvent] at hv ⊢; exact hv
          simp only [hs, ↓reduceIte, xBad_targ]
          rw [Set.indicator_of_notMem (by simpa using hv)]
        · have hs : sigFn M ε t v = false := by classical simp [sigFn, badEvent] at hv ⊢; exact hv
          simp only [hs, Bool.false_eq_true, ↓reduceIte, xGood_targ, htr]
          rw [Set.indicator_of_mem hv]
      have hv_ae : ∀ᵐ v ∂I.priorLaw, v (targ M r) = vGVal ε := by
        have hmap : I.priorLaw.map (fun v => v (targ M r)) = starMarginal M ε (targ M r) :=
          (measurePreserving_eval (starMarginal M ε) (targ M r)).map_eq
        have hsupp : ∀ᵐ y ∂(I.priorLaw.map (fun v => v (targ M r))), y = vGVal ε := by
          rw [hmap]; exact starMarginal_G_ae_eq ε (targ_mem_G M r)
        exact ae_of_ae_map (measurable_pi_apply (targ M r)).aemeasurable hsupp
      have hcongr :
          (fun v : Fin (2 * M + 1) → ℝ => v (targ M r) * witnessAlloc M ε t v (targ M r)) =ᵐ[I.priorLaw]
          ((badEvent M ε t)ᶜ).indicator (fun _ => vGVal ε * W M t) := by
        filter_upwards [hv_ae] with v hv
        rw [hv, hx_eq v]
        by_cases hmem : v ∈ (badEvent M ε t)ᶜ <;> simp [hmem]
      change vGVal ε * (2 * pVal M - (pVal M) ^ 2) * W M t ≤
        ∫ v : Fin (2 * M + 1) → ℝ, v (targ M r) * witnessAlloc M ε t v (targ M r) ∂I.priorLaw
      rw [integral_congr_ae hcongr, integral_indicator (measurableSet_badEvent M ε t).compl,
          setIntegral_const, smul_eq_mul, priorLaw_goodEvent_real hM hε0 hε1 t]
      ring_nf; exact le_rfl
  exact le_L_k_of_bad_card hle_n hZcard hU0 hUc

/-! Section 5: Lemma 4 — Universal Allocation Upper Bound on `G` -/

lemma geom_tail_bound {M : ℕ} (hM : 2 ≤ M) (k : ℕ) :
    (M : ℝ) * ∑ j ∈ Finset.range k, (baseB M) ^ (j + 1) ≤
      (pVal M / (M : ℝ)) * (baseB M) ^ (k + 1) := by
  have hsum : (baseB M - 1) * ∑ j ∈ Finset.range k, (baseB M) ^ (j + 1) ≤ (baseB M) ^ (k + 1) := by
    induction k with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, mul_zero, zero_add, pow_one]
      linarith [baseB_gt_one hM]
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add]
      have hstep : (baseB M - 1) * (baseB M) ^ (k + 1) =
          (baseB M) ^ (k + 2) - (baseB M) ^ (k + 1) := by ring
      linarith
  have hBm1 : baseB M - 1 = (M : ℝ) ^ 4 := by unfold baseB; ring
  have hMpos : (0 : ℝ) < M := by positivity
  rw [hBm1] at hsum
  have hdiv : ∑ j ∈ Finset.range k, (baseB M) ^ (j + 1) ≤ (baseB M) ^ (k + 1) / (M : ℝ) ^ 4 :=
    (le_div_iff₀ (by positivity)).mpr (by linarith)
  calc (M : ℝ) * ∑ j ∈ Finset.range k, (baseB M) ^ (j + 1)
      ≤ (M : ℝ) * ((baseB M) ^ (k + 1) / (M : ℝ) ^ 4) :=
        mul_le_mul_of_nonneg_left hdiv hMpos.le
    _ = (pVal M / (M : ℝ)) * (baseB M) ^ (k + 1) := by
        unfold pVal; field_simp

/-- Exact contraction bound `f(H ∪ S_t) - f(H) ≤ W_t (1{C_t ∩ H = ∅} + p / M)` for `H ⊆ Q`. -/
lemma starF_diff_targPrefix_le {M : ℕ} (hM : 2 ≤ M) (H : Finset (Fin (2 * M + 1)))
    (hHQ : H ⊆ Q_set M) (t : Fin M) :
    starF M (H ∪ targPrefix M t) - starF M H ≤
      W M t * ((if Disjoint H (C_pair M t) then (1 : ℝ) else 0) + pVal M / (M : ℝ)) := by
  unfold starF
  have hQ_eq : (H ∪ targPrefix M t) ∩ Q_set M = H ∩ Q_set M := by
    ext i
    simp only [Finset.mem_inter, Finset.mem_union]
    constructor
    · rintro ⟨h1 | h2, hiQ⟩
      · exact ⟨h1, hiQ⟩
      · exact absurd (targPrefix_subset_G M t h2) (Finset.disjoint_left.mp (disjoint_Q_G M) hiQ)
    · rintro ⟨h1, hiQ⟩; exact ⟨Or.inl h1, hiQ⟩
  rw [hQ_eq]
  have hdiff :
      W_top M * ((H ∩ Q_set M).card : ℝ) +
      (∑ l : Fin M, W M l * ∑ r ∈ Finset.univ.filter (fun r : Fin M => l.val ≤ r.val),
        if ((H ∪ targPrefix M t) ∩ (C_pair M l ∪ {targ M r})).Nonempty then (1 : ℝ) else 0) -
      (W_top M * ((H ∩ Q_set M).card : ℝ) +
      ∑ l : Fin M, W M l * ∑ r ∈ Finset.univ.filter (fun r : Fin M => l.val ≤ r.val),
        if (H ∩ (C_pair M l ∪ {targ M r})).Nonempty then (1 : ℝ) else 0) =
      ∑ l : Fin M, W M l * ∑ r ∈ Finset.univ.filter (fun r : Fin M => l.val ≤ r.val),
        ((if ((H ∪ targPrefix M t) ∩ (C_pair M l ∪ {targ M r})).Nonempty then (1 : ℝ) else 0) -
         (if (H ∩ (C_pair M l ∪ {targ M r})).Nonempty then (1 : ℝ) else 0)) := by
    have h1 : ∀ (a b c : ℝ), a + b - (a + c) = b - c := fun _ _ _ => by ring
    rw [h1, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← mul_sub, ← Finset.sum_sub_distrib]
  rw [hdiff]
  have hterm : ∀ l : Fin M,
      (∑ r ∈ Finset.univ.filter (fun r : Fin M => l.val ≤ r.val),
        ((if ((H ∪ targPrefix M t) ∩ (C_pair M l ∪ {targ M r})).Nonempty then (1 : ℝ) else 0) -
         (if (H ∩ (C_pair M l ∪ {targ M r})).Nonempty then (1 : ℝ) else 0))) =
      if l.val ≤ t.val then
        ((t.val + 1 - l.val : ℕ) : ℝ) * (if Disjoint H (C_pair M l) then (1 : ℝ) else 0)
      else 0 := by
    intro l
    have hinner : ∀ r ∈ Finset.univ.filter (fun r : Fin M => l.val ≤ r.val),
        ((if ((H ∪ targPrefix M t) ∩ (C_pair M l ∪ {targ M r})).Nonempty then (1 : ℝ) else 0) -
         (if (H ∩ (C_pair M l ∪ {targ M r})).Nonempty then (1 : ℝ) else 0)) =
        if r.val ≤ t.val then (if Disjoint H (C_pair M l) then (1 : ℝ) else 0) else 0 := by
      intro r _
      by_cases hrt : r.val ≤ t.val
      · simp only [hrt, ↓reduceIte]
        have hrS : targ M r ∈ targPrefix M t :=
          Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrt⟩, rfl⟩
        have hne1 : ((H ∪ targPrefix M t) ∩ (C_pair M l ∪ {targ M r})).Nonempty :=
          ⟨targ M r, Finset.mem_inter.mpr ⟨Finset.mem_union_right _ hrS,
            Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩⟩
        have hcap : H ∩ (C_pair M l ∪ {targ M r}) = H ∩ C_pair M l := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_singleton]
          constructor
          · rintro ⟨hxH, hxC | rfl⟩
            · exact ⟨hxH, hxC⟩
            · exact absurd (hHQ hxH) (targ_not_mem_Q M r)
          · rintro ⟨hxH, hxC⟩; exact ⟨hxH, Or.inl hxC⟩
        simp only [hne1, ↓reduceIte]
        rw [hcap]
        by_cases hdisj : Disjoint H (C_pair M l)
        · have hempty : ¬ (H ∩ C_pair M l).Nonempty := by
            rw [Finset.not_nonempty_iff_eq_empty]
            exact Finset.disjoint_iff_inter_eq_empty.mp hdisj
          simp only [hempty, hdisj, ↓reduceIte]; norm_num
        · have hne2 : (H ∩ C_pair M l).Nonempty := by
            rw [Finset.nonempty_iff_ne_empty]
            exact fun h => hdisj (Finset.disjoint_iff_inter_eq_empty.mpr h)
          simp only [hne2, hdisj, ↓reduceIte]; norm_num
      · simp only [hrt, ↓reduceIte]
        have hsame : (H ∪ targPrefix M t) ∩ (C_pair M l ∪ {targ M r}) =
            H ∩ (C_pair M l ∪ {targ M r}) := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_singleton]
          constructor
          · rintro ⟨hxH | hxS, hxC | rfl⟩
            · exact ⟨hxH, Or.inl hxC⟩
            · exact ⟨hxH, Or.inr rfl⟩
            · exact absurd (targPrefix_subset_G M t hxS)
                (Finset.disjoint_left.mp (disjoint_Q_G M) (C_pair_subset_Q M l hxC))
            · simp only [targPrefix, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
                true_and] at hxS
              rcases hxS with ⟨r', hr', heq⟩
              have hrr' : r' = r := targ_injective M heq
              exact absurd (hrr' ▸ hr') hrt
          · rintro ⟨hxH, hx⟩; exact ⟨Or.inl hxH, hx⟩
        rw [hsame, sub_self]
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter, Finset.filter_filter]
    by_cases hlt : l.val ≤ t.val
    · simp only [hlt, ↓reduceIte, Finset.sum_const, nsmul_eq_mul, card_filter_Icc]
    · simp only [hlt, ↓reduceIte]
      have hempty : Finset.univ.filter (fun r : Fin M => l.val ≤ r.val ∧ r.val ≤ t.val) = ∅ := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        omega
      rw [hempty, Finset.sum_empty]
  simp_rw [hterm]
  have hsplit :
      (∑ l : Fin M, W M l * if l.val ≤ t.val then
        ((t.val + 1 - l.val : ℕ) : ℝ) * (if Disjoint H (C_pair M l) then (1 : ℝ) else 0) else 0) =
      W M t * (if Disjoint H (C_pair M t) then (1 : ℝ) else 0) +
      ∑ l ∈ Finset.univ.filter (fun l : Fin M => l.val < t.val),
        W M l * (((t.val + 1 - l.val : ℕ) : ℝ) * (if Disjoint H (C_pair M l) then (1 : ℝ) else 0)) := by
    have hrewrite :
        (∑ l : Fin M, W M l * if l.val ≤ t.val then
          ((t.val + 1 - l.val : ℕ) : ℝ) * (if Disjoint H (C_pair M l) then (1 : ℝ) else 0) else 0) =
        ∑ l ∈ Finset.univ.filter (fun l : Fin M => l.val ≤ t.val),
          W M l * (((t.val + 1 - l.val : ℕ) : ℝ) * (if Disjoint H (C_pair M l) then (1 : ℝ) else 0)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun l _ => ?_
      split_ifs <;> ring
    rw [hrewrite]
    have hfilt : Finset.univ.filter (fun l : Fin M => l.val ≤ t.val) =
        insert t (Finset.univ.filter (fun l : Fin M => l.val < t.val)) := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro h
        rcases Nat.lt_or_eq_of_le h with hlt | heq
        · exact Or.inr hlt
        · exact Or.inl (Fin.ext heq)
      · rintro (rfl | hlt) <;> omega
    have ht_not : t ∉ Finset.univ.filter (fun l : Fin M => l.val < t.val) := by simp
    rw [hfilt, Finset.sum_insert ht_not]
    have h1 : t.val + 1 - t.val = 1 := by omega
    simp [h1]
  rw [hsplit]
  have htail :
      (∑ l ∈ Finset.univ.filter (fun l : Fin M => l.val < t.val),
        W M l * (((t.val + 1 - l.val : ℕ) : ℝ) * (if Disjoint H (C_pair M l) then (1 : ℝ) else 0))) ≤
      (pVal M / (M : ℝ)) * W M t := by
    have hstep1 :
        (∑ l ∈ Finset.univ.filter (fun l : Fin M => l.val < t.val),
          W M l * (((t.val + 1 - l.val : ℕ) : ℝ) * (if Disjoint H (C_pair M l) then (1 : ℝ) else 0))) ≤
        ∑ l ∈ Finset.univ.filter (fun l : Fin M => l.val < t.val), (M : ℝ) * (baseB M) ^ (l.val + 1) := by
      refine Finset.sum_le_sum fun l hl => ?_
      have hlt : l.val < t.val := (Finset.mem_filter.mp hl).2
      have hcoeff : ((t.val + 1 - l.val : ℕ) : ℝ) * (if Disjoint H (C_pair M l) then (1 : ℝ) else 0) ≤ (M : ℝ) := by
        have hleM : t.val + 1 - l.val ≤ M := by omega
        have hleMR : ((t.val + 1 - l.val : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hleM
        split_ifs
        · linarith
        · simp
      unfold W
      calc (baseB M) ^ (l.val + 1) * (((t.val + 1 - l.val : ℕ) : ℝ) *
            (if Disjoint H (C_pair M l) then (1 : ℝ) else 0))
          ≤ (baseB M) ^ (l.val + 1) * (M : ℝ) :=
            mul_le_mul_of_nonneg_left hcoeff (W_pos M l).le
        _ = (M : ℝ) * (baseB M) ^ (l.val + 1) := mul_comm _ _
    have hstep2 :
        (∑ l ∈ Finset.univ.filter (fun l : Fin M => l.val < t.val), (M : ℝ) * (baseB M) ^ (l.val + 1)) =
        (M : ℝ) * ∑ j ∈ Finset.range t.val, (baseB M) ^ (j + 1) := by
      rw [← Finset.mul_sum]
      congr 1
      have himg : (Finset.univ.filter (fun l : Fin M => l.val < t.val)).image Fin.val =
          Finset.range t.val := by
        ext k
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
        constructor
        · rintro ⟨l, hl, rfl⟩; exact hl
        · intro hk; exact ⟨⟨k, by omega⟩, hk, rfl⟩
      rw [← himg, Finset.sum_image (fun a _ b _ h => Fin.val_injective h)]
    calc _ ≤ (M : ℝ) * ∑ j ∈ Finset.range t.val, (baseB M) ^ (j + 1) := by linarith [hstep1, hstep2]
      _ ≤ (pVal M / (M : ℝ)) * (baseB M) ^ (t.val + 1) := geom_tail_bound hM t.val
      _ = (pVal M / (M : ℝ)) * W M t := rfl
  linarith

/-- Event `A_i = {μ_i(s) < 1 + ε}` for an approximate policy `σ`. -/
def lowPostEvent {M : ℕ} {hM : 2 ≤ M} {ε : ℝ} {hε0 : 0 < ε} {hε1 : ε ≤ 1}
    (σ : ApproxPolicy (starInstance M hM ε hε0 hε1) ε) (i : Fin (2 * M + 1)) : Set σ.Ω :=
  {ω | σ.toJointPolicy.postMean i ω < 1 + ε}

lemma measurableSet_lowPostEvent {M : ℕ} {hM : 2 ≤ M} {ε : ℝ} {hε0 : 0 < ε} {hε1 : ε ≤ 1}
    (σ : ApproxPolicy (starInstance M hM ε hε0 hε1) ε) (i : Fin (2 * M + 1)) :
    MeasurableSet[σ.mS] (lowPostEvent σ i) := by
  let _ := σ.mΩ
  have hm : StronglyMeasurable[σ.mS] (σ.toJointPolicy.postMean i) := stronglyMeasurable_condExp
  exact measurableSet_lt hm.measurable measurable_const

lemma ae_postMean_mem_Icc {n : ℕ} {I : Instance n} (π : JointPolicy I) (i : Fin n) :
    ∀ᵐ ω ∂π.μ, 1 ≤ π.postMean i ω ∧ π.postMean i ω ≤ I.V := by
  let _ := π.mΩ
  have _ := π.hProb
  have h1 : (fun _ => (1 : ℝ)) ≤ᵐ[π.μ] (fun ω => π.v ω i) :=
    (π.ae_v_mem_Icc i).mono fun _ h => h.1
  have h2 : (fun ω => π.v ω i) ≤ᵐ[π.μ] (fun _ => I.V) :=
    (π.ae_v_mem_Icc i).mono fun _ h => h.2
  have hc1 := condExp_mono (m := π.mS) (integrable_const (1 : ℝ)) (π.integrable_v i) h1
  have hc2 := condExp_mono (m := π.mS) (π.integrable_v i) (integrable_const I.V) h2
  rw [condExp_const π.hmS (1 : ℝ)] at hc1
  rw [condExp_const π.hmS I.V] at hc2
  exact hc1.and hc2

lemma ae_v_G_eq {M : ℕ} {hM : 2 ≤ M} {ε : ℝ} {hε0 : 0 < ε} {hε1 : ε ≤ 1}
    (π : JointPolicy (starInstance M hM ε hε0 hε1)) {g : Fin (2 * M + 1)} (hg : g ∈ G_set M) :
    ∀ᵐ ω ∂π.μ, π.v ω g = vGVal ε := by
  let _ := π.mΩ
  have _ := π.hProb
  have _ : ∀ k, IsProbabilityMeasure (starMarginal M ε k) := starMarginal_isProb hM ε
  have hmeas_eval : Measurable (fun f : Fin (2 * M + 1) → ℝ => f g) := measurable_pi_apply g
  have hmap : π.μ.map (fun ω => π.v ω g) = starMarginal M ε g := by
    change π.μ.map ((fun f : Fin (2 * M + 1) → ℝ => f g) ∘ π.v) = starMarginal M ε g
    rw [← Measure.map_map hmeas_eval π.hv_meas, π.hv_law]
    exact (measurePreserving_eval (starMarginal M ε) g).map_eq
  have hsupp : ∀ᵐ y ∂(π.μ.map (fun ω => π.v ω g)), y = vGVal ε := by
    rw [hmap]; exact starMarginal_G_ae_eq ε hg
  exact ae_of_ae_map (hmeas_eval.comp π.hv_meas).aemeasurable hsupp

lemma ae_postMean_G_eq {M : ℕ} {hM : 2 ≤ M} {ε : ℝ} {hε0 : 0 < ε} {hε1 : ε ≤ 1}
    (π : JointPolicy (starInstance M hM ε hε0 hε1)) {g : Fin (2 * M + 1)} (hg : g ∈ G_set M) :
    ∀ᵐ ω ∂π.μ, π.postMean g ω = vGVal ε := by
  let _ := π.mΩ
  have _ := π.hProb
  have h := condExp_congr_ae (m := π.mS) (ae_v_G_eq π hg)
  rw [condExp_const π.hmS (vGVal ε)] at h
  exact h

/-- Lemma 4: Universal upper bound on `L_{t+1}(U(σ))` for every approximate policy `σ`. -/
lemma star_L_upper_bound {M : ℕ} (hM : 2 ≤ M) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (σ : ApproxPolicy (starInstance M hM ε hε0 hε1) ε) (t : Fin M) :
    let _ := σ.mΩ
    L_k σ.toJointPolicy.utility (t.val + 1) ≤
      vGVal ε * W M t *
        (σ.μ.real (lowPostEvent σ (hub M) ∩ lowPostEvent σ (leaf M t)) + pVal M / (M : ℝ)) := by
  let _ := σ.mΩ
  have _ := σ.hProb
  set St := targPrefix M t
  have hSt_card : St.card = t.val + 1 := targPrefix_card M t
  have hL_le : L_k σ.toJointPolicy.utility (t.val + 1) ≤ ∑ i ∈ St, σ.toJointPolicy.utility i :=
    L_k_le_sum _ hSt_card
  have hsum_int : ∑ i ∈ St, σ.toJointPolicy.utility i =
      ∫ ω, (∑ i ∈ St, σ.v ω i * σ.x ω i) ∂σ.μ :=
    (integral_finsetSum St fun i _ => σ.toJointPolicy.integrable_vx i).symm
  have hE_meas : MeasurableSet (lowPostEvent σ (hub M) ∩ lowPostEvent σ (leaf M t)) :=
    (σ.hmS _ (measurableSet_lowPostEvent σ (hub M))).inter
      (σ.hmS _ (measurableSet_lowPostEvent σ (leaf M t)))
  have hbound_ae :
      (fun ω => ∑ i ∈ St, σ.v ω i * σ.x ω i) ≤ᵐ[σ.μ]
      fun ω => vGVal ε * W M t *
        ((lowPostEvent σ (hub M) ∩ lowPostEvent σ (leaf M t)).indicator (fun _ => (1 : ℝ)) ω +
          pVal M / (M : ℝ)) := by
    have hall_Icc : ∀ᵐ ω ∂σ.μ, ∀ i, 1 ≤ σ.toJointPolicy.postMean i ω ∧ σ.toJointPolicy.postMean i ω ≤ VVal ε :=
      ae_all_iff.mpr fun i => ae_postMean_mem_Icc σ.toJointPolicy i
    have hall_vG : ∀ᵐ ω ∂σ.μ, ∀ i, i ∈ G_set M → σ.v ω i = vGVal ε :=
      ae_all_iff.mpr fun i => by
        by_cases hi : i ∈ G_set M
        · exact (ae_v_G_eq σ.toJointPolicy hi).mono fun _ h _ => h
        · exact Filter.Eventually.of_forall fun _ h => absurd h hi
    have hall_mG : ∀ᵐ ω ∂σ.μ, ∀ i, i ∈ G_set M → σ.toJointPolicy.postMean i ω = vGVal ε :=
      ae_all_iff.mpr fun i => by
        by_cases hi : i ∈ G_set M
        · exact (ae_postMean_G_eq σ.toJointPolicy hi).mono fun _ h _ => h
        · exact Filter.Eventually.of_forall fun _ h => absurd h hi
    filter_upwards [σ.hOpt, σ.hx_feas, hall_Icc, hall_vG, hall_mG] with ω hOpt hFeas hIcc hvG hmG
    let H : Finset (Fin (2 * M + 1)) :=
      @Finset.filter _ (fun i => 1 + ε ≤ σ.toJointPolicy.postMean i ω)
        (Classical.decPred _) (Q_set M)
    have hHQ : H ⊆ Q_set M := Finset.filter_subset _ _
    have hw : ∀ i, approxMu (VVal ε) ε (σ.toJointPolicy.postMean i ω) =
        if i ∈ H then 1 + ε else 1 := by
      intro i
      rw [star_approxMu_eq hε0 (hIcc i).1]
      by_cases hiQ : i ∈ Q_set M
      · by_cases hge : 1 + ε ≤ σ.toJointPolicy.postMean i ω
        · have hiH : i ∈ H := Finset.mem_filter.mpr ⟨hiQ, hge⟩
          simp [hge, hiH]
        · have hiH : i ∉ H := fun h => hge (Finset.mem_filter.mp h).2
          simp [hge, hiH]
      · have hiG : i ∈ G_set M := by
          simp only [Q_set, G_set, Finset.mem_filter, Finset.mem_univ, true_and] at hiQ ⊢
          omega
        have hlt : ¬ (1 + ε ≤ σ.toJointPolicy.postMean i ω) := by
          rw [hmG i hiG]; unfold vGVal; linarith
        have hiH : i ∉ H := fun h => hiQ (hHQ h)
        simp [hlt, hiH]
    have htight : ∑ i ∈ H, σ.x ω i = starF M H :=
      polymatroid_two_level_tight (starSubmodular M) H hε0 hw hOpt
    have hdisj : Disjoint H St :=
      Finset.disjoint_left.mpr fun i hiH hiS =>
        Finset.disjoint_left.mp (disjoint_Q_G M) (hHQ hiH) (targPrefix_subset_G M t hiS)
    have hsum_x : ∑ i ∈ St, σ.x ω i ≤ starF M (H ∪ St) - starF M H := by
      have hfeasU : ∑ i ∈ H ∪ St, σ.x ω i ≤ starF M (H ∪ St) := hFeas.2 (H ∪ St)
      rw [Finset.sum_union hdisj, htight] at hfeasU
      linarith
    have hdisj_iff : Disjoint H (C_pair M t) ↔
        ω ∈ lowPostEvent σ (hub M) ∩ lowPostEvent σ (leaf M t) := by
      simp only [Finset.disjoint_left, C_pair, Finset.mem_insert, Finset.mem_singleton,
        Set.mem_inter_iff, lowPostEvent, Set.mem_ofPred_eq, H, Finset.mem_filter]
      constructor
      · intro h
        refine ⟨?_, ?_⟩
        · by_contra hge; push Not at hge
          exact h ⟨hub_mem_Q M, hge⟩ (Or.inl rfl)
        · by_contra hge; push Not at hge
          exact h ⟨leaf_mem_Q M t, hge⟩ (Or.inr rfl)
      · rintro ⟨hh, hl⟩ i ⟨_, hge⟩ (rfl | rfl) <;> linarith
    have hind_eq : (if Disjoint H (C_pair M t) then (1 : ℝ) else 0) =
        (lowPostEvent σ (hub M) ∩ lowPostEvent σ (leaf M t)).indicator (fun _ => (1 : ℝ)) ω := by
      by_cases hmem : ω ∈ lowPostEvent σ (hub M) ∩ lowPostEvent σ (leaf M t)
      · have hd : Disjoint H (C_pair M t) := hdisj_iff.mpr hmem
        simp [hd, Set.indicator_of_mem hmem]
      · have hd : ¬ Disjoint H (C_pair M t) := fun h => hmem (hdisj_iff.mp h)
        simp [hd, Set.indicator_of_notMem hmem]
    have hv_eq : ∑ i ∈ St, σ.v ω i * σ.x ω i = vGVal ε * ∑ i ∈ St, σ.x ω i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [hvG i (targPrefix_subset_G M t hi)]
    rw [hv_eq]
    calc vGVal ε * ∑ i ∈ St, σ.x ω i
        ≤ vGVal ε * (starF M (H ∪ St) - starF M H) :=
          mul_le_mul_of_nonneg_left hsum_x (vGVal_pos hε0).le
      _ ≤ vGVal ε * (W M t * ((if Disjoint H (C_pair M t) then (1 : ℝ) else 0) + pVal M / (M : ℝ))) :=
          mul_le_mul_of_nonneg_left (starF_diff_targPrefix_le hM H hHQ t) (vGVal_pos hε0).le
      _ = vGVal ε * W M t *
            ((lowPostEvent σ (hub M) ∩ lowPostEvent σ (leaf M t)).indicator (fun _ => (1 : ℝ)) ω +
              pVal M / (M : ℝ)) := by
          rw [hind_eq]; ring
  have hint_lhs : Integrable (fun ω => ∑ i ∈ St, σ.v ω i * σ.x ω i) σ.μ :=
    integrable_finsetSum St fun i _ => σ.toJointPolicy.integrable_vx i
  have hint_ind : Integrable
      ((lowPostEvent σ (hub M) ∩ lowPostEvent σ (leaf M t)).indicator (fun _ => (1 : ℝ))) σ.μ :=
    (integrable_const (1 : ℝ)).indicator hE_meas
  have hint_rhs : Integrable (fun ω => vGVal ε * W M t *
      ((lowPostEvent σ (hub M) ∩ lowPostEvent σ (leaf M t)).indicator (fun _ => (1 : ℝ)) ω +
        pVal M / (M : ℝ))) σ.μ :=
    (hint_ind.add (integrable_const _)).const_mul _
  calc L_k σ.toJointPolicy.utility (t.val + 1)
      ≤ ∫ ω, (∑ i ∈ St, σ.v ω i * σ.x ω i) ∂σ.μ := by rw [← hsum_int]; exact hL_le
    _ ≤ ∫ ω, vGVal ε * W M t *
          ((lowPostEvent σ (hub M) ∩ lowPostEvent σ (leaf M t)).indicator (fun _ => (1 : ℝ)) ω +
            pVal M / (M : ℝ)) ∂σ.μ := integral_mono_ae hint_lhs hint_rhs hbound_ae
    _ = vGVal ε * W M t *
          ((∫ ω, (lowPostEvent σ (hub M) ∩ lowPostEvent σ (leaf M t)).indicator
              (fun _ => (1 : ℝ)) ω ∂σ.μ) +
           ∫ _ : σ.Ω, pVal M / (M : ℝ) ∂σ.μ) := by
        rw [integral_const_mul, integral_add hint_ind (integrable_const _)]
    _ = vGVal ε * W M t *
          (σ.μ.real (lowPostEvent σ (hub M) ∩ lowPostEvent σ (leaf M t)) + pVal M / (M : ℝ)) := by
        rw [integral_indicator hE_meas, setIntegral_const, smul_eq_mul, mul_one,
            integral_const, probReal_univ, smul_eq_mul, one_mul]

/-! Section 6: Lemma 5 — Star Correlated-Persuasion Conservation Bound -/

lemma ae_v_Q_two_point {M : ℕ} {hM : 2 ≤ M} {ε : ℝ} {hε0 : 0 < ε} {hε1 : ε ≤ 1}
    (π : JointPolicy (starInstance M hM ε hε0 hε1)) {i : Fin (2 * M + 1)} (hi : i ∈ Q_set M) :
    ∀ᵐ ω ∂π.μ, π.v ω i = 1 ∨ π.v ω i = VVal ε := by
  let _ := π.mΩ
  have _ := π.hProb
  have _ : ∀ k, IsProbabilityMeasure (starMarginal M ε k) := starMarginal_isProb hM ε
  have hmeas_eval : Measurable (fun f : Fin (2 * M + 1) → ℝ => f i) := measurable_pi_apply i
  have hmap : π.μ.map (fun ω => π.v ω i) = starMarginal M ε i := by
    change π.μ.map ((fun f : Fin (2 * M + 1) → ℝ => f i) ∘ π.v) = starMarginal M ε i
    rw [← Measure.map_map hmeas_eval π.hv_meas, π.hv_law]
    exact (measurePreserving_eval (starMarginal M ε) i).map_eq
  have hsupp : ∀ᵐ y ∂(π.μ.map (fun ω => π.v ω i)), y = 1 ∨ y = VVal ε := by
    rw [hmap]; exact starMarginal_Q_ae_two_point ε hi
  exact ae_of_ae_map (hmeas_eval.comp π.hv_meas).aemeasurable hsupp

lemma policy_prob_v_eq_one {M : ℕ} {hM : 2 ≤ M} {ε : ℝ} {hε0 : 0 < ε} {hε1 : ε ≤ 1}
    (π : JointPolicy (starInstance M hM ε hε0 hε1)) {i : Fin (2 * M + 1)} (hi : i ∈ Q_set M) :
    let _ := π.mΩ
    π.μ.real {ω | π.v ω i = 1} = pVal M := by
  let _ := π.mΩ
  have _ := π.hProb
  have _ : ∀ k, IsProbabilityMeasure (starMarginal M ε k) := starMarginal_isProb hM ε
  have hpre : {ω | π.v ω i = 1} = π.v ⁻¹' {f : Fin (2 * M + 1) → ℝ | f i ∈ ({1} : Set ℝ)} := rfl
  have hmeas : MeasurableSet {f : Fin (2 * M + 1) → ℝ | f i ∈ ({1} : Set ℝ)} :=
    measurableSet_coord_eq i 1
  rw [hpre, ← map_measureReal_apply π.hv_meas hmeas, π.hv_law, Measure.real]
  change (Measure.pi (starMarginal M ε) _).toReal = pVal M
  rw [pi_coord_eq, starMarginal_Q_eval_one hε0 hi, ENNReal.toReal_ofReal (pVal_pos hM).le]

lemma policy_prob_two_v_eq_one {M : ℕ} {hM : 2 ≤ M} {ε : ℝ} {hε0 : 0 < ε} {hε1 : ε ≤ 1}
    (π : JointPolicy (starInstance M hM ε hε0 hε1))
    {i j : Fin (2 * M + 1)} (hij : i ≠ j) (hi : i ∈ Q_set M) (hj : j ∈ Q_set M) :
    let _ := π.mΩ
    π.μ.real ({ω | π.v ω i = 1} ∩ {ω | π.v ω j = 1}) = (pVal M) ^ 2 := by
  let _ := π.mΩ
  have _ := π.hProb
  have _ : ∀ k, IsProbabilityMeasure (starMarginal M ε k) := starMarginal_isProb hM ε
  have hpre : {ω | π.v ω i = 1} ∩ {ω | π.v ω j = 1} =
      π.v ⁻¹' {f : Fin (2 * M + 1) → ℝ | f i ∈ ({1} : Set ℝ) ∧ f j ∈ ({1} : Set ℝ)} := rfl
  have hmeas : MeasurableSet
      {f : Fin (2 * M + 1) → ℝ | f i ∈ ({1} : Set ℝ) ∧ f j ∈ ({1} : Set ℝ)} :=
    (measurableSet_coord_eq i 1).inter (measurableSet_coord_eq j 1)
  rw [hpre, ← map_measureReal_apply π.hv_meas hmeas, π.hv_law, Measure.real]
  change (Measure.pi (starMarginal M ε) _).toReal = (pVal M) ^ 2
  rw [pi_two_coords (starMarginal M ε) hij,
      starMarginal_Q_eval_one hε0 hi,
      starMarginal_Q_eval_one hε0 hj,
      ← ENNReal.ofReal_mul (pVal_pos hM).le,
      ENNReal.toReal_ofReal (mul_nonneg (pVal_pos hM).le (pVal_pos hM).le)]
  ring

/-- Single-agent obedience inequality (`⋆` in Lemma 5): `P(F) ≤ 3 P(F ∩ {v_i = 1})`. -/
lemma lemma_single_agent_bound {M : ℕ} {hM : 2 ≤ M} {ε : ℝ} {hε0 : 0 < ε} {hε1 : ε ≤ 1}
    (σ : ApproxPolicy (starInstance M hM ε hε0 hε1) ε)
    {i : Fin (2 * M + 1)} (hi : i ∈ Q_set M)
    {F : Set σ.Ω} (hF : MeasurableSet[σ.mS] F) (hFA : F ⊆ lowPostEvent σ i) :
    let _ := σ.mΩ
    σ.μ.real F ≤ 3 * σ.μ.real (F ∩ {ω | σ.v ω i = 1}) := by
  let _ := σ.mΩ
  have _ := σ.hProb
  have : IsFiniteMeasure (σ.μ.trim σ.hmS) := isFiniteMeasure_trim σ.hmS
  have hFm : MeasurableSet F := σ.hmS _ hF
  have hcond_eq : ∫ ω in F, σ.toJointPolicy.postMean i ω ∂σ.μ = ∫ ω in F, σ.v ω i ∂σ.μ :=
    setIntegral_condExp σ.hmS (σ.toJointPolicy.integrable_v i) hF
  have hupper : ∫ ω in F, σ.toJointPolicy.postMean i ω ∂σ.μ ≤ (1 + ε) * σ.μ.real F := by
    have hle : (fun ω => σ.toJointPolicy.postMean i ω) ≤ᵐ[σ.μ.restrict F] fun _ => 1 + ε :=
      (ae_restrict_mem hFm).mono fun ω hω => (hFA hω).le
    calc ∫ ω in F, σ.toJointPolicy.postMean i ω ∂σ.μ
        ≤ ∫ _ in F, (1 + ε) ∂σ.μ :=
          integral_mono_ae integrable_condExp.integrableOn (integrable_const _) hle
      _ = (1 + ε) * σ.μ.real F := by rw [setIntegral_const, smul_eq_mul, mul_comm]
  have h1_meas : MeasurableSet {ω : σ.Ω | σ.v ω i = 1} :=
    measurableSet_eq_fun ((measurable_pi_apply i).comp σ.hv_meas) measurable_const
  have hne : (1 : ℝ) ≠ VVal ε := ne_of_lt (VVal_gt_one hε0)
  have hv_id :
      (fun ω => σ.v ω i) =ᵐ[σ.μ.restrict F]
      fun ω => VVal ε - ((3 / 2) * ε) * ({ω' | σ.v ω' i = 1}).indicator (fun _ => (1 : ℝ)) ω := by
    filter_upwards [ae_restrict_of_ae (ae_v_Q_two_point σ.toJointPolicy hi)] with ω hω
    rcases hω with h | h
    · simp only [Set.indicator_of_mem (show ω ∈ {ω' | σ.v ω' i = 1} from h), mul_one, h, VVal]
      ring
    · have h' : ω ∉ {ω' | σ.v ω' i = 1} := by simp [h, hne.symm]
      simp [Set.indicator_of_notMem h', h]
  have hint_ind : Integrable
      (fun ω => ((3 / 2) * ε) * ({ω' | σ.v ω' i = 1}).indicator (fun _ => (1 : ℝ)) ω)
      (σ.μ.restrict F) :=
    ((integrable_const (1 : ℝ)).indicator h1_meas).const_mul _
  have hlower :
      ∫ ω in F, σ.v ω i ∂σ.μ =
      VVal ε * σ.μ.real F - ((3 / 2) * ε) * σ.μ.real (F ∩ {ω | σ.v ω i = 1}) := by
    rw [integral_congr_ae hv_id, integral_sub (integrable_const _) hint_ind,
        setIntegral_const, smul_eq_mul, mul_comm (σ.μ.real F),
        integral_const_mul, integral_indicator h1_meas, setIntegral_const,
        measureReal_restrict_apply h1_meas, Set.inter_comm _ F, smul_eq_mul, mul_one]
  unfold VVal at hlower
  nlinarith

/-- Pointwise quadratic decoupling in cleared-denominator form: `2 b k ≤ 2 b + k (k - 1)`. -/
lemma lemma_quad_decouple {b : ℝ} (hb : b = 0 ∨ b = 1) (k : ℕ) :
    2 * (b * (k : ℝ)) ≤ 2 * b + (k : ℝ) * ((k : ℝ) - 1) := by
  rcases hb with rfl | rfl
  · cases k with
    | zero => norm_num
    | succ k' =>
      push_cast
      nlinarith
  · cases k with
    | zero => norm_num
    | succ k' =>
      cases k' with
      | zero => norm_num
      | succ k'' =>
        push_cast
        nlinarith

lemma indicator_sum_mul_sub_one {M : ℕ} (f : Fin M → ℝ) (hf : ∀ t, f t = 0 ∨ f t = 1) :
    (∑ t : Fin M, f t) * ((∑ t : Fin M, f t) - 1) =
      ∑ t : Fin M, ∑ u ∈ Finset.univ.erase t, f t * f u := by
  have hsq : ∑ t : Fin M, f t * f t = ∑ t : Fin M, f t := by
    refine Finset.sum_congr rfl fun t _ => ?_
    rcases hf t with h | h <;> simp [h]
  calc (∑ t : Fin M, f t) * ((∑ t : Fin M, f t) - 1)
      = (∑ t : Fin M, f t) * (∑ u : Fin M, f u) - ∑ t : Fin M, f t := by ring
    _ = (∑ t : Fin M, ∑ u : Fin M, f t * f u) - ∑ t : Fin M, f t * f t := by
        rw [Finset.sum_mul_sum, hsq]
    _ = ∑ t : Fin M, ((∑ u : Fin M, f t * f u) - f t * f t) := by
        rw [Finset.sum_sub_distrib]
    _ = ∑ t : Fin M, ∑ u ∈ Finset.univ.erase t, f t * f u := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [← Finset.add_sum_erase Finset.univ (fun u => f t * f u) (Finset.mem_univ t)]
        ring

/-- Lemma 5: Star correlated-persuasion conservation bound. -/
lemma star_conservation_bound {M : ℕ} (hM : 2 ≤ M) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (σ : ApproxPolicy (starInstance M hM ε hε0 hε1) ε) :
    let _ := σ.mΩ
    ∑ t : Fin M, σ.μ.real (lowPostEvent σ (hub M) ∩ lowPostEvent σ (leaf M t)) ≤
      9 * pVal M + (3 / 2) * (M : ℝ) * ((M : ℝ) - 1) * (pVal M) ^ 2 := by
  let _ := σ.mΩ
  have _ := σ.hProb
  set Ah := lowPostEvent σ (hub M)
  have hAh_mS : MeasurableSet[σ.mS] Ah := measurableSet_lowPostEvent σ (hub M)
  have hAh_mΩ : MeasurableSet Ah := σ.hmS _ hAh_mS
  have hAh_bound : σ.μ.real Ah ≤ 3 * pVal M := by
    calc σ.μ.real Ah
        ≤ 3 * σ.μ.real (Ah ∩ {ω | σ.v ω (hub M) = 1}) :=
          lemma_single_agent_bound σ (hub_mem_Q M) hAh_mS subset_rfl
      _ ≤ 3 * σ.μ.real {ω | σ.v ω (hub M) = 1} :=
          mul_le_mul_of_nonneg_left (measureReal_mono Set.inter_subset_right) (by norm_num)
      _ = 3 * pVal M := by rw [policy_prob_v_eq_one σ.toJointPolicy (hub_mem_Q M)]
  have hstep2 :
      ∑ t : Fin M, σ.μ.real (Ah ∩ lowPostEvent σ (leaf M t)) ≤
      3 * ∑ t : Fin M, σ.μ.real (Ah ∩ {ω | σ.v ω (leaf M t) = 1}) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ => ?_
    have hF_mS : MeasurableSet[σ.mS] (Ah ∩ lowPostEvent σ (leaf M t)) :=
      hAh_mS.inter (measurableSet_lowPostEvent σ (leaf M t))
    calc σ.μ.real (Ah ∩ lowPostEvent σ (leaf M t))
        ≤ 3 * σ.μ.real ((Ah ∩ lowPostEvent σ (leaf M t)) ∩ {ω | σ.v ω (leaf M t) = 1}) :=
          lemma_single_agent_bound σ (leaf_mem_Q M t) hF_mS Set.inter_subset_right
      _ ≤ 3 * σ.μ.real (Ah ∩ {ω | σ.v ω (leaf M t) = 1}) :=
          mul_le_mul_of_nonneg_left
            (measureReal_mono (Set.inter_subset_inter_left _ Set.inter_subset_left))
            (by norm_num)
  let B_h : σ.Ω → ℝ := Ah.indicator (fun _ => (1 : ℝ))
  let I_leaf : Fin M → σ.Ω → ℝ := fun t => ({ω | σ.v ω (leaf M t) = 1}).indicator (fun _ => (1 : ℝ))
  have hI_meas : ∀ t : Fin M, MeasurableSet {ω : σ.Ω | σ.v ω (leaf M t) = 1} := fun t =>
    measurableSet_eq_fun ((measurable_pi_apply (leaf M t)).comp σ.hv_meas) measurable_const
  have hpt : ∀ ω : σ.Ω,
      2 * (∑ t : Fin M, (Ah ∩ {ω' | σ.v ω' (leaf M t) = 1}).indicator (fun _ => (1 : ℝ)) ω) ≤
      2 * B_h ω +
      ∑ t : Fin M, ∑ u ∈ Finset.univ.erase t,
        ({ω' | σ.v ω' (leaf M t) = 1} ∩ {ω' | σ.v ω' (leaf M u) = 1}).indicator (fun _ => (1 : ℝ)) ω := by
    intro ω
    classical
    let k : ℕ := (Finset.univ.filter (fun t : Fin M => σ.v ω (leaf M t) = 1)).card
    have hk_eq : (k : ℝ) = ∑ t : Fin M, I_leaf t ω := by
      simp only [k, I_leaf, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases h : σ.v ω (leaf M t) = 1
      · simp [h]
      · simp [h]
    have hb : B_h ω = 0 ∨ B_h ω = 1 := by
      by_cases h : ω ∈ Ah
      · right; simp [B_h, Set.indicator_of_mem h]
      · left; simp [B_h, Set.indicator_of_notMem h]
    have hI01 : ∀ t : Fin M, I_leaf t ω = 0 ∨ I_leaf t ω = 1 := fun t => by
      by_cases h : ω ∈ {ω' | σ.v ω' (leaf M t) = 1}
      · right; simp [I_leaf, Set.indicator_of_mem h]
      · left; simp [I_leaf, Set.indicator_of_notMem h]
    have hq := lemma_quad_decouple hb k
    rw [hk_eq, indicator_sum_mul_sub_one (fun t => I_leaf t ω) hI01] at hq
    have hlhs :
        (∑ t : Fin M, (Ah ∩ {ω' | σ.v ω' (leaf M t) = 1}).indicator (fun _ => (1 : ℝ)) ω) =
        B_h ω * ∑ t : Fin M, I_leaf t ω := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases h1 : ω ∈ Ah <;> by_cases h2 : ω ∈ {ω' | σ.v ω' (leaf M t) = 1} <;>
        simp [B_h, I_leaf, h1, h2]
    have hrhs : ∀ t u : Fin M,
        I_leaf t ω * I_leaf u ω =
        ({ω' | σ.v ω' (leaf M t) = 1} ∩ {ω' | σ.v ω' (leaf M u) = 1}).indicator (fun _ => (1 : ℝ)) ω := by
      intro t u
      by_cases h1 : ω ∈ {ω' | σ.v ω' (leaf M t) = 1} <;>
        by_cases h2 : ω ∈ {ω' | σ.v ω' (leaf M u) = 1} <;>
        simp [I_leaf, h1, h2]
    rw [hlhs]
    simpa only [hrhs] using hq
  have hint_L : Integrable (fun ω => 2 * ∑ t : Fin M,
      (Ah ∩ {ω' | σ.v ω' (leaf M t) = 1}).indicator (fun _ => (1 : ℝ)) ω) σ.μ :=
    (integrable_finsetSum Finset.univ fun t _ =>
      (integrable_const (1 : ℝ)).indicator (hAh_mΩ.inter (hI_meas t))).const_mul 2
  have hint_B : Integrable (fun ω => 2 * B_h ω) σ.μ :=
    ((integrable_const (1 : ℝ)).indicator hAh_mΩ).const_mul 2
  have hint_P : Integrable (fun ω => ∑ t : Fin M, ∑ u ∈ Finset.univ.erase t,
      ({ω' | σ.v ω' (leaf M t) = 1} ∩ {ω' | σ.v ω' (leaf M u) = 1}).indicator (fun _ => (1 : ℝ)) ω)
      σ.μ :=
    integrable_finsetSum Finset.univ fun t _ =>
      integrable_finsetSum (Finset.univ.erase t) fun u _ =>
        (integrable_const (1 : ℝ)).indicator ((hI_meas t).inter (hI_meas u))
  have hint_ineq :
      ∫ ω, 2 * (∑ t : Fin M, (Ah ∩ {ω' | σ.v ω' (leaf M t) = 1}).indicator (fun _ => (1 : ℝ)) ω) ∂σ.μ ≤
      ∫ ω, (2 * B_h ω + ∑ t : Fin M, ∑ u ∈ Finset.univ.erase t,
        ({ω' | σ.v ω' (leaf M t) = 1} ∩ {ω' | σ.v ω' (leaf M u) = 1}).indicator (fun _ => (1 : ℝ)) ω) ∂σ.μ :=
    integral_mono hint_L (hint_B.add hint_P) hpt
  have hIntL :
      ∫ ω, 2 * (∑ t : Fin M, (Ah ∩ {ω' | σ.v ω' (leaf M t) = 1}).indicator (fun _ => (1 : ℝ)) ω) ∂σ.μ =
      2 * ∑ t : Fin M, σ.μ.real (Ah ∩ {ω | σ.v ω (leaf M t) = 1}) := by
    rw [integral_const_mul, integral_finsetSum _ fun t _ =>
      (integrable_const (1 : ℝ)).indicator (hAh_mΩ.inter (hI_meas t))]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [integral_indicator (hAh_mΩ.inter (hI_meas t)), setIntegral_const, smul_eq_mul, mul_one]
  have hIntB : ∫ ω, 2 * B_h ω ∂σ.μ = 2 * σ.μ.real Ah := by
    rw [integral_const_mul, integral_indicator hAh_mΩ, setIntegral_const, smul_eq_mul, mul_one]
  have hIntP :
      ∫ ω, (∑ t : Fin M, ∑ u ∈ Finset.univ.erase t,
        ({ω' | σ.v ω' (leaf M t) = 1} ∩ {ω' | σ.v ω' (leaf M u) = 1}).indicator (fun _ => (1 : ℝ)) ω) ∂σ.μ =
      (M : ℝ) * ((M : ℝ) - 1) * (pVal M) ^ 2 := by
    rw [integral_finsetSum _ fun t _ =>
      integrable_finsetSum _ fun u _ =>
        (integrable_const (1 : ℝ)).indicator ((hI_meas t).inter (hI_meas u))]
    have hinner : ∀ t : Fin M,
        ∫ ω, (∑ u ∈ Finset.univ.erase t,
          ({ω' | σ.v ω' (leaf M t) = 1} ∩ {ω' | σ.v ω' (leaf M u) = 1}).indicator (fun _ => (1 : ℝ)) ω) ∂σ.μ =
        ((M - 1 : ℕ) : ℝ) * (pVal M) ^ 2 := by
      intro t
      rw [integral_finsetSum _ fun u _ =>
        (integrable_const (1 : ℝ)).indicator ((hI_meas t).inter (hI_meas u))]
      have hterm : ∀ u ∈ Finset.univ.erase t,
          ∫ ω, ({ω' | σ.v ω' (leaf M t) = 1} ∩ {ω' | σ.v ω' (leaf M u) = 1}).indicator
            (fun _ => (1 : ℝ)) ω ∂σ.μ = (pVal M) ^ 2 := by
        intro u hu
        have htu : leaf M t ≠ leaf M u := fun h => (Finset.mem_erase.mp hu).1 (leaf_injective M h).symm
        rw [integral_indicator ((hI_meas t).inter (hI_meas u)), setIntegral_const, smul_eq_mul,
            mul_one, policy_prob_two_v_eq_one σ.toJointPolicy htu (leaf_mem_Q M t) (leaf_mem_Q M u)]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ t),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Finset.sum_congr rfl fun t _ => hinner t, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    have hM1 : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := Nat.cast_sub (by omega)
    rw [hM1]
    ring
  rw [integral_add hint_B hint_P, hIntL, hIntB, hIntP] at hint_ineq
  linarith

/-! Section 7: Theorem 1 (`star_ratio_bound`) and Disproof of FE-255 (`fe255_disproof`) -/

/-- Theorem 1: On `I(M, ε)` (`M ≥ 2`, `ε ∈ (0, 1]`), every approximate-receiver policy `σ`
fails to achieve simultaneous ratio `46 / (7M)` on at least one `t ∈ {1, ..., M}`. -/
theorem star_ratio_bound {M : ℕ} (hM : 2 ≤ M) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (σ : ApproxPolicy (starInstance M hM ε hε0 hε1) ε) :
    ∃ t : Fin M,
      L_k σ.toJointPolicy.utility (t.val + 1) <
        (46 / (7 * (M : ℝ))) * B_k (starInstance M hM ε hε0 hε1) (t.val + 1) := by
  let _ := σ.mΩ
  by_contra h
  push Not at h
  have hMpos : (0 : ℝ) < M := by positivity
  have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hp_pos : 0 < pVal M := pVal_pos hM
  have hterm : ∀ t : Fin M,
      (46 / (7 * (M : ℝ))) * (2 * pVal M - (pVal M) ^ 2) ≤
        σ.μ.real (lowPostEvent σ (hub M) ∩ lowPostEvent σ (leaf M t)) + pVal M / (M : ℝ) := by
    intro t
    have hB := star_B_lower_bound hM hε0 hε1 t
    have hL := star_L_upper_bound hM hε0 hε1 σ t
    have hgt := h t
    have hscale_pos : 0 < vGVal ε * W M t := mul_pos (vGVal_pos hε0) (W_pos M t)
    have hcomb :
        (vGVal ε * W M t) * ((46 / (7 * (M : ℝ))) * (2 * pVal M - (pVal M) ^ 2)) ≤
        (vGVal ε * W M t) *
          (σ.μ.real (lowPostEvent σ (hub M) ∩ lowPostEvent σ (leaf M t)) + pVal M / (M : ℝ)) := by
      have h1 : (46 / (7 * (M : ℝ))) * (vGVal ε * (2 * pVal M - (pVal M) ^ 2) * W M t) ≤
          (46 / (7 * (M : ℝ))) * B_k (starInstance M hM ε hε0 hε1) (t.val + 1) :=
        mul_le_mul_of_nonneg_left hB (by positivity)
      linarith
    exact le_of_mul_le_mul_left hcomb hscale_pos
  have hsum := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) => hterm t
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hcons := star_conservation_bound hM hε0 hε1 σ
  have hineq :
      (M : ℝ) * ((46 / (7 * (M : ℝ))) * (2 * pVal M - (pVal M) ^ 2)) ≤
      9 * pVal M + (3 / 2) * (M : ℝ) * ((M : ℝ) - 1) * (pVal M) ^ 2 + (M : ℝ) * (pVal M / (M : ℝ)) :=
    le_trans hsum (by linarith)
  unfold pVal at hineq
  have hMne : (M : ℝ) ≠ 0 := ne_of_gt hMpos
  have hM4 : (0 : ℝ) < 14 * (M : ℝ) ^ 4 := by positivity
  have hmul : 14 * (M : ℝ) ^ 4 *
      ((M : ℝ) * ((46 / (7 * (M : ℝ))) * (2 * (1 / (M : ℝ) ^ 2) - (1 / (M : ℝ) ^ 2) ^ 2))) ≤
      14 * (M : ℝ) ^ 4 *
      (9 * (1 / (M : ℝ) ^ 2) + (3 / 2) * (M : ℝ) * ((M : ℝ) - 1) * (1 / (M : ℝ) ^ 2) ^ 2 +
        (M : ℝ) * ((1 / (M : ℝ) ^ 2) / (M : ℝ))) :=
    mul_le_mul_of_nonneg_left hineq hM4.le
  have hlhs_simp :
      14 * (M : ℝ) ^ 4 *
        ((M : ℝ) * ((46 / (7 * (M : ℝ))) * (2 * (1 / (M : ℝ) ^ 2) - (1 / (M : ℝ) ^ 2) ^ 2))) =
      184 * (M : ℝ) ^ 2 - 92 := by
    field_simp [hMne]; ring
  have hrhs_simp :
      14 * (M : ℝ) ^ 4 *
        (9 * (1 / (M : ℝ) ^ 2) + (3 / 2) * (M : ℝ) * ((M : ℝ) - 1) * (1 / (M : ℝ) ^ 2) ^ 2 +
          (M : ℝ) * ((1 / (M : ℝ) ^ 2) / (M : ℝ))) =
      161 * (M : ℝ) ^ 2 - 21 * (M : ℝ) := by
    field_simp [hMne]; ring
  rw [hlhs_simp, hrhs_simp] at hmul
  nlinarith

/-- Main Disproof of FE-255: No absolute constant `C ≥ 1` enables simultaneous
`1 / (C K)` approximation across all instances and all `ε ∈ (0, 1]`. -/
theorem fe255_disproof :
    ¬ ∃ C : ℝ, 1 ≤ C ∧
      ∀ (n : ℕ) (I : Instance n) (ε : ℝ), 0 < ε → ε ≤ 1 →
        ∃ σ : ApproxPolicy I ε,
          ∀ k : ℕ, 1 ≤ k → k ≤ n →
            B_k I k / (C * (approxK I.V ε : ℝ)) ≤ L_k σ.toJointPolicy.utility k := by
  rintro ⟨C, hC, hAll⟩
  let M : ℕ := ⌈14 * C⌉₊
  have hM_ge : (14 * C : ℝ) ≤ (M : ℝ) := Nat.le_ceil (14 * C)
  have hM : 2 ≤ M := by
    have : (2 : ℝ) ≤ (M : ℝ) := by linarith
    exact_mod_cast this
  let I := starInstance M hM 1 (by norm_num) (by norm_num)
  obtain ⟨σ, hσ⟩ := hAll (2 * M + 1) I 1 (by norm_num) (by norm_num)
  obtain ⟨t, ht⟩ := star_ratio_bound hM (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) ≤ 1) σ
  have hk1 : 1 ≤ t.val + 1 := by omega
  have hkn : t.val + 1 ≤ 2 * M + 1 := by omega
  have hgood := hσ (t.val + 1) hk1 hkn
  have hK : approxK I.V 1 = 2 := star_K_eq_two (by norm_num)
  rw [hK] at hgood
  have hBpos : 0 < B_k I (t.val + 1) := by
    have hlow := star_B_lower_bound hM (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) ≤ 1) t
    have hp0 : 0 < pVal M := pVal_pos hM
    have hp4 : pVal M ≤ 1 / 4 := pVal_le_quarter hM
    have h2p : 0 < 2 * pVal M - (pVal M) ^ 2 := by nlinarith
    have hprod : 0 < vGVal 1 * (2 * pVal M - (pVal M) ^ 2) * W M t :=
      mul_pos (mul_pos (vGVal_pos (by norm_num)) h2p) (W_pos M t)
    linarith
  have hMpos : (0 : ℝ) < M := by positivity
  have hratio : 46 / (7 * (M : ℝ)) < 1 / (C * ((2 : ℕ) : ℝ)) := by
    push_cast
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hstrict : (46 / (7 * (M : ℝ))) * B_k I (t.val + 1) <
      B_k I (t.val + 1) / (C * ((2 : ℕ) : ℝ)) := by
    calc (46 / (7 * (M : ℝ))) * B_k I (t.val + 1)
        < (1 / (C * ((2 : ℕ) : ℝ))) * B_k I (t.val + 1) := mul_lt_mul_of_pos_right hratio hBpos
      _ = B_k I (t.val + 1) / (C * ((2 : ℕ) : ℝ)) := by ring
  linarith

/-- Corollary: the same disproof stated directly over explicit Markov-kernel policies `(κ, τ)`. -/
theorem fe255_disproof_kernels :
    ¬ ∃ C : ℝ, 1 ≤ C ∧
      ∀ (n : ℕ) (I : Instance n) (ε : ℝ), 0 < ε → ε ≤ 1 →
        ∃ σ : KernelApproxPolicy I ε,
          ∀ k : ℕ, 1 ≤ k → k ≤ n →
            B_k I k / (C * (approxK I.V ε : ℝ)) ≤ L_k σ.toApproxPolicy.toJointPolicy.utility k := by
  rintro ⟨C, hC, hAll⟩
  apply fe255_disproof
  refine ⟨C, hC, fun n I ε hε0 hε1 => ?_⟩
  obtain ⟨σ, hσ⟩ := hAll n I ε hε0 hε1
  exact ⟨σ.toApproxPolicy, hσ⟩

end FE255

#print axioms FE255.fe255_disproof
#print axioms FE255.fe255_disproof_kernels
