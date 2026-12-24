# FE257 — Independent Lean Fidelity & Scope Review

## Verdict

**ACCEPT**

`Solution.lean` provides a complete, axiom-clean, kernel-replayed formalization of the disproof of **FE-257** that faithfully matches every mathematical requirement of `specs/257.md`, with no hidden restrictions, no vacuous quantifiers, no measurability or Bochner-integrability loopholes, and no weakening of the official problem statement.

---

## 1. Independent Kernel Replay & Escape-Hatch Audit

- **Replay command:**
  ```bash
  PYTHONDONTWRITEBYTECODE=1 /opt/homebrew/bin/python3 \
    /Users/joshuapurtell/GitHub/FrontierEcon/jobs/lean-wave1/check_lean.py \
    /Users/joshuapurtell/GitHub/FrontierEcon/jobs/lean-wave1/FE257/Solution.lean \
    --replay --receipt \
    /Users/joshuapurtell/GitHub/FrontierEcon/jobs/lean-wave1/FE257/replay2.json
  ```
- **Receipt (`replay2.json`):**
  - `lean_version`: `4.36.0`
  - `source_sha256`: `62f536ed18abd9e943ade45349d2e823910a4477b4c840d458ba98336e9d9240`
  - `olean_sha256`: `8c88af924d04ab13aa623d71e94bcd2b740405358366702de3034c976eae413d`
  - `compile_seconds`: `18.41`
  - `replay_passed`: `true` (`replay_seconds`: `6.53`)
  - `verified_at`: `2026-12-24T05:52:53Z`
- **Axioms (`#print axioms FE257.fe257_disproof`, L2380):**
  - `'FE257.fe257_disproof' depends on axioms: [propext, Classical.choice, Quot.sound]`
  - Strictly the standard Lean 4 / Mathlib axiom set; zero custom axioms.
- **Escape-hatch scan (all 2,380 lines of `Solution.lean`):**
  - Zero occurrences of `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `partial`, `implemented_by`, `@[extern]`, `opaque`, `sorryAx`, or `lcProof`.
  - The only `set_option` in the file is `set_option linter.unusedSectionVars false` (L17), which only affects linter diagnostics and has no kernel or soundness effect.

---

## 2. Line-by-Line Mathematical Fidelity Audit vs. `specs/257.md`

### 2.1 State/Action Spaces, Simplex, and Euclidean Norm

| Spec Element (`specs/257.md`) | Formalization (`Solution.lean`) | Audit Assessment |
|---|---|---|
| Finite state and action sets $X, A$; horizon $0, \dots, T-1$ | Section variables `{X A : Type*} [Fintype X] [DecidableEq X] [Nonempty X] [Fintype A] [DecidableEq A] [Nonempty A] {T : ℕ}` (L752–753, L2299–2300); dates `Fin T`. | **Faithful.** Nonemptiness of $X$ is forced by $\mu_0 \in \Delta(X)$, and nonemptiness of $A$ (for $T \ge 1$) is forced by $\Delta(\Pi) \ne \emptyset$. `[DecidableEq]` imposes no mathematical restriction (every type admits `Classical.decEq`, and definitions are extensionally independent of the instance). Quantifying universally over all `T : ℕ` covers all finite horizons $T \ge 1$ (and trivially $T = 0$). |
| Probability simplex $\Delta(X)$ and $\Delta(\Pi)$ | `abbrev Simplex (X : Type*) [Fintype X] := { m : X → ℝ // (∀ x, 0 ≤ m x) ∧ ∑ x : X, m x = 1 }` (L24–25); compactness proved in `instCompactSpaceSimplex` (L64–65). | **Faithful.** Exact probability simplex with subspace topology inherited from `X → ℝ`. |
| Euclidean norm on population distributions | `l2Sq v := ∑ x : X, (v x) ^ 2` (L104); `l2Norm v := Real.sqrt (l2Sq v)` (L107). | **Faithful.** Exact $\ell_2$ norm on $\mathbb{R}^{|X|}$. |

### 2.2 Game Data and Lipschitz Conditions

- **`Game` (L752–765):**
  ```lean
  structure Game (X A : Type*) [Fintype X] [DecidableEq X] [Nonempty X]
      [Fintype A] [DecidableEq A] [Nonempty A] (T : ℕ) where
    μ₀ : Simplex X
    r : Fin T → X → A → Simplex X → ℝ
    p : Fin T → X → A → Simplex X → Simplex X
    L_r : ℝ
    L_p : ℝ
    L_r_nonneg : 0 ≤ L_r
    L_p_nonneg : 0 ≤ L_p
    r_lip : ∀ t x a (m m' : Simplex X),
      |r t x a m - r t x a m'| ≤ L_r * l2Norm (fun y => m.1 y - m'.1 y)
    p_lip : ∀ t x a (m m' : Simplex X),
      l2Norm (fun y => (p t x a m).1 y - (p t x a m').1 y) ≤
        L_p * l2Norm (fun y => m.1 y - m'.1 y)
  ```
- **Fidelity check:**
  - Time-dependent `r` and `p` strictly generalize time-homogeneous $r(x,a,m)$ and $p(\cdot \mid x,a,m)$, strengthening the disproof.
  - `r_lip` and `p_lip` directly express uniform Euclidean-norm Lipschitzness over all dates, states, and actions. Because $\mathbb{R}^{|X|}$ is finite-dimensional, any equivalent norm on the transition codomain ($\ell_1$/TV or componentwise $\ell_\infty$) implies `p_lip` with a finite `L_p` (rescaled by at most $\sqrt{|X|}$), so non-existence over `Game` rules out all norm conventions equally.
  - No artificial boundedness assumption is imposed on `r`: compactness of `Simplex X` and `r_lip` are used to prove continuity (`continuous_r`, L775–777) and derive a finite oscillation bound `R_osc G` (L829–848).

### 2.3 Policies, Correlation Device $\rho$, Measurability, and Integrability

- **Deterministic Markov policies:**
  - Time-indexed policies: `abbrev Policy (X A : Type*) (T : ℕ) := Fin T → X → A` (L768), used in `D_inf`, `D_N`, `fe257_disproof`, and `fe257_disproof_tol`.
  - Stationary policies ("Time may be encoded in the state"): `Pol = X → A` with `eval := fun π _ x => π x`, handled directly by `fe257_disproof_stationary` (L2365–2374). Both interpretations of the spec are proved via the unified generic layer (`theorem2_D_gen`, L2253–2259).
- **Device $\rho$ on $\Delta(\Pi)$ and measurability:**
  - `ρ : Measure (Simplex (Policy X A T))` with `[IsProbabilityMeasure ρ]`.
  - Because `Policy X A T` is `Fintype` (hence `Countable`) and `ℝ` is second-countable with `BorelSpace ℝ`, `Pi.borelSpace` and `Subtype.borelSpace` ensure that the synthesized `MeasurableSpace (Simplex (Policy X A T))` coincides with the Borel $\sigma$-algebra of the subspace topology on $\Delta(\Pi)$.
  - Thus `ρ` ranges over **all** Borel probability measures on $\Delta(\Pi)$. Omitting the "outside the finitely supported class" restriction inside the negated existential (`¬ ∃ ...`) makes the disproof strictly stronger (if no Borel probability measure achieves the rate, in particular no non-finitely-supported one does).
- **No Bochner-integrability loophole:**
  - `integrable_of_continuous_simplex` (L2083–2089) proves that every continuous real-valued function on compact `Simplex Pol` is `Integrable` under every probability measure `ρ`.
  - Continuity is proved for all four conditional payoff integrands: `continuous_V_inf_obey_cond_gen` (L984–987), `continuous_V_inf_dev_cond_gen` (L989–992), `continuous_V_N_obey_cond_gen` (L1071–1081), and `continuous_V_N_dev_cond_gen` (L1083–1094).
  - All four integrability witnesses are explicitly used in `theorem2_Delta_gen` (L2173–2176). None of the Bochner integrals in `V_inf_obey_gen`, `V_inf_dev_gen`, `V_N_obey_gen`, or `V_N_dev_gen` (L2092–2115) can silently default to `0`.

### 2.4 Mean-Field Population Flow and $D_\infty$

- **Type laws & population flow (`stepFlows`, `typeFlow`, `popFlow`, L915–934):**
  - At $k = 0$: `stepFlows G eval ν 0 = fun _ => G.μ₀`, so every policy type $\pi \in \Pi$ (including types with $\nu(\pi) = 0$) starts at $\mu_0$, and `popFlow ... 0 = mixSimplex ν (fun _ => G.μ₀) = G.μ₀`.
  - At $k + 1$ (for $k < T$): `prev := stepFlows G eval ν k`, `m := mixSimplex ν prev` ($m_k^\nu = \sum_\pi \nu(\pi)\mu_k^{\nu,\pi}$), and `stepFlows ... (k + 1) π = pushSimplex (prev π) (fun x => G.p ⟨k, hk⟩ x (eval π ⟨k, hk⟩ x) m)`.
  - Because `m` does not depend on the deviating agent's policy, a tagged agent playing $\pi'$ against the unchanged flow $m^\nu$ has time-$t$ state law `typeFlow G eval ν π' t` and expected total reward `J_inf_gen G eval ν π'` (L965–966):
    $$\sum_{t=0}^{T-1} \sum_{x \in X} \mu_t^{\nu,\pi'}(x)\, r_t(x, \pi'_t(x), m_t^\nu).$$
- **Ex-ante gain & deviation classes:**
  - `V_inf_obey_cond_gen` (L969–970) and `V_inf_dev_cond_gen` (L973–975) average $J_\infty(\pi; m^\nu)$ and $J_\infty(u(\pi); m^\nu)$ over $\pi \sim \nu$; `Δ_inf_gen` (L2102–2104) integrates against $\rho$ and takes the difference (equal by linearity of integrable Bochner integrals to $\int (V_\infty^{\mathrm{dev}}(u \mid \nu) - V_\infty^{\mathrm{obey}}(\nu))\,\rho(d\nu)$).
  - `DevClass` (L2122–2125) has exactly `.CE` and `.CCE`.
  - `devSet` (L2128–2131) maps `.CE` to `Finset.univ : Finset (Pol → Pol)` (all maps $u : \Pi \to \Pi$) and `.CCE` to `Finset.univ.image (fun π₀ => Function.const Pol π₀)` (exactly all constant maps, since `Pol` is nonempty).
  - `D_inf_gen` / `D_inf` (L2142–2144, L2306–2308) takes the exact maximum (`Finset.sup'`) over `devSet cls Pol`.

### 2.5 $N$-Player Implementation and $D_N$

- **Empirical state distribution (`empDist`, L94–101):**
  - For $N = n + 1$ players, `(empDist x).1 z = (∑ i : Fin (n + 1), dirac (x i) z) / (n + 1 : ℝ)` — the exact empirical distribution over **all $N$ players** (including the designated player `0`).
- **Initial law and transition kernel (`nPlayerInit`, `nPlayerKernel`, L996–1006):**
  - `nPlayerInit G n x = ∏ i : Fin (n + 1), G.μ₀.1 (x i)`: i.i.d. draws from $\mu_0$, independent of policy recommendations.
  - `nPlayerKernel G eval ψ t x x'`: for $t < T$, `∏ i : Fin (n + 1), (G.p ⟨t, ht⟩ (x i) (eval (ψ i) ⟨t, ht⟩ (x i)) (empDist x)).1 (x' i)` — conditionally independent next states across players using `empDist x` and each player's **actually executed** policy `ψ i`.
- **Full trajectory law and player-`0` payoff (`markovPathProb`, L672–674; `nPlayerPathProb`, L1018–1020; `player0ExpectedReward`, L1028–1032):**
  - `markovPathProb` weights path $x_{0:T-1}$ by $\mu_0^{\otimes N}(x_0)\prod_{t=0}^{T-2} K_t(x_t, x_{t+1})$ (no off-by-one error).
  - `player0ExpectedReward` computes player `0`'s expected total reward $\mathbb{E}[\sum_{t=0}^{T-1} r_t(X_t^0, \psi_t^0(X_t^0), \hat{m}_t^N)]$ under the full trajectory law. By exchangeability of i.i.d. recommendations and initial states, designating player `0` is exact.
- **Conditional and ex-ante $N$-player payoffs (`V_N_obey_cond_gen`, L1048–1052; `V_N_dev_cond_gen`, L1055–1061; `Δ_N_gen`, L2117–2119; `D_N_gen`, L2147–2149; `D_N`, L2311–2313):**
  - Conditional on $\nu$, recommendations `πs : Fin (n + 1) → Pol` are drawn i.i.d. from $\nu$ with weight `∏ i, ν.1 (πs i)`.
  - Under obedience, executed profile is `πs`. Under deviation `u`, executed profile is `Function.update πs 0 (u (πs 0))`, so player `0` plays $u(\pi^0)$ while all other players obey $\pi^i$ and the empirical state flow evolves under the policies actually played.
  - Integrating the continuous polynomial conditional expectations over $\rho$ yields the exact joint-law ex-ante expectations, and `D_N` takes the exact maximum over `devSet cls Pol`.
  - Defining `V_N_*_cond_gen` as `0` at `N = 0` is benign: all quantitative bounds require `1 ≤ N`, and the asymptotic quantifier `∀ N₀ : ℕ, ∃ N ≥ N₀, ...` only tests arbitrarily large `N` (in particular `N ≥ 1`).

### 2.6 Headline Theorems and Scope Equivalence

Exact headline signatures in `MainTheorems` (L2298–2376):

1. **Universal $O(N^{-1/2})$ bound (`theorem2_universal_bound`, L2326–2330; `theorem2_universal_bound_tol`, L2332–2336):**
   ```lean
   theorem theorem2_universal_bound (cls : DevClass) (G : Game X A T)
       (ρ : Measure (Simplex (Policy X A T))) [IsProbabilityMeasure ρ]
       (N : ℕ) (hN : 1 ≤ N) :
       |D_N cls G ρ N - D_inf cls G ρ| ≤ (1 + Real.sqrt 2) * C₀ G / Real.sqrt (N : ℝ)

   theorem theorem2_universal_bound_tol (cls : DevClass) (G : Game X A T)
       (ρ : Measure (Simplex (Policy X A T))) [IsProbabilityMeasure ρ]
       (N : ℕ) (hN : 1 ≤ N) :
       |eps_N cls G ρ N - eps_inf cls G ρ| ≤ (1 + Real.sqrt 2) * C₀ G / Real.sqrt (N : ℝ)
   ```
2. **Primary disproof (`fe257_disproof`, L2342–2350):**
   ```lean
   theorem fe257_disproof :
       ¬ ∃ (cls : DevClass) (G : Game X A T)
         (ρ : Measure (Simplex (Policy X A T))) (_ : IsProbabilityMeasure ρ)
         (c : ℝ), 0 < c ∧
           ∀ N₀ : ℕ, ∃ N ≥ N₀,
             D_N cls G ρ N - D_inf cls G ρ ≥ c * (N : ℝ) ^ (-(1 / 4 : ℝ))
   ```
3. **Nonnegative incentive-tolerance variant (`fe257_disproof_tol`, L2354–2362):**
   ```lean
   theorem fe257_disproof_tol :
       ¬ ∃ (cls : DevClass) (G : Game X A T)
         (ρ : Measure (Simplex (Policy X A T))) (_ : IsProbabilityMeasure ρ)
         (c : ℝ), 0 < c ∧
           ∀ N₀ : ℕ, ∃ N ≥ N₀,
             eps_N cls G ρ N - eps_inf cls G ρ ≥ c * (N : ℝ) ^ (-(1 / 4 : ℝ))
   ```
   Covers the spec's sentence *"Equivalently the baseline uses the smallest admissible mean field incentive tolerance"* (relevant in CCE where $D_\infty$ may be negative, so $\varepsilon_\infty = \max(0, D_\infty)$ and $\varepsilon_N = \max(0, D_N)$; note also $D_N - \varepsilon_\infty \le D_N - D_\infty$, so that mixed form is ruled out immediately by `fe257_disproof`).
4. **Stationary-policy variant (`fe257_disproof_stationary`, L2365–2374):**
   ```lean
   theorem fe257_disproof_stationary :
       ¬ ∃ (cls : DevClass) (G : Game X A T)
         (ρ : Measure (Simplex (X → A))) (_ : IsProbabilityMeasure ρ)
         (c : ℝ), 0 < c ∧
           ∀ N₀ : ℕ, ∃ N ≥ N₀,
             D_N_gen cls G (fun π _ x => π x) ρ N - D_inf_gen cls G (fun π _ x => π x) ρ ≥
               c * (N : ℝ) ^ (-(1 / 4 : ℝ))
   ```

---

## 3. Non-Blocking Observations

- **Proposition 3 ($N^{-1/2}$ sharpness witness) in `research.md`:** Not formalized in `Solution.lean`. This is strictly supplementary context in `research.md` and is **not** requested by `specs/257.md`, which asks only the existence/non-existence of a $c N^{-1/4}$ lower bound.
- **Minor cosmetic item:** In `theorem2_Delta_gen` (L2177), `let B : ℝ := ...` is an unused local binding inside the proof body. Zero effect on definitions, theorem statements, or verification.
- **`#print axioms` coverage:** Only `FE257.fe257_disproof` is printed at L2380; by inspection `fe257_disproof_tol` (L2354) and `fe257_disproof_stationary` (L2365) depend on the identical core lemmas with zero additional axioms anywhere in the file.
