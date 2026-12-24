# FE261 · Review decision

**Full answer to the listed question. Human technical review pending.**

No. Even for smooth, bounded, action-only utilities and smooth, type-independent initial profiles, the literal density formulation with no singular component can fail to admit any solution at all sufficiently small discounts $\delta > 0$.

## What to check

The question quantifies universally over all admissible triples $(\mu^0, U, M)$ fixed independently of $\delta$, asking whether each admits a threshold $\delta_0 > 0$ such that at least one solution pair $(m, \Phi)$ exists for every $0 < \delta < \delta_0$. To refute it, it suffices to exhibit one admissible triple and prove nonexistence on some interval $(0, \delta_1]$ with $\delta_1 > 0$.

In `FE261.fe261_disproof`, the counterexample sets $M = 1$, $\mu^0_y(dx) = 2(1-x)\,dx$ (independent of $y$, hence continuous in total variation), and $U(x,y,m) = x$ (bounded in $[0,1]$ on the entire signed-measure ball $\|m\|_{\mathrm{fam}} \le 2$, with modulus $\omega(r) = r$ and uniform family-norm Lipschitz constant). The theorem `counterexample_no_solution` proves that no literal-density solution exists for any $\delta \in (0, 1/4]$ using the coupled Bellman bound and exact rational certificate $I(1/4) = 19/24 < 1$. Instantiating $\delta = \min(\delta_0/2, 1/4)$ refutes `FE261Statement`.

Every clause of `specs/261.md` was checked for exact fidelity and polarity safety: `tvNorm` matches $\sup_{|f|\le 1}|\int f\,d\nu|$ (no spurious $1/2$ factor); `FamilyBall` enforces `BddAbove` so `Real.sSup` is never junk-valued; `AdmissiblePrimitives` enforces $0 \le U \le M$ on all signed-measure families with family norm at most $2$ and uses Mathlib's product $\ell_\infty$ metric (conservative for a disproof, and satisfied under $\ell_\infty$, $\ell_2$, and $\ell_1$ alike by $U = x$); `IsSolution` requires $\mu^0_y$-a.e. positive denominator (allowing vanishing on null sets such as $\{1\}$), integrability, literal density equality without singular component, and the pointwise Bellman equation; and the nonexistence proof does not rely on `m.tvCont`.

The companion analytical manuscript also establishes the sharper threshold $\delta_* \approx 0.341249$ (unique real root of $12\delta^3 - 3\delta^2 + 26\delta - 9 = 0$), two further counterexamples (uniform $\mu^0_y$ with $U = 1 - \sqrt{1-x}$, and heterogeneous $\mu^0_y$ with non-monotone $m_0$-coupled utility), and existence for every $\delta > 1/2$ in the primary counterexample.

## Prior work

Yoshioka, Tsujimura, and Tanaka (2025/2026, `arXiv:2506.02644` §5) leave small-discount existence open under equations (24)–(25). Classical condensation bounds of Kingman (1978) and Bürger–Bomze (1996) treat myopic mutation-selection balance ($\Phi \equiv U$), where $\Delta = \eta$; here the forward-looking Bellman equation reverses that inequality to $\Delta \le \eta$. [Detailed comparison with sources](prior.md). We make no claim of priority.

## Verification

`FE261.fe261_disproof` in `Solution.lean` (929 lines) passed two independent Lean `4.36.0` kernel replays with zero `sorry`s, zero `axiom`/`unsafe`/`native_decide` declarations, and standard axioms `[propext, Classical.choice, Quot.sound]` only:

- **Replay 1** (`replay.json`, `2026-12-24T05:15:32Z`): `replay_passed: true`, compile `6.54s`, replay `4.53s`
- **Replay 2** (`replay2.json`, `2026-12-24T05:17:22Z`): `replay_passed: true`, compile `6.74s`, replay `3.62s`
- **Source SHA-256:** `6edcd23bf74dd39c9553fcc712106c2a7cbb6b910698b7ac72c52ff273e1417d`
- **Olean SHA-256:** `b186d2cd0526821a911e7f8b11e67cbdc7b495e1ce1aae2ee87f3d36d9ce479c`
- **Independent Lean scope review:** `ACCEPT` (`scope-review.md`).
- **Independent mathematical review:** `verified` / `full` / `novel` (`review.md`).

## Limits of the record

The Lean proof formalizes `FE261.fe261_disproof` via nonexistence on $(0, 1/4]$ (using $I(1/4) = 19/24 < 1$) together with the general condensation obstruction theorem; it does not formalize the sharper threshold $\delta_* \approx 0.341249$, the two additional corollaries, or large-discount existence for $\delta > 1/2$. Those results rest on the independently reviewed analytical manuscript and companion Python verification script. Compiler replay confirms only the named formal statement. Interpretation, economic significance, and literature comparison remain open to human scrutiny.
