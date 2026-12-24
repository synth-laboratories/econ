# FE275 · Review decision

**Full answer to the listed question. Human technical review pending.**

No. At $n = 3$, $b = 4$, $c = 1$, and $\varepsilon = 1/4$, the reactive-$3$ strategy $p(d_1, d_2, d_3) = \frac{1}{2} + \frac{1}{4}(d_1 + d_3 + d_1 d_2 - d_2 d_3)$ is a partner against all nominal memory-$3$ deviations (including those using both players' histories) yet is not affine and therefore does not belong to the candidate family.

## What to check

The question asks whether, for every admissible $n \ge 1$, $b > c > 0$, and $0 < \varepsilon < 1/2$, every reactive-$n$ partner at $\varepsilon$ must belong to the candidate affine family. One valid counterexample refutes the universal claim.

In `FE275.fe275_disproof` (supported by `FE275.pCounter_counterexample`), the witnesses are $n = 3$, $b = 4$, $c = 1$, $\varepsilon = 1/4$, and `FE275.pCounter`. The theorem proves that `pCounter` is reactive-$3$, takes values in $\{1/2, 3/4, 1\} \subseteq [0, 1]$, achieves $\pi_{1/4}(q, \text{pCounter}) = 2 = \pi_{1/4}(\text{pCounter}, \text{pCounter})$ for every valid nominal memory-$3$ strategy $q$ (via the exact Bellman potential `hBias` and stationary cancellation), satisfies $\pi_u(\text{pCounter}, \text{pCounter}) = 3/(1 + 2u) \to 3 = b - c$ as $u \downarrow 0$ with the nominal rule fixed, and fails membership in `InCandidateFamily` via the nonzero cross-difference $p(1,1,0) - p(1,0,0) - p(0,1,0) + p(0,0,0) = 1/4 \ne 0$.

The formalization matches `specs/275.md` verbatim across action encoding, payoff signs, independent flip probability, focal-player history perspective, unique stationary distribution for $u \in (0, 1/2)$ (proved via Doeblin $L^1$-contraction), right-hand limit $\lim_{u \downarrow 0}$, unrestricted memory-$n$ deviations, and candidate-family formula. `Solution.lean` formalizes Track A (the exact disproof of the posed universal question), not the supplementary full characterization of all reactive-$n$ partners and $n \in \{1, 2\}$ tightness proved in `research.md` Theorem 2.

Independent automated Lean fidelity and scope review (`scope-review.md`): **`ACCEPT`**.

## Prior work

Glynatsi, Akin, Nowak, & Hilbe (PNAS 2024, SI pp. 15–17, Remark 1(ii), Eq. (52)) define the affine equalizer family and ask the question; SI Theorem 8 treats approximate equilibria rather than exact partners at fixed $\varepsilon > 0$. Press & Dyson (2012, PNAS), Akin (2016), and Lesigang et al. (2025, Theorem 3.1; 2026, p. 2) treat memory-$1$ strategies and best-response structure. [Detailed comparison with sources](prior.md). We make no claim of priority.

## Verification

`FE275.fe275_disproof` and `FE275.pCounter_counterexample` passed two independent Lean 4.36.0 kernel replays with zero `sorry`, `admit`, `axiom`, `native_decide`, or `unsafe` declarations.

- Source · `Solution.lean` (1,092 lines), SHA-256 `80dbdddf4ce59e143b3978f673a4370ec465c0502e6277c1f1cc89c9ee7519f2`
- Compiled `.olean` SHA-256 · `76a3c65eaa9e097475febe0d7ef3d79c41247a1e0cea67a060395cd976c740`
- Axioms reported by kernel (both declarations) · `[propext, Classical.choice, Quot.sound]`
- Replay 1 (`replay.json`, `2026-12-24T05:11:57Z`) · `replay_passed: true` (compile `5.71s`, replay `8.36s`)
- Replay 2 (`replay2.json`, `2026-12-24T05:13:22Z`) · `replay_passed: true` (compile `4.63s`, replay `2.24s`)
- Supporting exact-rational checks (`verify.py`, audited in `review.md`) · 128-pair full-state Bellman check, $64 \times 64$ stationary solves against 12 memory-$3$ deviations, 6 noise levels down to $u = 1/1000$, and $u = 0$ reachability confirm $((1,1,1), (1,1,1))$ is the unique closed communicating class.

## Limits of the record

The formal Lean proof establishes the disproof of the universal claim in `specs/275.md`; the broader Theorem 2 characterization, $n \in \{1, 2\}$ affirmative case, and universal $n \ge 3$ family appear in `research.md` and `review.md` (`correctness: verified`) but are not formalized in `Solution.lean`. The prior-art assessment relies on the offline 2026-12-21 rescan record in `data/impact109.csv`. Kernel replay verifies the named formal statement only; interpretation, economic significance, and literature comparison remain open to human scrutiny. **Human technical review pending.**
