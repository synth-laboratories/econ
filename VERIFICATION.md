# Verification and replay

On 17 December 2026 all three distributed Lean sources were checked offline using Lean 4.36.0 and Mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Each compiled successfully and reported exactly `propext`, `Classical.choice` and `Quot.sound` for `resolution`. Each version's SHA256SUMS inventory binds the source and exported evidence.

Both FE196 proofs passed the offline Lean check with the same three standard axioms. Its unique-optimum assumption is explicit.

FE200 passed the offline Lean check with the same three standard axioms. The proof exhibits two equilibria and makes no uniqueness claim.

FE171 and FE190 passed the same offline checks. Their axiom reports name `FE171.resolution` and `FE190.resolution`, respectively. The FE190 manuscript separately relates first-round dominance to the source paper’s deletion rule.

FE193 passed the same offline checks for `resolution`. The comparison with Feng’s working paper is separate from the formal proof.

FE203 passed the same offline checks for `InventoryRegret.resolution`. The timing comparison with equation (3) is in prose.

FE216 passed the same offline checks for `Blackwell.resolution`. The theorem covers both normalized and arbitrary-mass comparisons.

FE212 passed the same offline checks for `resolution`. The counterexample excludes both pure and mixed local sources.

FE201 passed the same offline checks for `resolution`, covering both general and selectable families.

FE107 passed the same offline checks for `resolution`. A second run with `-Dpp.fullNames=true` confirmed that `choice` denotes `Classical.choice`.

FE073 passed the same offline checks for `resolution` on symmetric games, zero-sum games and their intersection. Its archive directory is `FE73`.

FE142 passed the same offline checks for `resolution`. The formal result transfers the bilateral guarantee without assuming a decimal value.

FE220 passed the offline check for `resolution` with the same three standard axioms. Its simultaneous-play lower bound varies the initialization with the horizon.

Harbor checked FE224’s two-bidder example. The final `resolution` uses only `propext`, `Classical.choice` and `Quot.sound`.

FE221 · After a Harbor upload failure, the unchanged checkpoint was replayed locally before continuation. A separate [offline check](solutions/FE221/v1/traces/replay.txt) verified the final file. Harbor issued no final reward for this proof. Only the three standard axioms occur in the report for `resolution`.

FE009 · After a Harbor upload failure, the unchanged checkpoint was replayed locally before continuation. A separate [offline check](solutions/FE9/v1/traces/replay.txt) verified the final file. Harbor issued no final reward for this proof. Only the three standard axioms occur in the report for `resolution`.

FE222 · Harbor checked the proof offline. Only the three standard axioms occur in the report for `resolution`.

FE223 · Harbor verified the Lean proof, which also passed an independent [offline replay](solutions/FE223/v1/traces/replay.txt). The original discovery upload failed after a complete response, so Harbor recorded no discovery reward. The retained response was recovered unchanged. Only the three standard axioms occur in the report for `resolution`.

FE001 · After a Harbor upload failure, the retained formalization was continued from the unchanged checkpoint. The final [offline replay](solutions/FE1/v1/traces/replay.txt) verified the proof. The separately checked absolute-moment supplement is documented in the execution record. The interrupted Harbor trial received no final proof reward. Only the three standard axioms occur in the report for `resolution`.

FE231 · Harbor verified the Lean proof, which also passed an independent [offline replay](solutions/FE231/v1/traces/replay.txt). Only the three standard axioms occur in the report for `resolution`.

FE209 passed an independent offline Lean check after a Harbor upload failure. The replay of `resolution` reports only the three standard axioms. See [the log](solutions/FE209/v1/traces/replay.txt).

FE191 passed the final Harbor check on the persistent continuation with the same three standard axioms. The original interrupted trial only checked a partial file.

FE152, FE264, FE266, FE270 and FE271 passed Lean checks. For FE152 the negative result concerns fixed lists. The positive construction changes the lists. For FE266 global optimality also uses Nutz and Zhang’s Proposition 3.12. For FE271 the game is fixed before the step and the starting point can depend on the step.

FE251, FE252, FE254 and FE262 passed Lean checks. FE252 uses the exact best response and allows supports with distinct endpoints. FE262 establishes multiplicity in one fixed game. Neither result answers a different question that imposes a common full support or asks only for existence.

FE207 and FE214 passed their final Harbor checks. The [diameter growth bound](solutions/FE207/v1/review/corollary.md) and [quadratic time estimate](solutions/FE214/v1/review/corollary.md) were checked in separate Lean extensions. FE178, FE226 and FE260 recorded zero on the original verifier. Later offline checks passed on the same source bytes. See the original rewards and replay records for [FE178](solutions/FE178/v1/traces/), [FE226](solutions/FE226/v1/traces/) and [FE260](solutions/FE260/v1/traces/). The original scores stand.

The editions below began with a supplied mathematical argument and a list of imports. The formalizer received no previous Lean proof body. The original drafting prompts are incomplete. Each new record starts with the disclosed inputs, includes the failed attempts and ends with the automated reviews. These are formalization records. They carry no discovery score or claim of priority.

Each source passed Lean 4.36.0 and kernel replay twice, once during the recorded session and once from the exact release file. The version directories include the compiler diagnostics, the assumptions of the named theorem and a script to reconstruct the source from recorded edits. Human review of statement fidelity remains pending.

- [FE241](solutions/FE241/v1/lean/replay.json) · `740ed14818f03c5f09a6d693df0fdd34bbd96c18590b1ebf865990fa7cb044e3` · [Statement review](solutions/FE241/v1/review/scope.md)
- [FE255](solutions/FE255/v1/lean/replay.json) · `398181bee04a9c91439335e162f919a7f019840e622618e39341a4966e209724` · [Statement review](solutions/FE255/v1/review/scope.md)
- [FE261](solutions/FE261/v1/lean/replay.json) · `6edcd23bf74dd39c9553fcc712106c2a7cbb6b910698b7ac72c52ff273e1417d` · [Statement review](solutions/FE261/v1/review/scope.md)
- [FE274](solutions/FE274/v1/lean/replay.json) · `6e024986ec541929c49cc4c7a09b004ae907720e5967a9d0c7f20b611b13ad45` · [Statement review](solutions/FE274/v1/review/scope.md)
- [FE275](solutions/FE275/v1/lean/replay.json) · `80dbdddf4ce59e143b3978f673a4370ec465c0502e6277c1f1cc89c9ee7519f2` · [Statement review](solutions/FE275/v1/review/scope.md)
- [FE257](solutions/FE257/v1/lean/replay.json) · `62f536ed18abd9e943ade45349d2e823910a4477b4c840d458ba98336e9d9240` · [Statement review](solutions/FE257/v1/review/scope.md)
- [FE265](solutions/FE265/v1/lean/replay.json) · `0faa047707555953b5a7e44e4c75c76c5c6e0b5070f75deedd3fe91202498fc3` · [Statement review](solutions/FE265/v1/review/scope.md)
- [FE277](solutions/FE277/v1/lean/replay.json) · `80d30859c9339e475ab40465fcb984f12c2f80d5ae4918c3ed1ce9559719b34e` · [Statement review](solutions/FE277/v1/review/scope.md)
- [FE202](solutions/FE202/v1/lean/replay.json) · `adf29c1655113626aff482f9ba9b054ba265d109134bd1301a99797d54f6a11e` · [Statement review](solutions/FE202/v1/review/scope.md)
- [FE284](solutions/FE284/v1/lean/replay.json) · `ff94cd4970e4f81a162ecd64c7bd8ed7b9a1e0325c8d2b8814fdce2c9b2cf102` · [Statement review](solutions/FE284/v1/review/scope.md)
- [FE194](solutions/FE194/v1/lean/replay.json) · `682343defeb9e3de5ee7ece15a925796f58a1acd4913987a6d137e369356afdd` · [Statement review](solutions/FE194/v1/review/scope.md)
- [FE206](solutions/FE206/v1/lean/replay.json) · `5ef29c1bb14fb4111c8cff7caa838cf9cc0c9766854ea7fe52253452e53c26a6` · [Statement review](solutions/FE206/v1/review/scope.md)
- [FE210](solutions/FE210/v1/lean/replay.json) · `1ce28b784b739afa5b4c9ced72e03040aca5dbff1e98569a6533ab6840e60003` · [Statement review](solutions/FE210/v1/review/scope.md)
- [FE253](solutions/FE253/v1/lean/replay.json) · `a3d6a6f42a7e6fb721e53c3fb468b505f61817f80811dcf8f7109a5c3d59f64f` · [Statement review](solutions/FE253/v1/review/scope.md)
- [FE309](solutions/FE309/v1/lean/replay.json) · `0ed14664db16a657822825fd1dab809a9fb897af566726c8af4117cd21b7642b` · [Statement review](solutions/FE309/v1/review/scope.md)
- [FE326](solutions/FE326/v1/lean/replay.json) · `d488851067b6084daef847d1ba9cfca89e68a5bf34e8355a10bc7eec4893f6b1` · [Statement review](solutions/FE326/v1/review/scope.md)
- [FE327](solutions/FE327/v1/lean/replay.json) · `5dc143cf7164cd221b014ff820f12fae34493aba0201aa603d12aa37cc69854e` · [Statement review](solutions/FE327/v1/review/scope.md)
- [FE285](solutions/FE285/v1/lean/replay.json) · `301ed3485ecf37400ac35692290f9d7e40b854e8b0ea787d59626d02f9d5ccfd` · [Statement review](solutions/FE285/v1/review/scope.md)
- [FE281](solutions/FE281/v1/lean/replay.json) · `9cada5125549794ad29c61cf647d842dda0c6f289426708b290aa1b8f6cdcf81` · [Statement review](solutions/FE281/v1/review/scope.md)
- [FE279](solutions/FE279/v1/lean/replay.json) · `28e39f38760cc31a2a06ef35a4206a5d8872fb137805509ede68f98c946ad662` · [Statement review](solutions/FE279/v1/review/scope.md)
- [FE229](solutions/FE229/v1/lean/replay.json) · `3935defc06ccf9d0dd63f834bae4d6733569116f1ecf84414433e3a8f43e18de` · [Trace and replay](solutions/FE229/v1/traces/README.md)
- [FE233](solutions/FE233/v1/lean/replay.json) · `148e43d199cd635cf1c0d723499ea63d79280b897276e5dbcc708cbaf953a006` · [Trace and replay](solutions/FE233/v1/traces/README.md)
- [FE244](solutions/FE244/v1/lean/replay.json) · `8c4cf1096f3dc47b82d98fc3289019cd73c1101cf4d106ee16ba187be3d0cafe` · [Trace and replay](solutions/FE244/v1/traces/README.md)
- [FE278](solutions/FE278/v1/lean/replay.json) · `41d26e458cbca85b818410883c5949a5cd903b3762edf86c66e6f9505a6a743e` · [Trace and replay](solutions/FE278/v1/traces/README.md)

The checks used a prepopulated Lake project. With Elan, Python 3.11+ and access to the pinned dependencies, the corresponding source checks from this repository are

```sh
set -e
for edition in solutions/FE*/v*/; do
  python3 -B validate.py --json "$edition"
  (
    cd "${edition}lean"
    lake update
    lake exe cache get
    if test -f Model.lean; then lake build Model; fi
    if test -f Paper.lean; then
      lake env lean -o Solution.olean Solution.lean
      lake env sh -c 'LEAN_PATH=.:$LEAN_PATH lean Paper.lean'
    else
      lake env lean Solution.lean
    fi
  )
done
python3 -B -m unittest discover -s tests -p test_fe189.py
```

The validator checks structure and digests. The FE189 replay test reconstructs checkpoints from saved outputs. Neither calls a model. Fresh model sampling can differ.

## Execution records

The ZIPs preserve production prompts, follow-ups, outputs and available runner evidence, including unsuccessful attempts. The provenance manifests describe coverage and sampler limitations. Runner thread identifiers are replaced by a redaction marker. FE094 also omits opaque request key fields. ZIP digests refer to the exported archives. Historical receipts may retain original event-stream hashes. The research drafts and historical prompts preserve their original editorial context. Publication status is given in the [index](README.md).
