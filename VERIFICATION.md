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

The checks used a prepopulated Lake project. With Elan, Python 3.11+ and access to the pinned dependencies, the corresponding source checks from this repository are

```sh
set -e
for edition in FE94/v1 FE188/v1 FE189/v1 FE196/v1 FE196/v2 FE200/v1 FE171/v1 FE190/v1 FE193/v1 FE203/v1 FE216/v1 FE212/v1 FE201/v1 FE107/v1 FE73/v1 FE142/v1 FE220/v1 FE224/v1 FE191/v1 FE221/v1 FE9/v1 FE222/v1 FE223/v1 FE1/v1 FE231/v1 FE209/v1; do
  python3 -B validate.py --json "solutions/$edition"
  (
    cd "solutions/$edition/lean"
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
