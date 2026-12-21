# Expected quadratic running time

The [original proof](../lean/Solution.lean) is unchanged. A separate Lean check appended [this suffix](Corollary.lean) to a copy and verified `FE214.BitMachine.SpeedAudit.quadratic_expected`. The quadratic bounds apply to the specified program, input representation and checking costs. The main file alone proves the logarithmically larger upper bound.

Run from the version directory with the project dependencies installed. The command uses the same file boundary as the recorded check. The suffix relies on declarations in the main file.

```sh
(
  set -eu
  cd lean
  proof=$(mktemp ./CheckXXXXXX)
  trap 'rm -f "$proof"' EXIT
  (cat Solution.lean && printf '\n' && cat ../review/Corollary.lean) > "$proof"
  shasum -a 256 "$proof"
  lake env lean --stdin < "$proof"
)
```

| SHA-256 | File |
| --- | --- |
| `877690f64260218b95c08646b855e0afe0dc7d9458159a1eda944540881a534e` | Original |
| `c05cbc4e2694e0720c78639170fa942e64960e715f36039700c8af2afc396321` | Suffix |
| `9e13443eebfac26d2e6def0fa52bccf7710c29159b0caec1e2f4e6a6282788b1` | Combined source |
