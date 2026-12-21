# Quantitative diameter

The [original proof](../lean/Solution.lean) is unchanged. A separate Lean check appended [this suffix](Corollary.lean) to a copy and verified `FE207.Construction.quantitative_diameter`. The lower bound holds along a sequence of unbounded network sizes. It does not assert strict stability or cover the game with edge prices.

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
| `c05ff9a37616db4bf43fe64ca005007f64c151f46c3571c49e0babaa2399deae` | Original |
| `8690671663d94fd6c060307e0c0c3022f453668d591143dec116dac2c448eb08` | Suffix |
| `f3b628b98d42830a80fe6cde2074562246205657666cdd9816f16ca225d2f74f` | Combined source |
