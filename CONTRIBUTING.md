# Contributing to FrontierEcon

## Corrections and earlier work

Open an issue identifying the problem ID, version and exact passage, hypothesis or theorem in question. Include the relevant source and explain how it affects the result. For a proposed correction, link the issue in a pull request and preserve the original version.

## Reviewing a submission

Distinguish the economic claim, the formal theorem and the correspondence between them. Cite any extra assumptions explicitly. Include the model and toolchain versions for a reproduction. Keep credentials, personal data and private discussions out of submissions.

See [verification and replay](VERIFICATION.md).

## Local checks

Use Python 3.11 or newer and Ruff 0.16.4. From a clean checkout, run

```sh
python3 -m pip install ruff==0.16.4
make lint
make test
```

The lint command checks Python style, local Markdown links, submission structure, trace provenance and SHA-256 inventories. The tests include FE189 checkpoint reconstruction. Neither command invokes a model or compiles submitted code. Follow [verification and replay](VERIFICATION.md) to check the Lean sources separately.

Use the [style guides](standards/README.md) when preparing a manuscript, figure, one-pager, formalization or review. For Python, use type annotations for new public functions, descriptive names and the formatting rules in ruff.toml. Run `ruff format .` to fix layout. Keep published evidence immutable. Place substantive revisions in a new version directory and explain the changes.
