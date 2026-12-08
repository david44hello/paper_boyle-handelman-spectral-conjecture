# Comparator Verification for All 29 Mapped Declarations

This directory holds `Challenge.lean` (all 29 mapped theorem statements of `BoyleHandelman.Paper.Statements` with their proofs left open as `sorry`), `comparator.json`, and `lakefile.toml` for whole-library verification against `BoyleHandelman` using `lake comparator`.

To run standard or paranoid comparator verification on a fresh workspace (copying `comparator/Challenge.lean`, `comparator/comparator.json`, and `comparator/lakefile.toml` alongside `lean/BoyleHandelman/`, `lean/BoyleHandelman.lean`, `lean/lean-toolchain`, and `lean/lake-manifest.json`):

```sh
lake comparator
lake comparator --paranoid
```

To run with an external `nanoda` binary (such as `nanoda 0.4.32`), add to `comparator.json`:

```json
"external_kernels": {
  "nanoda": ["/path/to/nanoda_bin"]
}
```

For the self-contained Mathlib-only 7-theorem flagship unconditional challenge (`RegistryChallenge.lean` vs `RegistrySolution.lean`), run `lake comparator` directly inside `lean/`.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
