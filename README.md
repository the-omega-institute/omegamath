# OmegaMath

**English** | [简体中文](README.zh-CN.md)

OmegaMath is a mathematics library for Lean 4.35.0. You can build and import it with the [pinned Lean toolchain](lean-toolchain) alone. The [Lake manifest](lake-manifest.json) has no external packages.

## Build and import

Install the pinned toolchain and run this command from the repository root.

```sh
lake build
```

Import the module you need in your Lean file. This example proves that the square of a product of natural numbers is the product of their squares.

```lean
prelude
import OmegaMath.Data.Nat

example (a k : Omega.Nat) :
    Omega.Eq ((a.mul k).mul (a.mul k)) ((a.mul a).mul (k.mul k)) :=
  Omega.Nat.square_mul a k
```

The release includes three libraries. `OmegaInit` exposes Lean's Init interfaces. `OmegaMathlib` implements a subset of Mathlib in pure Lean. `OmegaMath` contains the project mathematics in `src/OmegaMath/`.

CI compares public interfaces against a pinned Mathlib in a [separate Lake workspace](checks/mathlib/lakefile.toml) and replays proofs on the strict foundations. Host proofs that require Mathlib live in the `D5.*` modules of trureturing.

## Guides

- [Releases and downstream installation](docs/release.md) covers pinning a version, verifying an archive and importing it into another project.
- [Architecture and verification](src/README.md) covers the six volumes, backend selection and kernel audits.
- [Migration guide](skills/omega-math-migration/SKILL.md) explains how to port Lean Init or Mathlib declarations and verify correspondence.
- [Maintainer guide](.chrono-harness/USAGE.md) explains how to set up repository tools and check pull requests.

## Source and license

OmegaMath was extracted from The Omega Institute's [trureturing source tree](https://github.com/the-omega-institute/trureturing/tree/f0efd769822c578f4467c2a9e7e590e2ea219d8d/src) at commit `f0efd769822c578f4467c2a9e7e590e2ea219d8d`. The source retains its original copyright notices and is distributed under the [Apache License 2.0](LICENSE).
