# Verification and Reproduction

[Overview](../README.md) · [Independent specification](../Challenge.lean) ·
[Proofs](../Solution.lean) · [Proof guide](Proof.md) ·
[Module inventory](Modules.md) ·
[Clean Linux run log](verification/clean37.log) ·
[Post-rebase log](verification/rebased37.log) ·
[Palomar static log](verification/registry.log) ·
[Input manifest](verification/sources.sha256)

This document records the single-pass Linux x86-64 verification executed on
2026-12-28 UTC, the post-rebase axiom confirmation, the comment-only standalone
packaging check, and the offline `PalomarSubmission` static audit. These
records constitute a local self-assessment rather than hosted Palomar execution
or independent peer review.

## Observed timings and resource usage (x86_64 Linux)

On 2026-12-28 UTC (`03:03:15Z` to `03:17:26Z`), starting from a clean project
archive with only `.lake/packages` restored from the pinned Mathlib v4.36.0
cache and no pre-existing `.lake/build`, the single-pass script
[`VERIFY_JOBS=2 bash scripts/verify.sh`](../scripts/verify.sh) completed in
**851.37 seconds (14 minutes 11 seconds)** with exit status `0`, zero build
errors, and zero warnings. Inside the same pass,
[`scripts/compare.sh`](../scripts/compare.sh) ran Lake Comparator inside
`bubblewrap` against both `con-ron --jobs=2 --verified` and Lean 4.36.0's
default kernel on one solution export. The verbatim 41,309-byte log is archived
at [`docs/verification/clean37.log`](verification/clean37.log) (SHA-256
`3f0583080f54837fbc5bca564fca17f2bd1cc87d07e3d802e10338c2a6da128a`).

| Stage | Elapsed seconds | Largest child max RSS (KiB) | Peak sampled process-tree RSS (KiB) | Outcome |
| --- | ---: | ---: | ---: | --- |
| Fresh project build (`Solution` and `Challenge`, `248` proof modules) | 592.55 | 3,053,572 | 4,092,936 | Exit `0`, `0` errors, `0` warnings |
| Static source and metadata audit (`scripts/audit.py sources`) | 0.31 | 104,220 | 368 | `250` `module` files (max `995` lines), `37` matched slots, `0` forbidden primitives |
| Pinned dependency audit (`scripts/audit.py dependencies`) | 0.26 | 89,776 | 244 | `9` pinned packages clean; `Challenge` `trust_level: high` |
| Exact integer walk check (`scripts/finite.py`) | 0.03 | 13,040 | 184 | Exact match on $R_0, \dots, R_5$ and sum `27413/20736` |
| Type and axiom queries (`Axioms.lean`, `177` declarations) | 2.06 | 3,753,968 | 3,960,704 | All `37` `#check`s and `177` `#print axioms` in `[propext, Classical.choice, Quot.sound]` |
| Lake Comparator total (`scripts/compare.sh`) | 256.32 | 1,161,364 | 7,466,700 | Exit `0` (`Your solution is okay!`) |
| &nbsp;&nbsp;of which `leanexport` (sampling span) | 31.02 | — | 7,352,456 | Exported `Challenge` and `Solution` closures |
| &nbsp;&nbsp;of which `con-ron --jobs=2 --verified` (sampling span) | 16.01 | — | 519,668 | `con-ron: accepted 72640 declarations (--verified)` |
| &nbsp;&nbsp;of which Lean default kernel (`leanchecker`, sampling span) | 183.12 | — | 6,727,400 | `Lean default kernel accepts the solution` |
| **Whole measured run** | **851.37** | **3,753,968** | **7,486,416 (~7.14 GiB)** | **Passed (`2026-12-28T03:17:26Z`)** |

In [`scripts/measure.py`](../scripts/measure.py), `largest_child_maxrss_KiB`
reports Linux `getrusage(RUSAGE_CHILDREN)` peak RSS, while
`sampled_tree_rss_KiB` sums resident memory across the descendant process tree
at approximately one-second intervals. Individual kernel rows report first-to-last
observation spans and single-process sampled peak RSS. All observed timings and
memory footprints sit comfortably inside Palomar's default
`palomar-namespace-16x32-v1` runner limits (31.4 GiB RAM, 350-minute job
budget, 60-minute initial `con-ron` cap).

## Scope of verification

1. **Independent specification and proof isolation.**
   [`Challenge.lean`](../Challenge.lean) imports only `Mathlib` and reproduces
   the public model definitions from
   [`CubicXY/Statement.lean`](../CubicXY/Statement.lean) and the seven model
   extension files (`SectorModel`, `TwistModel`, `HeatModel`, `ThermalState`,
   `ThermalKernel`, `ThermalOrder`, `DistanceModel`) verbatim. Its 37 private
   specification postulates (`private axiom spec_*`) are strictly confined to
   `Challenge.lean`. [`Solution.lean`](../Solution.lean) and its 247 imported
   modules under [`CubicXY/`](../CubicXY/) never import `Challenge.lean`, have
   zero unused modules, contain zero `sorry`, `admit`, `native_decide`, or
   extra axioms, and prove all 37 comparison targets directly.
2. **Axiom whitelist audit.**
   [`Axioms.lean`](../Axioms.lean) checks all 37 target signatures and prints
   axioms for 177 public and intermediate theorems. Every declaration depends
   solely on `propext`, `Classical.choice`, and `Quot.sound` (axiom transcript
   SHA-256 `873b97b785945fae3d03ae889d08ded04849d53f3f691cdcfc3895da90c26d83`,
   reconfirmed byte-for-byte after rebasing in
   [`docs/verification/rebased37.log`](verification/rebased37.log)).
3. **Dual-kernel Lake Comparator replay.**
   [`scripts/compare.sh`](../scripts/compare.sh) verifies that the committed
   [`comparator.json`](../comparator.json) carries only the four submission
   fields (omitting `external_kernels`), writes a temporary configuration adding
   the hash-checked binary `/opt/palomar/bin/con-ron --jobs=2 --verified`, and
   runs `lake comparator` inside `bubblewrap` (`scripts/bwrap-threads.sh`
   preserves deterministic thread and hash-seed settings). Both `con-ron`
   (`72,640` exported declarations) and Lean's default kernel accepted the
   solution export.
4. **Independent integer cross-check.**
   [`scripts/finite.py`](../scripts/finite.py) performs deterministic integer
   convolution on the three coordinate axes through 10 steps using Python's
   standard library (`int` and `fractions.Fraction`) and confirms the exact
   rational return moments $R_0, \dots, R_5$ and their sum `27413/20736`.

## Standalone packaging and integrity fingerprints

After the 2026-12-28 UTC Linux verification run (whose 263-input digest in
[`clean37.log`](verification/clean37.log) was
`8961854a178848eed18b3a4c312db259bdf2d88a8af1aab0e57c529cbc1c8345`), standalone
packaging updated only documentation, Palomar v0.4 metadata, and standalone
packaging scripts (`README.md`, `formalization.yaml`, `CITATION.cff`, `docs/`,
`.github/workflows/palomar-preflight.yml`, `scripts/check.py`, plus two comment
headers in `scripts/audit.py` and `scripts/verify.sh`), together with
comment-only cleanup across 30 `.lean` files replacing private monorepo commit
references and internal note numbers with public repository references and
self-contained descriptions. **Every non-comment Lean token across all 250
`.lean` files is byte-for-byte identical to the VM-verified build**, enforced
by the comment-stripped digest in [`scripts/check.py`](../scripts/check.py).

| Item | Checked value |
| --- | --- |
| Verification host (VM run) | `x86_64` Linux, Python `3.12.3`, `bubblewrap 0.12.0` |
| Lean | `4.36.0`, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` |
| Lake | `5.0.0-src+611c117` |
| Mathlib | `v4.36.0`, commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (`9` pinned packages) |
| `con-ron` (Linux VM run) | `v4.37.0-rc2`, SHA-256 `ef7244959fe53aa85dfab5ce08ae0d53c3830f24258871620c8c10957287d5de` |
| `bwrap` (Linux VM run) | `0.12.0`, SHA-256 `edbc45ca6d36a62a20856a62a2120ca62d736b00bf05327262d5c23acd18bf0a` |
| `LICENSE` SHA-256 | `cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30` (verbatim Apache-2.0) |
| VM pre-packaging inputs (`263` files) | `8961854a178848eed18b3a4c312db259bdf2d88a8af1aab0e57c529cbc1c8345` |
| Non-comment Lean SHA-256 (`250` files) | `9ead20e961b6c7ac74d3c809b0659e40168f70ea4419db8c27bb0a4b0389b86e` |
| Current Lean SHA-256 (`250` files) | `8011bb255255749feef9ced5da15f876e08f5ff7bacf97efc84d2c2294314199` |
| Current Inputs SHA-256 (`266` files) | `7aab5c630bfad62e3fb2d60ae3e235d138c477360ac4c796b2f42cbee444a26e` |
| Lean source inventory | `250` `module` files, `38,313` physical lines; longest file [`CubicXY/Paths.lean`](../CubicXY/Paths.lean) (`995` lines); [`Challenge.lean`](../Challenge.lean) `903` lines / `47,060` bytes |
| Standalone checkout size | `275` files, `1,845,448` bytes (~`1.76 MiB`; limit `500 MiB`) |

## PalomarSubmission static audit

Against a pinned checkout of
[`PalomarRegistry/PalomarSubmission`](https://github.com/PalomarRegistry/PalomarSubmission/tree/e6254aed82dfc3bace3b4a7109c2c29a1cca56e8)
at commit `e6254aed82dfc3bace3b4a7109c2c29a1cca56e8`, we validated
`formalization.yaml` (v0.4), `inspect_lean_sources` (`250` `module` files,
`errors = []`), `reject_committed_build_artifacts`, `comparator.json`,
canonical Apache-2.0 `LICENSE`, toolchain `leanprover/lean4:v4.36.0`, and all
nine pinned manifest dependencies. Results are recorded in
[`docs/verification/registry.log`](verification/registry.log).

## Reproducing from a fresh checkout

Offline source, metadata, non-comment digest, manifest, and integer walk
checks (no Lean installation required):

```sh
python3 -B scripts/check.py --manifest
python3 -B scripts/finite.py
```

Full Linux x86-64 clean build, audit, and dual-kernel comparator replay (with
`elan`, Lean 4.36.0, `/opt/palomar/bin/con-ron`, `/opt/palomar/bin/bwrap`, and
`PalomarSubmission` installed):

```sh
export PATH="$HOME/.elan/bin:/opt/palomar/bin:$PATH"
export LEAN_NUM_THREADS=1 LEAN_IMPORT_WORKERS=1
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 PYTHONHASHSEED=0
export GIT_OPTIONAL_LOCKS=0
lake exe cache get
VERIFY_JOBS=2 bash scripts/verify.sh
```

Once the repository is public,
[`.github/workflows/palomar-preflight.yml`](../.github/workflows/palomar-preflight.yml)
runs the official `PalomarRegistry/PalomarSubmission` workflow pinned at
`e6254aed82dfc3bace3b4a7109c2c29a1cca56e8` on `palomar-standard-v1`.
