# Verification report

The paper is arXiv:2107.05028v2, revised 29 May 2022. The toolchain is
Lean 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`.
Mathlib is fixed at `56a005855ea17e0b0958f73ec801ae140b0a1679`.
[Source identity and dependencies](verification/source.json)

## Historical proof checks

The following checks completed on 6 December 2026 on the mathematical sources
and configurations from which this snapshot was prepared. The results apply
to the original module and dependency arrangements. Source preservation checks
connect those sources to this package. The relocated Lake configuration and
local dependency arrangement have no fresh clean-build result in this report.

| Check | Targets | Outcome | Historical excerpt |
| --- | ---: | --- | --- |
| Ordinary project build | 6,777 jobs | Exit 0 | [Build](verification/evidence/ordinary-build.txt) |
| Matrix | 2 | Comparator and Lean kernel accepted, exit 0 | [Matrix](verification/evidence/matrix.txt) |
| Conditioning | 3 | Comparator and Lean kernel accepted, exit 0 | [Conditioning](verification/evidence/conditioning.txt) |
| Arrays | 7 | Comparator and Lean kernel accepted, exit 0 | [Arrays](verification/evidence/arrays.txt) |
| Section 5 | 6 | Comparator and Lean kernel accepted, exit 0 | [Section 5](verification/evidence/section5.txt) |
| Origin | 2 | Comparator and Lean kernel accepted, exit 0 | [Origin](verification/evidence/origin.txt) |
| Appendices | 6 | Comparator and Lean kernel accepted, exit 0 | [Appendices](verification/evidence/appendices.txt) |
| Matrix additional kernels | Same 2 | con-leche, Nanoda and Lean accepted, exit 0 | [Additional kernels](verification/evidence/matrix-independent-kernels.txt) |

The successful comparisons checked statement agreement and the permitted
transitive axiom set `propext`, `Classical.choice`, `Quot.sound`.
The first Arrays and Section 5 variants failed because their types contained
different generated arithmetic proof constants. The final versions replace
those inline arithmetic tactics with proofs of the same bounds using named
lemmas. Their successful reruns appear above. The earlier rejections remain
in the [Arrays](verification/evidence/arrays-initial-rejection.txt) and
[Section 5](verification/evidence/section5-initial-rejection.txt) excerpts.
An earlier disk-backed Matrix run exhausted temporary storage and was
interrupted, exit 143. The successful run used memory-backed temporary storage.
[Interrupted run](verification/evidence/matrix-disk-interruption.txt)

The compatibility probe exercised additional bundled kernel checkers on a
small equality example. Its scope is that example. The paper's extra-kernel
results are limited to the two Matrix targets.
[Compatibility](verification/evidence/compatibility.txt)

## Evidence identity and excerpting

The text files retain selected historical console lines. Lines exposing
machine paths or development context have been omitted where present.
[Evidence manifest](verification/evidence/manifest.json) records SHA-256
hashes of the input text records and the supplied copies, and the number of
omitted lines. Original module names and historical command paths remain
where they identify a configuration. They refer to the historical arrangement.
[Checker binary hashes](verification/evidence/kernels.sha256)

The mathematical source contract covers every bundled library and comparator
Lean file. The comparator theorem types, proof terms, supporting definitions
and all companion executable tokens are preserved. Only comments and build
path wiring were edited. The bundled TOML configurations route local companion build artifacts to
`.lake/vendor-build/` inside the sandbox's writable root. All six comparator JSON configurations and the
additional Matrix kernel configuration are byte-identical to the historical configurations.
The source manifests record the package's own content identity. Historical
results establish the original checks. They do not certify execution of the
relocated scripts or a clean build of this packaged snapshot.

## Preparation checks on 9 December 2026

The lightweight checks validate file inventory and hashes, executable source
preservation, completeness of local import sources, companion dependency paths,
fixed public pins, the 26 comparator signatures and intentional placeholders,
local documentation links, shell syntax and absence of excluded material.
The detailed outcomes are in [preparation checks](verification/evidence/preparation.txt).

Lean compilation, comparator execution and standalone proof-export replays
were outside these preparation checks. The public verification entry points
are provided in [VERIFICATION.md](VERIFICATION.md).

## Final source and packaging checks on 10 December 2026

A fresh comparison against the fixed source inputs checked all 5,039
mathematical Lean files. Executable content and layout outside comment spans
are identical. The Python scanner handles nested comments and strings and
provides reproducible source fingerprints. These static comparisons establish
source preservation for the packaging edits.

The static checks cover the documentation, all seven manifest package sets,
the displayed signatures and their fingerprints, shell syntax, import-source
completeness, local documentation links and historical evidence copy hashes.
Local companion build artifacts reside under `.lake/vendor-build/`, within
the supported inner sandbox's writable root. The build script checks the
active Lean commit and caps CPU affinity. The source checker validates exact
dependency inventories and signature fingerprints.

These checks do not execute the adapted build or sandbox arrangement.
The completed lightweight outcomes are in
[final preparation checks](verification/evidence/final-preparation.txt).
