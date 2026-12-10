# Singular values of complex matrix Brownian motion with a matrix drift

A Lean formalisation of results from
[On the singular values of complex matrix Brownian motion with a matrix drift,
arXiv:2107.05028v2](https://arxiv.org/abs/2107.05028v2).

The main results describe the ordered squared singular values of rectangular
complex matrix Brownian motion with deterministic drift, their transition
kernels and their realization by conditioned and interlacing diffusions.
The library includes general scalar conditioning, reflected array
constructions, entrance laws and determinantal factorial measures.

The principal declarations are `MatrixBMDrift.theorem11`,
`MatrixBMDrift.proposition21`, `MatrixBMDrift.theorem14`,
`MatrixBMDrift.corollary16`, `MatrixBMDrift.section3`,
`MatrixBMDrift.section4`, `MatrixBMDrift.section4_without_supplied_dual`
and `MatrixBMDrift.theorem17`. General diffusion statements retain explicit
scalar-law, boundary and uniqueness hypotheses. Coverage includes qualified
results from Sections 4–5 and Appendices A–B.

[CORRESPONDENCE.md](CORRESPONDENCE.md) gives exact declarations, normalization,
coverage and omissions. [CORRECTIONS.md](CORRECTIONS.md) records printed
issues, alternative proofs and scope restrictions.

## Build

Install [Lean using elan](https://github.com/leanprover/elan). Lean 4.35.0 is
selected by `lean-toolchain`. Public dependencies have exact locked revisions.
The six companion libraries are included under `vendor/` as local dependencies.

```sh
lake exe cache get
lake build
```

See [DEPENDENCIES.md](DEPENDENCIES.md) for the dependency graph.

## Verify

The source inventory check needs Python 3.11 or later.

```sh
python3 verification/check.py
bash scripts/verify.sh
bash scripts/verify-comparator.sh --independent
```

The shell scripts run builds and proof checking. Comparator requires Linux,
Bubblewrap and enabled user namespaces. Its 26 intentional challenge proof
placeholders stay outside the default build. The matching solutions provide
proofs with the same statements. [VERIFICATION.md](VERIFICATION.md) explains
the checks.

A fresh Cloud checkout passed the 6,777-job default production build and
source-integrity checks on 10 December 2026. The project and required bundled
companion sources compiled freshly using pinned public dependency caches.
The [verification report](VERIFICATION_REPORT.md) records this build separately
from the historical Comparator, statement/axiom and independent-kernel checks.

## Licence

This project is licensed under the [Apache License 2.0](LICENSE).
See [THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md) for dependency notices.

[Citation](CITATION.cff) · [Mathematical references](REFERENCES.md)
