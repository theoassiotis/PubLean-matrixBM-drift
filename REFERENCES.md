# Mathematical references

The formalisation follows *On the singular values of complex matrix Brownian
motion with a matrix drift*, arXiv:2107.05028v2, revised 29 May 2022. Its
numbered bibliography supplies the literature references used in the
source-paper statements and proofs. [Paper](https://arxiv.org/abs/2107.05028v2)

The mathematical inputs include Gaussian change of measure, unitary Haar
integration and Bessel determinant identities in §2; one-dimensional
diffusion theory, Karlin–McGregor determinants and eternal-survival Doob
transforms in §3; Rogers–Pitman Markov intertwinings, reflected diffusions,
scale–speed duality and Gibbs links in §4; entrance laws and edge processes
in §5; and singular SDE and determinantal correlation identities in
Appendices A and B. The source modules contain more specific mathematical
comments and citations at their points of use.

The package uses Lean and Mathlib, with exact public revisions in
`lake-manifest.json`. Bundled companion libraries supply proved stochastic,
reflection, integration and determinantal infrastructure. Their local source,
licences and required attributions are described in
[DEPENDENCIES.md](DEPENDENCIES.md) and
[THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md).

[CORRESPONDENCE.md](CORRESPONDENCE.md) identifies the proved declarations
and explicit hypotheses. [CORRECTIONS.md](CORRECTIONS.md) records printed
formula issues, conventions, alternative proofs and scope restrictions.
