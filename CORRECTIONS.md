# Mathematical differences and proof routes

Locations refer to *On the singular values of complex matrix Brownian motion
with a matrix drift*, arXiv:2107.05028v2, revised 29 May 2022. This document
distinguishes printed formula issues, equivalent conventions and alternative
proofs, and restrictions of formalised scope. The correspondence table gives
the actual theorem hypotheses. [Paper](https://arxiv.org/abs/2107.05028v2)

## Printed formula issues

### P01 · Central matrix density before Proposition 2.1

The printed normalizer is inconsistent with the time scaling and the Lebesgue
measure in independent Hermitian-entry coordinates. With diagonal real entries
and the real and imaginary parts above the diagonal as coordinates, the
zero-start central density has coefficient

\[
\frac{1}{(2t)^{KN}\Gamma_N^{\mathbb C}(K)},\qquad
\Gamma_N^{\mathbb C}(K)=\pi^{N(N-1)/2}\prod_{j=1}^{N}\Gamma(K-j+1).
\]

For `K=N=1`, it reduces to `exp(−y/(2t))/(2t)`. This fixes both the missing
time power and the coordinate-measure normalization. The theorem
`matrixGaussian_hermitianGram_density` proves the corrected zero-start law.
Proposition 2.1 uses the actual Gaussian Gram pushforward kernel, so (6)
retains its weight-ratio kernel form. The printed arbitrary-start matrix
`₀F₁` density is outside that separate density theorem.
[Implementation](MatrixBMDrift/WishartMatrixDensity.lean)

### P02 · Bessel series in Remark 2.2 and Lemma 5.9

With the one-based column index `j`, the Remark 2.2 series denominator is
`2^(2m+j−1)`. The first series in Lemma 5.9 requires denominator
`2^(2m+ν)`. The following derivative determinant in the paper already uses
the corresponding `ν` power. For positive `z`, these factors follow from

\[
 z^{-\nu/2} I_\nu(\sqrt z)
 =\sum_{m\ge0}\frac{z^m}{2^{2m+\nu}m!\Gamma(m+\nu+1)}.
\]

`besselSeries` uses this normalization; the zero-based matrix column is
`x^j besselSeries j x`. The exact zero-entrance mass and derivative identities
use the same factors. This preserves the main kernel formulas with the
specified Brownian scale and gives the normalized Lemma 5.9 entrance law.
[Bessel definitions](MatrixBMDrift/Bessel.lean) ·
[Entrance normalization](MatrixBMDrift/Section5BesqEntranceMassStrict.lean)

### P03 · Middle expression in (27)

The multiplier of `Ψ^(n)` in the middle expression for the barred weight
must be `∏ᵢ ψ_{λ_(n+1)}(xᵢ)/ψ_{λ_n}(xᵢ)`. The printed reciprocal disagrees
with the determinant on its right and the cancellations in Lemma 4.11.
`relativeDeterminantH` uses the right-hand determinant. Cancelling the
scalar Doob factors gives `relative_doob_density_eq_generalConditionedDensity`.
The correction supplies the intended Proposition 4.8 links and subsequent
array kernels, with their normalization proved.
[Weights](MatrixBMDrift/TwoLevel.lean) ·
[Density cancellation](MatrixBMDrift/TwoLevelDensities.lean)

### P04 · Generator following Lemma 4.11

The displayed generator writes a first derivative in both terms. The SDE
with noise coefficient `√(2a)` has generator `a f″ + b f′`.
`diffusionGenerator` and the reflected equations use this second-derivative
diffusion term. This corrects a typographical discrepancy and agrees with
the scalar and array equations used in the main results.
[Generator](MatrixBMDrift/Conditioned.lean) ·
[Array equations](MatrixBMDrift/Interacting.lean)

### P05 · Last scale–speed identity in the proof of Proposition 4.16

At scale anchor `c`, the invariant identity is

\[
 a(c)m_c(z_1)\widehat m_c(z_2)
 =\frac{\exp(\int_{z_2}^{z_1} b/a)}{a(z_1)}.
\]

The anchor factor and denominator are needed for cancellation. The right side
is independent of the anchor. The implementation uses anchor `1` and absorbs
the constant factor into the dual-speed normalization. The telescoping Gibbs
density therefore keeps the form in Proposition 4.16 and the main array laws.
[Scale and speed](MatrixBMDrift/ScaleSpeedFlux.lean) ·
[Gibbs factorization](MatrixBMDrift/GibbsFactorization.lean)

### P06 · First push index after (48)

Equation (48) indexes the first coordinate by `i=1` and uses its push
`𝔩ᵢ`, while the following sentence assigns zero to `𝔩₀`. The first coordinate
has no predecessor wall, so its own lower push is zero. The zero-based
implementation gives this coordinate no lower neighbour and proves the
absent-wall regulator vanishes. This indexing clarification preserves the
right-edge law and its maximum identity.
[Right-edge equations](MatrixBMDrift/Section5RightEdge.lean)

## Conventions and equivalent formulations

### C01 · §§1.1–2, Brownian scale and singular states

Each real and imaginary coordinate has variance `t`. The horizon likelihood
is `exp(Re tr(MᴴBₜ) − t tr(MᴴM)/2)`. At zero drift a single column has BESQ
dimension `2K`; the scalar radial index in the eigenvalue kernel is `K−N`,
with BESQ dimension `2(K−N+1)`. The literal processes start at the zero matrix,
and the positive-time kernels extend to the PSD cone and closed chamber.
Confluence uses divided derivatives of order `r` with factor `1/r!`, omitting
within-block Vandermonde factors. These conventions also cover the padded
zeros in the unitary formula when `K>N`. They specify the boundary meaning
of Theorem 1.1, Remark 1.2 and Proposition 2.1.
[Matrix specifications](MatrixBMDrift/MatrixStatements.lean) ·
[Confluent formulas](MatrixBMDrift/Bessel.lean)

### C02 · Theorems 1.4 and 1.7, parameter range

Theorem 1.4 retains strict positive ordered initial and drift rows. Theorem
1.7 uses distinct ordered nonnegative spectral coordinates, as required by
the Bessel coefficients and §4.2. A zero smallest coordinate is allowed.
Rate zero permits any positive constant eigenfunction and leaves the
transformed scalar law unchanged. Repeated drift eigenvalues in Theorem 1.1
have a confluent kernel interpretation; the distinct-rate eternal-survival
conditioning theorem does not assert that repeated-rate conditioning has
positive probability. These distinctions preserve the respective main scopes.
[Conditioning specification](MatrixBMDrift/Conditioned.lean) ·
[Array specification](MatrixBMDrift/Interacting.lean)

### C03 · §§4.1–4.3, dual boundary and local-time orientation

The BESQ dual has interior drift `2−δ` before absorption at zero. Its scalar
interior density is a killed kernel. A reflected dual row in the array instead
stays above its positive moving wall. For right one-sided local times use
particle minus lower wall and upper wall minus particle. If the literal upper
gap is particle minus upper wall, use left local time, with the negative
Tanaka sign. The pushes equal one half of these correctly oriented local
times. The strict-spectral Gibbs array theorem proves these identities with
the specified occupation approximation, preserving (38)–(39).
[Local-time implementation](MatrixBMDrift/Section4LocalTimeArrayTanakaProcess.lean)

### C04 · Propositions 4.12–4.13 and 5.4–5.5, causal lower dynamics

The lower process is autonomous after sampling both initial rows. Its Markov
law is tested in the lower history enlarged by the initial upper row, and
upper drivers are independent of that data and the whole lower trajectory.
An initial Gibbs pair marginal and a marginal lower Markov law alone can
allow the upper initial row to disclose future lower information. The formal
premises make the causal interpretation in the printed construction explicit.
The original-basis array construction supplies that interpretation.
[Two-level interfaces](MatrixBMDrift/TwoLevel.lean) ·
[Degenerate projections](MatrixBMDrift/Section5DegenerateProjectionsMain.lean)

## Alternative proofs

### A01 · Proposition 2.1, Markov argument

The formalisation uses a whole-horizon likelihood and the exact Doob path
identity to obtain the Markov kernel, together with a measurable Gram section
and fibre invariance. This replaces the normalized-intertwining argument in
the paper's proof and preserves the actual Gram process, weight and conclusion.
The single-unitary integral is evaluated explicitly.
[Gram Markov proof](MatrixBMDrift/DriftGramMarkov.lean) ·
[Main theorem](MatrixBMDrift/MatrixHaarTheorems.lean)

### A02 · Lemma 3.3 and Proposition 3.5

Strict determinant positivity is derived from scalar compact-tube support and
linear independence. This avoids imposing pointwise positivity on an arbitrary
representative of a killed density. The conditioned-law proof uses an exact
path-restart identity in place of a separate conditional-limit display.
The survival probability, event positivity and transition formulas agree with
the stated §3 conclusions.
[Positivity](MatrixBMDrift/ConditionedPositivity.lean) ·
[Restart proof](MatrixBMDrift/ConditionedRestart.lean)

### A03 · Final BESQ Yamada–Watanabe calculation in §4.3

The implementation proves a log-slope derivative bound directly from the
Bessel series and its differential identity, obtaining Lipschitz constant
`2λ` on `[0,∞)`. This supplies the primal and dual Yamada–Watanabe conditions
without using the asymptotic estimates cited in the prose. The Bessel drift,
parameter range and Theorem 1.7 conclusion agree.
[Coefficient proof](MatrixBMDrift/WideBesselCoefficients.lean)

### A04 · §5.2, passage to entrance consistency

Once equality of limiting and original total masses is established, the density
limit gives total-variation convergence by Scheffé. Markov kernels contract
that distance, which passes the semigroup identity to the entrance law.
This avoids passing an unbounded weight through weak convergence. The BESQ
zero case proves the jet and unit-mass conditions explicitly, for real `δ≥2`.
[General density limit](MatrixBMDrift/Section5GeneralDiagonalDensity.lean) ·
[BESQ entrance](MatrixBMDrift/Section5BesqEntranceTheorem.lean)

## Restrictions of formalised scope

### S01 · §§3–4, scalar-law inputs

The generic statements take an admissible base and transformed scalar family.
The upper-hitting Laplace identity spells out the boundary-selected positive
increasing eigenfunction. A generic derivation of all those objects from the
coefficient and abbreviated boundary hypotheses alone is outside scope.
The BESQ specialization constructs the needed data. The principal BESQ
results retain their stated range, while the general declarations carry
these explicit scalar hypotheses.
[Scalar interface](MatrixBMDrift/Conditioned.lean) ·
[BESQ admissibility](MatrixBMDrift/BesqAdmissibility.lean)

### S02 · Proposition 4.17, global competitors

The construction produces a global strictly supported array and compares
global solutions on the same basis. A generic result beginning with an
arbitrary stopped competitor and proving its lifetime infinite is outside the
§4 interface. The degenerate §5 system has a separate stopped-competitor
comparison. This qualification limits the general uniqueness interface and
does not weaken the proved strong Gibbs construction or Theorem 1.7.
[General construction](MatrixBMDrift/Section4.lean) ·
[Degenerate stopped comparison](MatrixBMDrift/Section5DegenerateStoppedGlobal.lean)

### S03 · (E), (46), Proposition 5.7 and Remark 5.13

Weak limits of probabilities supported on an open chamber can charge its
boundary. The general entrance interface therefore requires strict positive-time
support and consistency. The Wronskian expression also needs endpoint jets,
a nonzero denominator and unit mass. Deriving these facts from the printed
(E) alone is outside scope. The BESQ zero specialization proves them and
constructs a weak continuous reflected law through zero. General coalesced
attachment, driver-only strong adaptation and unrestricted uniqueness at zero
are outside its conclusion.
[Entrance interface](MatrixBMDrift/Section5GeneralEntrance.lean) ·
[Wronskian route](MatrixBMDrift/Section5GeneralDiagonalDensity.lean) ·
[BESQ origin](MatrixBMDrift/Section5BesqArrayOriginJointSDER.lean)

### S04 · Proposition A.1, asymptotic ordering

The proved global singular SDE uses (AO) explicitly, together with the
admissible scalar data, endpoints and wide-rate Yamada–Watanabe. The proof
uses the eternal-survival probability both for the reciprocal-gauge bound and
for identification of the actual conditioned path law. A reading of A.1 with
only the §4 algebraic semigroup assumptions has wider scope than this theorem.
The formalisation also retains a deterministic strict positive start.
This restriction concerns Appendix A and leaves the principal matrix and
BESQ theorem statements as listed in the correspondence table.
[Global SDE](MatrixBMDrift/AppendixAGlobalNonexplosion.lean) ·
[Conditioned realization](MatrixBMDrift/AppendixAGlobalConditionedIdentification.lean)

### S05 · Appendix B, observation marks and reference measure

The temporal result uses a finite set of distinct positive physical times.
Separate labels for repeated observations create spatial coincidence mass
singular to product Lebesgue measure. Deterministic time-zero observations
also have atoms. The formal correlation statements use counting on physical
time marks times spatial Lebesgue measure, with the indicated initial laws.
Arbitrary initial mixtures and mixed-time correlations of the complete array
are outside scope. This qualification specifies the meaning of the proved
correlation densities and has no effect on the principal transition laws.
[Actual observed configurations](MatrixBMDrift/AppendixBMixedTimeConfiguration.lean)

[Full correspondence and omissions](CORRESPONDENCE.md)
