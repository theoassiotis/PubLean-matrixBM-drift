# Paper correspondence

The source is *On the singular values of complex matrix Brownian motion with a
matrix drift*, arXiv:2107.05028v2, revised 29 May 2022. Equation, theorem and
remark numbers below refer to that version. The root module is
[MatrixBMDrift.lean](MatrixBMDrift.lean). This document describes the actual
scope of the declarations, including explicit scalar-law hypotheses and
restrictions of the formalised results. [Paper](https://arxiv.org/abs/2107.05028v2)

## Objects and conventions

For a complex `k × n` Brownian matrix, `n ≤ k`, each real and imaginary
coordinate is an independent real Brownian motion with variance `t`.
The observed matrix is literally `(Bₜ+tM)ᴴ(Bₜ+tM)`, and the spectral process
lists its eigenvalues increasingly, with multiplicity. The matrix process
starts at zero. Kernels at positive elapsed time are defined on the closed
spectral chamber or the positive semidefinite cone. A time-zero kernel is
the identity kernel. The statements concerning positivity and absence of
collisions hold simultaneously at all positive times on one conull event.
[Matrix definitions](MatrixBMDrift/MatrixStatements.lean)

The BESQ coefficient convention is `a(x)=2x`, hence noise coefficient
`√(2a(x))=2√x`. The real dimension is `δ≥2`, the Bessel index is `ν=δ/2−1`
and the scalar eigenvalue rate corresponding to the paper's drift coordinate
`μᵢ` is `μᵢ/2`. Repeated matrix drift eigenvalues use confluent determinants
with divided derivatives. The conditioning theorems use distinct rates.
[Bessel definitions](MatrixBMDrift/Bessel.lean)

`HasMarkovLaw` includes probability and the Markov integration identity
against the entire natural past. `HasDensityOn` asserts equality of measures
with restricted Lebesgue measure weighted by an a.e. measurable,
a.e. nonnegative real function. Consequently a chamber density assertion
accounts for the whole law, including the absence of boundary mass.
[Law interfaces](MatrixBMDrift/KernelLaw.lean)

The generic `DiffusionFamily` specifies actual scalar path laws, transition
kernels and eigenfunctions. `IsAdmissible` requires the compact-test scalar
generator problem, starting values, nonarrival at both endpoints, the stated
Doob density and a positive-rate upper-hitting Laplace identity selecting
the increasing eigenfunction branch. `AsymptoticallyOrdered` is the ordering
probability limit for every pair of interior starts and strictly ordered
nonnegative rates. These are explicit mathematical inputs in the general
results. The BESQ instance constructs the required scalar objects.
[Scalar hypotheses](MatrixBMDrift/Conditioned.lean)

Zero-based array level `k` represents printed level `k+1` and has `(k+2)/2`
coordinates. Within each row the coordinates are strict and positive, while
interlacing between successive rows is weak. Reflected equations use separate
continuous increasing pushes, contact support and independent Brownian drivers
independent of the initial array. Stochastic integrals are represented by
left-endpoint sums converging in probability at each fixed time, with continuous
versions giving the specified all-time identities. For the strict-spectral
Gibbs arrays, the pushes are also identified with the correctly oriented
one-sided local times. [Array definitions](MatrixBMDrift/Interacting.lean)

## Principal results

Names below have prefix `MatrixBMDrift.` unless another namespace is displayed.
The exact public challenge signatures and matching solutions are under
[comparators/](comparators/).

| Paper location | Lean declarations and source | Actual scope |
| --- | --- | --- |
| Theorem 1.1, (3); Remark 1.2 | `theorem11` in [MatrixHaarTheorems.lean](MatrixBMDrift/MatrixHaarTheorems.lean), specification `theorem11Statement` | Literal zero-start matrix squared-singular-value process, arbitrary rectangular drift and natural widths `n≤k`. Full-history Markov law, simultaneous strict positive-time support and the exact confluent transition density on every closed initial spectrum. Includes repeated and zero drift eigenvalues. |
| Proposition 2.1, (6) | `proposition21` in [MatrixHaarTheorems.lean](MatrixBMDrift/MatrixHaarTheorems.lean), specification `proposition21Statement` | Literal zero-start Gram process, full-history Markov law and positive definiteness at every positive time. The semigroup on all PSD starts uses the Gaussian Gram pushforward central kernel and the normalized single-unitary Bessel weight. |
| Theorem 1.4 | `theorem14` in [BesqTheorem14.lean](MatrixBMDrift/BesqTheorem14.lean), specification `theorem14Statement` | Real `δ≥2`, strictly positive ordered start and strictly positive ordered drift spectrum. Existence of intrinsic scalar path laws, positive probability of eternal noncollision, and the actual conditioned product law with (3). Covers every supplied family satisfying the intrinsic BESQ specification. |
| Corollary 1.6 | `corollary16` in [BesqCorollary16.lean](MatrixBMDrift/BesqCorollary16.lean) | Equality of the two time-one measures after interchanging strict positive initial and drift rows. Each law is its own independent product conditioned on eternal noncollision. |
| Propositions 3.1 and 3.5; Lemma 3.3; Corollary 3.4 | `section3` in [Section3Theorem.lean](MatrixBMDrift/Section3Theorem.lean), specification `section3Statement` | Given the admissible scalar family, endpoint conditions, (AO) and distinct nonnegative rates, proves the exact survival probability, determinant positivity, positive conditioning mass and full-history conditioned Markov law with density (15). |
| Proposition 4.8, (25)–(30) | `proposition48` in [FibreNormalizers.lean](MatrixBMDrift/FibreNormalizers.lean) | Both exact weighted interlacing integrals, including weakly ordered positive upper rows. Uses the corrected barred weight and the stated speed normalization. |
| Propositions 4.12 and 4.13 | `proposition412_general` in [Section4GeneralUnequalZero.lean](MatrixBMDrift/Section4GeneralUnequalZero.lean), `proposition413` in [Section4GeneralEqualTheorem.lean](MatrixBMDrift/Section4GeneralEqualTheorem.lean) | Both causal two-level constructions: initial link mixtures, upper Markov laws, strictness, evolved pair laws and upper-history posteriors. Inputs include an actual killed-dual density, autonomous lower dynamics in the history enlarged by the initial upper row, and fresh independent upper Brownian drivers. |
| Proposition 4.17 | `section4` in [Section4Theorem.lean](MatrixBMDrift/Section4Theorem.lean), `section4_without_supplied_dual` in [Section4GeneralKilledDualTheorem.lean](MatrixBMDrift/Section4GeneralKilledDualTheorem.lean) | Global Gibbs construction on the supplied independent Brownian basis, all native row Markov laws and evolved Gibbs laws. Requires the admissible primal family, entrance zero, natural infinity and selected primal/dual Yamada–Watanabe premises. The second declaration constructs the killed-dual densities. Same-basis uniqueness compares global solutions. |
| Theorem 1.7, (4) | `theorem17` in [BesqTheorem17.lean](MatrixBMDrift/BesqTheorem17.lean), `besqStrongGibbsSolution` in [BesqStrongGibbsSolution.lean](MatrixBMDrift/BesqStrongGibbsSolution.lean) | Real `δ≥2`, distinct ordered nonnegative drift spectrum and any probability top law supported in the strict positive chamber. The first result identifies the top law of a supplied Gibbs-initialized array. The second constructs the reflected array on the original independent basis, with literal initial value, Gibbs normalization and position uniqueness. |

The generic scalar hypotheses do not assume multiparticle noncollision, array
Gibbs evolution or array uniqueness. A generic construction of all admissible
primal data from coefficients alone is outside these statements. In particular,
the explicit upper-hitting identity has a checked BESQ implementation; its
general derivation from an abbreviated boundary convention is outside scope.
The general Proposition 4.17 interface compares global reflected solutions;
a result for an arbitrary merely pre-exit competitor is a separate assertion.

## Supporting results in Sections 2–4

| Paper location | Lean declarations and source | Coverage and qualification |
| --- | --- | --- |
| §2, Gaussian likelihood and (5) | `IsComplexMatrixBrownian.map_path_drift`, `IsComplexMatrixBrownian.map_spectralPath_drift`, `doubleBessel_eq_normalized_spectralOrbitWeight` in [MatrixGaussian.lean](MatrixBMDrift/MatrixGaussian.lean), [SpectralPathTilt.lean](MatrixBMDrift/SpectralPathTilt.lean), [MatrixHaarTheorems.lean](MatrixBMDrift/MatrixHaarTheorems.lean) | Whole-horizon path likelihood and probability-Haar double integral, with the printed strict-spectrum value and confluent extension. |
| §2, central density preceding (6) | `matrixGaussian_hermitianGram_density` in [WishartMatrixDensity.lean](MatrixBMDrift/WishartMatrixDensity.lean) | Corrected zero-start density in independent Hermitian-entry coordinates. The separate printed arbitrary-start matrix `₀F₁` expression is outside the checked correspondence. |
| Remark 2.2 | `matrixBesselH_rectangular` in [RectangularBessel.lean](MatrixBMDrift/RectangularBessel.lean); `theorem11_one`, `proposition21_one` in [OneColumnTheorem.lean](MatrixBMDrift/OneColumnTheorem.lean), [OneColumnGramTheorem.lean](MatrixBMDrift/OneColumnGramTheorem.lean) | Smaller determinant formula when the smaller spectrum is positive, including repeated positive coordinates; general extra-zero reduction remains partial. The one-column comparison includes zero. |
| Remark 3.2 | `DiffusionFamily.IsAdmissible.appendixA_ratio_harmonic` in [AppendixAGeneratorWide.lean](MatrixBMDrift/AppendixAGeneratorWide.lean) | The literal ratio satisfies the wide-generator PDE on the open chamber and lies in `(0,1]` by its survival interpretation. General gap-at-infinity limits and PDE uniqueness are outside scope. |
| (16), proof of Theorem 1.4 | `IsWideBESQ.ae_tendsto_quadratic_speed_nonnegative` in [WideBesqAlmostSureSpeedZero.lean](MatrixBMDrift/WideBesqAlmostSureSpeedZero.lean) | Almost-sure continuous-time speed `Xₜ/t²→2λ`, all scalar starts `x≥0`, rates `λ≥0`, dimensions `δ≥2`. The cited historical range `0<δ<2` is outside scope. |
| Lemmas 4.2–4.6; Remark 4.5 | `unequal_fibre_normalizer`, `equal_fibre_normalizer_of_flux`, `entrance_eigenfunctionRatio_integral`, `tendsto_dualEigenfunction_zero`, `scaleDensity_wideDrift`, `speedDensity_wideDrift` in [FibreNormalizers.lean](MatrixBMDrift/FibreNormalizers.lean), [ScaleSpeedFlux.lean](MatrixBMDrift/ScaleSpeedFlux.lean), [DualEigenfunction.lean](MatrixBMDrift/DualEigenfunction.lean) | Exact fibre normalizers, entrance flux, integrability and tilt identities with anchor `1`. The endpoint derivative means the proved right-limit flux. |
| Lemma 4.7 | `entranceZeroNaturalInfinity_wideDrift` in [WideDiffusionBoundaries.lean](MatrixBMDrift/WideDiffusionBoundaries.lean) | Tilted entrance/natural tests from original tests and transformed Yamada–Watanabe, without (AO). |
| Definition 4.9; Lemma 4.11; Remark 4.10 | `equalLevelLink`, `unequalLevelLink`, `relative_doob_density_eq_generalConditionedDensity`, `equal_weightedDoob_intertwining`, `unequal_weightedDoob_intertwining` in [TwoLevel.lean](MatrixBMDrift/TwoLevel.lean), [TwoLevelDensities.lean](MatrixBMDrift/TwoLevelDensities.lean), [Section4GeneralEqual.lean](MatrixBMDrift/Section4GeneralEqual.lean), [Section4GeneralUnequal.lean](MatrixBMDrift/Section4GeneralUnequal.lean) | Normalized links, density cancellation and pair-kernel intertwining. Some printed projected row-to-row formulas are represented through these pair-kernel identities. |
| Definition 4.14; Remark 4.15; Proposition 4.16 | `finiteGibbsLink_isMarkovKernel`, `finiteGibbsArrayKernel_eq_deterministicGibbs`, `gibbsDensity_step_of_halfArray` in [HalfArrayGibbsIdentification.lean](MatrixBMDrift/HalfArrayGibbsIdentification.lean), [GibbsFactorization.lean](MatrixBMDrift/GibbsFactorization.lean) | Alternating finite products give the literal Gibbs density and marginal, with the corrected scale/speed factor. |
| (38)–(39) | `IsReflectedHalfArray.gibbs_lower_sourceGap_localTime`, `.gibbs_upper_sourceGap_localTime` in [Section4LocalTimeArrayTanakaProcess.lean](MatrixBMDrift/Section4LocalTimeArrayTanakaProcess.lean) | Strict-spectral Gibbs starts, genuine one-sided Tanaka identities, occupation approximation in probability at fixed times and indistinguishability of the continuous pushes. |

## Section 5 and origin laws

| Paper location | Lean declarations and source | Coverage and qualification |
| --- | --- | --- |
| Remark 1.9; §5.1, (42)–(45); Remark 5.1 | `degenerateWeights_harmonic`, `degenerateWeights_eq_determinants`, `degeneratePrimalSemigroup_hasDensityOn`, `degenerateDualSemigroup_hasDensityOn` in [Section5DegenerateSemigroups.lean](MatrixBMDrift/Section5DegenerateSemigroups.lean), [Section5DegenerateDeterminants.lean](MatrixBMDrift/Section5DegenerateDeterminants.lean), [Section5DegenerateDensities.lean](MatrixBMDrift/Section5DegenerateDensities.lean) | Unperturbed primal/dual determinant weights, conservative Doob semigroups and exact densities. |
| Remark 5.2 | `tendsto_besq_determinant_ratio_degeneratePrimalWeight`, `tendsto_driftSpectralDensity_zeroDrift` in [Section5DegenerateBesqWeights.lean](MatrixBMDrift/Section5DegenerateBesqWeights.lean), [Section5DegenerateBesq.lean](MatrixBMDrift/Section5DegenerateBesq.lean) | BESQ limit through strict nonnegative rates at fixed strict positive spatial rows. A general scalar-family limit is outside scope. |
| Propositions 5.4 and 5.5 | `proposition54_degenerate`, `proposition55_degenerate` in [Section5DegenerateProjectionsMain.lean](MatrixBMDrift/Section5DegenerateProjectionsMain.lean) | Both causal two-level laws, full-history upper Markov property, evolved links and posteriors. The enlarged lower-history autonomy and fresh-driver premises remain explicit. |
| Proposition 5.6 | `exists_degenerateStrong_original_array_with_gibbs_law`, `degenerateArray_physical_supplied_row_laws`, `degenerateArray_physical_supplied_gibbs_law`, `degenerateStrong_array_pathwise_unique_with_regulators` in [Section5DegenerateArrayStrongChainLaw.lean](MatrixBMDrift/Section5DegenerateArrayStrongChainLaw.lean), [Section5DegenerateArrayMain.lean](MatrixBMDrift/Section5DegenerateArrayMain.lean), [Section5DegenerateArrayStrongChainUniqueness.lean](MatrixBMDrift/Section5DegenerateArrayStrongChainUniqueness.lean) | Original-basis global Gibbs construction, all native row laws, whole-array Gibbs evolution and global same-basis uniqueness of positions and pushes. |
| Stopped uniqueness paragraph before Proposition 5.6 | `degenerateStrong_stopped_collision_competitor_global` in [Section5DegenerateStoppedGlobal.lean](MatrixBMDrift/Section5DegenerateStoppedGlobal.lean) | A genuine stopped-competitor comparison excludes finite collision for the stated adapted box-prefix SDER competitor. Arbitrary strict non-Gibbs stopped construction is outside scope. |
| (E), (46), Proposition 5.7 | `proposition57_general_of_diagonalEntrance_withoutSuppliedDual`, `tendsto_generalConditionedDensity_diagonal`, `diagonalChamberEntrance_of_generalDiagonalDensity` in [Section5GeneralWithoutSuppliedDual.lean](MatrixBMDrift/Section5GeneralWithoutSuppliedDual.lean), [Section5GeneralDiagonalDensity.lean](MatrixBMDrift/Section5GeneralDiagonalDensity.lean) | Gibbs evolution for an actual supplied array and a positive-time strictly supported consistent entrance. The Wronskian route requires suitable endpoint jets, nonzero denominator and unit mass. These requirements strengthen bare weak convergence in (E). |
| Remark 5.8 | `remark58_degenerate_of_diagonalEntrance`, `exists_degenerateGibbsEntrance_strong_array`, `degenerateGibbsEntranceLaw_evolution` in [Section5DegenerateEntrance.lean](MatrixBMDrift/Section5DegenerateEntrance.lean), [Section5DegenerateEntranceLaw.lean](MatrixBMDrift/Section5DegenerateEntranceLaw.lean) | Conditional on the supplied degenerate entrance family, with strong realization and exact evolution from every positive entrance time. |
| Lemma 5.9, (47) | `lemma59_besq_zero_entrance` in [Section5BesqEntranceTheorem.lean](MatrixBMDrift/Section5BesqEntranceTheorem.lean) | Real `δ≥2`, distinct nonnegative spectrum, including zero smallest rate. Exact normalized BESQ zero-entrance density, entrance consistency and setwise convergence at each positive time from all strict starts tending to zero. |
| Remark 1.10; §5.2 | `exists_besq_originalOriginPathLaw`, `exists_besq_array_origin_sder` in [Section5BesqDriftedExitOriginsLaw.lean](MatrixBMDrift/Section5BesqDriftedExitOriginsLaw.lean), [Section5BesqArrayOriginJointSDER.lean](MatrixBMDrift/Section5BesqArrayOriginJointSDER.lean) | Actual continuous conditioned top law and weak joint reflected law through zero, including both pushes and Brownian drivers in the full joint natural history. All positive-time shifted tails retain the original Gibbs-started laws. Driver-only strong adaptation and unrestricted uniqueness at zero are outside scope. |
| Remark 1.11; (48)–(49); Proposition 5.10; Remarks 5.11–5.12 | `section5RightEdge_equation48`, `section5RightEdge_general_conditioned_proposition510_withoutSuppliedDual`, `section5RightEdge_degenerate_whole_maximum_pathLaw` in [Section5RightEdge.lean](MatrixBMDrift/Section5RightEdge.lean), [Section5GeneralWithoutSuppliedDual.lean](MatrixBMDrift/Section5GeneralWithoutSuppliedDual.lean), [Section5RightEdgeDegenerate.lean](MatrixBMDrift/Section5RightEdgeDegenerate.lean) | The actual projected array edge has the displayed regulator dynamics and its terminal path agrees in law with the top maximum. Conditional comparison uses (AO); the density-only comparison has its own scope. Arbitrary standalone general-coefficient edge solutions under only the printed hypotheses are outside scope. |
| BESQ standalone edge comparison | `section5RightEdge_besq_supplied_vs_actualChain_eq_in_law` in [Section5RightEdgeArrayAdapterBesq.lean](MatrixBMDrift/Section5RightEdgeArrayAdapterBesq.lean) | Original standalone BESQ chain with the same edge initial law, with coefficient conditions discharged in this specialization. |
| Remark 5.13 | `exists_besq_origin_rightEdge_maximum_law`, `besq_origin_position_law_unique_of_actual_tails` in [Section5BesqArrayOriginRightEdge.lean](MatrixBMDrift/Section5BesqArrayOriginRightEdge.lean) | Entire Borel continuous-path equality for the constructed BESQ zero-origin edge and conditioned maximum. Position-law uniqueness is restricted to candidates with the prescribed actual positive-time tails. |

The general degenerate model has regulator-form reflected equations. The
strict-rate local-time theorem does not itself establish the literal
local-time readout for a repeated-zero schedule of width greater than one.

## Appendices

Appendix A names below have prefix `MatrixBMDrift.DiffusionFamily.IsAdmissible.`;
Appendix B names have prefix `MatrixBMDrift.AppendixB.`.

| Paper location | Lean declarations and source | Coverage and qualification |
| --- | --- | --- |
| Proposition A.1, (50), original basis | `exists_unique_appendix_globalSDE` in [AppendixAGlobalNonexplosion.lean](MatrixBMDrift/AppendixAGlobalNonexplosion.lean) | Positive width, deterministic strict positive start, distinct nonnegative rates, the supplied admissible scalar family, (AO), entrance zero, natural infinity and wide-rate Yamada–Watanabe. Constructs a global adapted continuous chamber solution on the supplied Brownian basis, with infinite lifetime and same-basis uniqueness. |
| Proposition A.1, conditioned realization | `appendixConditioned_probability` in [AppendixAGlobalConditionedBayesExit.lean](MatrixBMDrift/AppendixAGlobalConditionedBayesExit.lean); `appendixConditioned_recoveredBrownian`, `appendixConditioned_globalSDE` in [AppendixAGlobalConditionedIdentification.lean](MatrixBMDrift/AppendixAGlobalConditionedIdentification.lean) | The actual eternally conditioned product path is the global SDE solution. Its literal drift-corrected Lamperti driver is Brownian in the original observation filtration, with vector Gaussian increments independent of the full past. The same explicit (AO) and scalar assumptions remain. |
| Appendix A, coalesced starts | No corresponding Appendix A theorem | The global singular SDE statements require a strict start. The separate weak reflected BESQ origin construction has different scope. |
| Appendix B, conditioned row at one time | `expectedFactorialMeasure_conditionedSingleTime_of_admissible`, `expectedFactorialMeasure_conditionedTransition` in [AppendixBDeterminantalVersions.lean](MatrixBMDrift/AppendixBDeterminantalVersions.lean), [AppendixBDeterminantalConfiguration.lean](MatrixBMDrift/AppendixBDeterminantalConfiguration.lean) | Actual counting configuration, deterministic strict start, positive time, all factorial orders. |
| Appendix B, multiple times | `expectedFactorialMeasure_conditionedConfigurations` in [AppendixBMixedTimeConfiguration.lean](MatrixBMDrift/AppendixBMixedTimeConfiguration.lean) | Actual conditioned paths, deterministic strict interior start, every nonempty finite set of distinct positive physical times and all factorial orders. A common measurable density version yields the extended kernel against time-counting times spatial Lebesgue measure. |
| Appendix B, general fixed-time array | `GeneralSpatialDiffusionData.exists_expectedFactorialMeasure_strictStart_supplied` in [GeneralSpatialDensityVersion.lean](MatrixBMDrift/GeneralSpatialDensityVersion.lean) | Supplied actual §4 array, deterministic strict Gibbs top start, random Gibbs lower rows, regular scalar data, endpoints and primal/dual Yamada–Watanabe. All factorial orders at positive horizon and one measurable family of density sections. |
| Appendix B, strict BESQ array | `expectedFactorialMeasure_besqSpatialStrictStart`, `expectedFactorialMeasure_besqSpatialStrictStartSupplied` in [AppendixBBesqSpatialStrictStartDeterminantal.lean](MatrixBMDrift/AppendixBBesqSpatialStrictStartDeterminantal.lean) | Real `δ≥2`, positive width and distinct nonnegative spectrum, evolved deterministic strict Gibbs top start and its actual array realization. |
| Appendix B, BESQ zero entrance and evolution | `expectedFactorialMeasure_besqSpatialZeroEntrance`, `expectedFactorialMeasure_besqSpatialSupplied` in [AppendixBBesqSpatialDeterminantal.lean](MatrixBMDrift/AppendixBBesqSpatialDeterminantal.lean) | Complete spatial array at positive zero-entrance time, or a supplied reflected array at every later nonnegative elapsed time; all factorial orders. |

Appendix A's (AO) is a substantive restriction relative to a reading of A.1
using only §4 hypotheses. Appendix B uses each physical time once and requires
positive observation times. Separate labels for repeated times produce
coincidence mass singular to product Lebesgue measure, and deterministic
time-zero observations produce atoms. Arbitrary initial mixtures and
mixed-time correlations of the entire reflected array are outside the
listed determinantal results.

## Omissions and qualifications

The package includes substantial results from every section, with the scope
specified above. The following assertions are outside the formalised claims.

- The cited closed central matrix Itô SDE and the additive Hermitian model in
  Remark 2.3 have no separate corresponding theorem.
- The all-zero-rate long-survival conditioning limit in Remarks 1.5 and 5.3,
  the full historical `δ>0` range of (16), the general gap-at-infinity/PDE
  uniqueness assertions of Remark 3.2 and the CIR application of Remark 4.18
  are outside scope.
- No named theorem identifies the literal zero-start matrix process and the
  attached BESQ origin path law as the same whole-path law.
- General coalesced-origin attachment under (E) alone, unrestricted strong
  uniqueness at zero and arbitrary general-coefficient standalone edge laws
  under only the printed hypotheses remain outside scope.
- Comparator coverage comprises the 26 targets recorded in the comparator
  configurations. Supporting declarations listed here can be present in the
  library without having a separate comparator target.

[Mathematical differences and proof routes](CORRECTIONS.md) ·
[Verification scope](VERIFICATION.md)
