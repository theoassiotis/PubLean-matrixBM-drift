module

public import MatrixBMDrift.WideBesqSemigroup
public import MatrixBMDrift.BesselBoundaries
public import MatrixBMDrift.FellerCompatibility
public import InterlacingDiffusions.Stochastic.ConstructedScalarDiffusion
public import InterlacingDiffusions.Stochastic.FellerNonarrival

/-! Constructive interior BESQ paths on the explicit Brownian basis.
The Feller tests prove infinite lifetime for strictly positive starts.
Backward Laplace tests identify these interior families with their transition laws.
The entrance at zero uses a separate construction. 





-/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology
open InterlacingDiffusions InterlacingDiffusions.Stochastic

attribute [local instance] constructedScalarMeasure_probability

namespace MatrixBMDrift

/-- The checked scalar construction uses noise `sqrt (2*a)`, hence the BESQ
coefficient `a(x)=2*x` gives noise `2*sqrt x` on the interior. -/
theorem besq_regularOn (ν : ℝ) :
    ScalarDiffusionRegularOn (fun x => 2 * x) (fun _ => 2 * (ν + 1)) (Ioi 0) where
  isOpen := isOpen_Ioi
  ordConnected := ordConnected_Ioi
  diffusion := (by fun_prop : ContDiff ℝ 1 (fun x : ℝ => 2 * x)).contDiffOn
  positive := fun x hx => mul_pos (by norm_num) hx
  drift := continuousOn_const

theorem wideBesq_regularOn {ν rate : ℝ} (hν : 0 ≤ ν) (hrate : 0 ≤ rate) :
    ScalarDiffusionRegularOn (fun x => 2 * x)
      (wideDrift (fun x => 2 * x) (fun _ => 2 * (ν + 1)) (besselPhi ν rate)) (Ioi 0) where
  isOpen := isOpen_Ioi
  ordConnected := ordConnected_Ioi
  diffusion := (by fun_prop : ContDiff ℝ 1 (fun x : ℝ => 2 * x)).contDiffOn
  positive := fun x hx => mul_pos (by norm_num) hx
  drift := by
    have hD := (contDiff_besselPhi hν rate).continuous_deriv (by simp)
    have ha : ContinuousOn (fun x : ℝ => 2 * (2 * x)) (Ioi 0) := by fun_prop
    unfold wideDrift
    exact continuousOn_const.add
      ((ha.mul hD.continuousOn).div (contDiff_besselPhi hν rate).continuous.continuousOn
        (fun x hx => (besselPhi_pos hν hrate hx.le).ne'))

/-- Source families on the explicit constructed Brownian probability basis. -/
abbrev ConstructedBesqInteriorFamily (a b : ℝ → ℝ) {x : ℝ}
    (E : ScalarInteriorExhaustion (Ioi 0) x) :=
  ScalarInteriorFamily constructedScalarMeasure constructedScalarBrownian
    constructedScalarBrownian_isBrownianReal constructedScalarFiltration
    constructedScalarBrownian_adapted constructedScalarBrownian_indep_past a b E

/-- Construct a source-coefficient family and remove its actual compact-exit
lifetime using the proved endpoint quadratures. No transition law is assumed. -/
theorem exists_constructed_conservative_interior_family {a b : ℝ → ℝ}
    (R : ScalarDiffusionRegularOn a b (Ioi 0)) (hE : EntranceZeroNaturalInfinity a b)
    {x : ℝ} (hx : 0 < x) :
    ∃ E : ScalarInteriorExhaustion (Ioi 0) x,
    ∃ F : ConstructedBesqInteriorFamily a b E,
      StronglyAdapted constructedScalarFiltration F.path ∧
      (∀ ω, F.path 0 ω = x) ∧
      (∀ᵐ ω ∂constructedScalarMeasure, F.lifetime ω = ⊤) ∧
      ∀ᵐ ω ∂constructedScalarMeasure,
        Continuous (fun t => F.path t ω) ∧ ∀ t, 0 < F.path t ω := by
  obtain ⟨E, ⟨F⟩⟩ := exists_constructed_scalar_interior_family_of_regular R hx
  obtain ⟨hL, hU, _, _⟩ := hE.interlacing_nonregular_bounds R
  have hLife := F.lifetime_eq_top_ae_of_both_fellerSigma_eq_top R
    (by norm_num : (1 : ℝ) ∈ Ioi 0) (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (1 : ℝ) ∈ Ioi 0) hL hU
  refine ⟨E, F, F.path_adapted, F.path_initial, hLife, ?_⟩
  filter_upwards [hLife, F.path_mem_before_lifetime, F.path_continuousAt_before_lifetime]
    with ω hω hmem hcont
  have ht (t : Time) : (t : WithTop ℝ≥0) < F.lifetime ω := by
    rw [hω]
    exact WithTop.coe_lt_top t
  exact ⟨continuous_iff_continuousAt.mpr (fun t => hcont t (ht t)), fun t => hmem t (ht t)⟩

/-- Actual conservative interior BESQ paths, with original source SDE prefixes
carried by `F`; the start is strictly positive. -/
theorem exists_besq_conservative_interior_family {ν x : ℝ} (hν : 0 ≤ ν) (hx : 0 < x) :
    ∃ E : ScalarInteriorExhaustion (Ioi 0) x,
    ∃ F : ConstructedBesqInteriorFamily (fun y => 2 * y) (fun _ => 2 * (ν + 1)) E,
      StronglyAdapted constructedScalarFiltration F.path ∧
      (∀ ω, F.path 0 ω = x) ∧
      (∀ᵐ ω ∂constructedScalarMeasure, F.lifetime ω = ⊤) ∧
      ∀ᵐ ω ∂constructedScalarMeasure,
        Continuous (fun t => F.path t ω) ∧ ∀ t, 0 < F.path t ω :=
  exists_constructed_conservative_interior_family (besq_regularOn ν)
    (entranceZeroNaturalInfinity_bessel hν) hx

/-- Actual conservative wide-sense BESQ interior paths for the literal drift
coefficient in Section 4, on the same explicit probability basis. -/
theorem exists_wideBesq_conservative_interior_family {ν rate x : ℝ}
    (hν : 0 ≤ ν) (hrate : 0 ≤ rate) (hx : 0 < x) :
    ∃ E : ScalarInteriorExhaustion (Ioi 0) x,
    ∃ F : ConstructedBesqInteriorFamily (fun y => 2 * y)
      (wideDrift (fun y => 2 * y) (fun _ => 2 * (ν + 1)) (besselPhi ν rate)) E,
      StronglyAdapted constructedScalarFiltration F.path ∧
      (∀ ω, F.path 0 ω = x) ∧
      (∀ᵐ ω ∂constructedScalarMeasure, F.lifetime ω = ⊤) ∧
      ∀ᵐ ω ∂constructedScalarMeasure,
        Continuous (fun t => F.path t ω) ∧ ∀ t, 0 < F.path t ω :=
  exists_constructed_conservative_interior_family (wideBesq_regularOn hν hrate)
    (entranceZeroNaturalInfinity_wideBessel hν hrate) hx

end MatrixBMDrift
