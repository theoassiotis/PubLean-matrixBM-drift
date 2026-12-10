module

public import MatrixBMDrift.BesqKilledDualPath

/-! A chosen actual scalar wide-BESQ dual family and its canonical killed
density. Every positive start uses the same constructed Brownian basis. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw

attribute [local instance] constructedScalarMeasure_probability

namespace MatrixBMDrift

abbrev ConstructedBesqLifetimeKernelFamily (a b : ℝ → ℝ) {c : ℝ}
    (E : ScalarInteriorExhaustion (Ioi 0) c) :=
  LifetimeScalarKernelFamily a b E constructedScalarBrownian_isBrownianReal
    constructedScalarFiltration constructedScalarBrownian_adapted constructedScalarBrownian_indep_past

/-- The literal dual drift of the wide-sense BESQ generator. -/
def wideBesqDualDrift (ν rate : ℝ) : ℝ → ℝ :=
  fun x => deriv (fun y : ℝ => 2*y) x -
    wideDrift (fun y => 2*y) (fun _ => 2*(ν+1)) (besselPhi ν rate) x

/-- The dual coefficients satisfy the pinned scalar producer's hypotheses. -/
theorem wideBesqDual_regularOn {ν rate : ℝ} (hν : 0 ≤ ν) (hrate : 0 ≤ rate) :
    ScalarDiffusionRegularOn (fun x => 2*x) (wideBesqDualDrift ν rate) (Ioi 0) :=
  (wideBesq_regularOn hν hrate).dual

/-- The chosen source spatial exhaustion is based at the unit point. -/
def wideBesqDualExhaustion {ν rate : ℝ} (hν : 0 ≤ ν) (hrate : 0 ≤ rate) :
    ScalarInteriorExhaustion (Ioi 0) (1 : ℝ) :=
  (exists_constructed_lifetimeScalarKernelFamily_of_regular
    (wideBesqDual_regularOn hν hrate) zero_lt_one).choose

/-- One actual lifetime family, jointly measurable in all positive starts. -/
def wideBesqDualFamily {ν rate : ℝ} (hν : 0 ≤ ν) (hrate : 0 ≤ rate) :
    ConstructedBesqLifetimeKernelFamily (fun x => 2*x) (wideBesqDualDrift ν rate)
      (wideBesqDualExhaustion hν hrate) :=
  (exists_constructed_lifetimeScalarKernelFamily_of_regular
    (wideBesqDual_regularOn hν hrate) zero_lt_one).choose_spec.some

/-- The actual lifetime-killed transition is zero for nonpositive starts. -/
def wideBesqKilledDualKernel {ν rate : ℝ} (hν : 0 ≤ ν) (hrate : 0 ≤ rate)
    (t : Time) : Kernel ℝ ℝ :=
  (wideBesqDualFamily hν hrate).realTimeKernel (wideBesqDual_regularOn hν hrate) t

/-- The canonical strictly positive, speed-symmetric source density. -/
def wideBesqKilledDualDensity {ν rate : ℝ} (hν : 0 ≤ ν) (hrate : 0 ≤ rate) :
    Time → ℝ → ℝ → ℝ :=
  actualLifetimeRegularDensity (wideBesqDualFamily hν hrate) (wideBesqDual_regularOn hν hrate)
    constructedScalarFiltration_null_initial zero_lt_one (by norm_num : (0 : ℝ) < 1/2)

/-- The exact normalized dual Feller upper test excludes explosion. -/
theorem wideBesqDual_upper_nonarrival {ν rate : ℝ} (hν : 0 ≤ ν) (hrate : 0 ≤ rate) :
    scalarFellerUpperSigma (fun x => 2*x) (wideBesqDualDrift ν rate) (Ioi 0) 1 (1/2) 1 = ⊤ := by
  have h := (entranceZeroNaturalInfinity_wideBessel hν hrate).interlacing_nonregular_bounds
    (wideBesq_regularOn hν hrate)
  change scalarFellerUpperSigma (fun x => 2*x)
    (fun x => deriv (fun y : ℝ => 2*y) x -
      wideDrift (fun y => 2*y) (fun _ => 2*(ν+1)) (besselPhi ν rate) x)
    (Ioi 0) 1 (1/2) 1 = ⊤
  simpa only [show (1 : ℝ) / ((2*1)*1) = 1/2 by norm_num] using h.2.2.2

/-- The chosen scalar dual genuinely reaches only zero at finite lifetime. -/
theorem wideBesqDual_finite_endpoint {ν rate : ℝ} (hν : 0 ≤ ν) (hrate : 0 ≤ rate)
    (x : Ioi (0 : ℝ)) :
    ∀ᵐ ω ∂constructedScalarMeasure, ∀ L : Time,
      ((wideBesqDualFamily hν hrate).interior x).lifetime ω = (L : WithTop Time) →
        ((wideBesqDualFamily hν hrate).interior x).endpoint ω = 0 :=
  finite_lifetime_endpoint_eq_zero_of_upper_nonarrival _ (wideBesqDual_regularOn hν hrate)
    zero_lt_one (by norm_num : (0 : ℝ) < 1/2) zero_lt_one
    (wideBesqDual_upper_nonarrival hν hrate)

/-- Exact interior density of the actual common-start dual kernel. -/
theorem wideBesqKilledDualKernel_density {ν rate : ℝ} (hν : 0 ≤ ν) (hrate : 0 ≤ rate)
    (x : Ioi (0 : ℝ)) {t : Time} (ht : 0 < t) :
    HasDensityOn (wideBesqKilledDualKernel hν hrate t x.val) volume (Ioi 0)
      (wideBesqKilledDualDensity hν hrate t x.val) := by
  let F := wideBesqDualFamily hν hrate
  let R := wideBesqDual_regularOn hν hrate
  have hP := actualLifetimeRegularDensity_properties F R
    constructedScalarFiltration_null_initial zero_lt_one (by norm_num : (0 : ℝ) < 1/2) ht
  have hm : Measurable (wideBesqKilledDualDensity hν hrate t x.val) := by
    exact (actualLifetimeRegularDensity_measurable F R
      constructedScalarFiltration_null_initial zero_lt_one (by norm_num : (0 : ℝ) < 1/2)).comp
      ((measurable_const (a := (x,(⟨t,ht⟩ : {t : Time // 0 < t})))).prodMk measurable_id)
  have hK : wideBesqKilledDualKernel hν hrate t x.val = F.kernel R (x,t) :=
    F.realStartKernel_apply_of_mem R (x.val,t) x.property
  have hRestr : (F.kernel R (x,t)).restrict (Ioi 0) = F.kernel R (x,t) := by
    apply Measure.restrict_eq_self_of_ae_mem
    rw [ae_iff]
    exact F.kernel_compl_eq_zero R x t
  refine ⟨hm.aemeasurable,ae_of_all _ (hP.2.1 x),?_⟩
  rw [hK,← hRestr,(hP.1 x).2,restrict_withDensity measurableSet_Ioi]
  rfl

/-- Each actual dual start has a canonical continuous probability law with
literal absorption and the exact common-family killed density. -/
theorem exists_wideBesqDual_canonical_law {ν rate : ℝ} (hν : 0 ≤ ν) (hrate : 0 ≤ rate)
    (x : Ioi (0 : ℝ)) :
    ∃ L : Measure RealPath, IsProbabilityMeasure L ∧
      (∀ᵐ w ∂L, w.val 0 = x.val ∧ (∀ t, 0 ≤ w.val t) ∧
        ∀ s t, s ≤ t → w.val s = 0 → w.val t = 0) ∧
      ∀ t : Time, 0 < t → HasDensityOn
        ((L.map (fun w : RealPath => w.val t)).restrict (Ioi 0)) volume (Ioi 0)
        (wideBesqKilledDualDensity hν hrate t x.val) := by
  let F := wideBesqDualFamily hν hrate
  let R := wideBesqDual_regularOn hν hrate
  obtain ⟨V,hm,he,hMarg⟩ := exists_zeroAbsorbed_canonicalPath (F.interior x) R
    (wideBesqDual_finite_endpoint hν hrate x)
  refine ⟨constructedScalarMeasure.map V,by infer_instance,
    zeroAbsorbed_canonical_support (F.interior x) V hm he,?_⟩
  intro t ht
  rw [hMarg t]
  change HasDensityOn (F.kernel R (x,t)) volume (Ioi 0) _
  have h := wideBesqKilledDualKernel_density hν hrate x ht
  have heq : wideBesqKilledDualKernel hν hrate t x.val = F.kernel R (x,t) :=
    F.realStartKernel_apply_of_mem R (x.val,t) x.property
  rw [← heq]
  exact h

end MatrixBMDrift
