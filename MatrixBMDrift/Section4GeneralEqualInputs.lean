module

public import MatrixBMDrift.Section4GeneralScalarIdentification
public import MatrixBMDrift.BesqSection4KMDensity
public import MatrixBMDrift.TwoLevelDensities

/-! Actual scalar inputs and the paper's static weights for the general
equal-width construction. Density versions are compared almost everywhere. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators Topology
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw

attribute [local instance] constructedScalarMeasure_probability

namespace MatrixBMDrift

theorem HasDensityOn.ae_eq {E : Type*} [MeasurableSpace E] {ν μ : Measure E}
    [SigmaFinite μ] {I : Set E} {p q : E → ℝ}
    (hp : HasDensityOn ν μ I p) (hq : HasDensityOn ν μ I q) : p =ᵐ[μ.restrict I] q := by
  have he := (withDensity_eq_iff_of_sigmaFinite hp.1.ennreal_ofReal hq.1.ennreal_ofReal).mp
    (hp.2.2.symm.trans hq.2.2)
  filter_upwards [he,hp.2.1,hq.2.1] with y hy hp hq
  exact (ENNReal.ofReal_eq_ofReal_iff hp hq).mp hy

/-- Scalar density equality lifts to determinant equality on the ordered product chamber. -/
theorem determinant_ae_eq_of_scalar_ae {n : ℕ} {I : Set ℝ} {p q : Fin n → ℝ → ℝ}
    (h : ∀ i, p i =ᵐ[volume.restrict I] q i) :
    (fun y : Row n => (Matrix.of fun i j => p i (y j)).det)
      =ᵐ[volume.restrict (orderedIn I n)]
        (fun y : Row n => (Matrix.of fun i j => q i (y j)).det) := by
  have he : ∀ᵐ y ∂Measure.pi (fun _ : Fin n => (volume : Measure ℝ).restrict I),
      ∀ i j, p i (y j) = q i (y j) :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin n => (volume : Measure ℝ).restrict I)
        (i := j)).eventually (h i)
  have hd := (ae_restrict_of_ae he (s := {y : Row n | StrictMono y})).mono fun y hy =>
    congrArg Matrix.det (Matrix.ext fun i j => hy i j)
  rwa [restrict_pi_orderedIn I n] at hd

/-- The actual canonical scalar density is a density relative to restricted interior volume. -/
theorem actualLifetimeRegularDensity_hasDensityOn {a b : ℝ → ℝ} {c k : ℝ}
    {E : ScalarInteriorExhaustion (Ioi 0) c}
    (F : ConstructedBesqLifetimeKernelFamily a b E)
    (R : ScalarDiffusionRegularOn a b (Ioi 0)) (hc : c ∈ Ioi (0 : ℝ)) (hk : 0 < k)
    (x : Ioi (0 : ℝ)) {t : Time} (ht : 0 < t) :
    HasDensityOn (F.kernel R (x,t)) volume (Ioi 0)
      (actualLifetimeRegularDensity F R constructedScalarFiltration_null_initial hc hk t x.val) := by
  let p := actualLifetimeRegularDensity F R constructedScalarFiltration_null_initial hc hk
  have hP := actualLifetimeRegularDensity_properties F R constructedScalarFiltration_null_initial hc hk ht
  have hm : Measurable (p t x.val) :=
    (actualLifetimeRegularDensity_measurable F R constructedScalarFiltration_null_initial hc hk).comp
      ((measurable_const (a := (x,(⟨t,ht⟩ : ScalarPositiveTime)))).prodMk measurable_id)
  have hr : (F.kernel R (x,t)).restrict (Ioi 0) = F.kernel R (x,t) := by
    apply Measure.restrict_eq_self_of_ae_mem
    rw [ae_iff]
    exact F.kernel_compl_eq_zero R x t
  refine ⟨hm.aemeasurable,ae_of_all _ (hP.2.1 x),?_⟩
  rw [← hr,(hP.1 x).2,restrict_withDensity measurableSet_Ioi]
  rfl

abbrev GeneralEqualLive (n : ℕ) := interlacingLiveSet
  {z : Row n × Row n | InterlacingDiffusions.equalInterlaces z.1 z.2} (Ioi 0) (Ioi 0)

def generalEqualPhysicalKernel (D : DiffusionFamily) (θ : ℝ) (n : ℕ) :
    Kernel (interiorStrictChamber (Ioi 0) n) (GeneralEqualLive n) :=
  physicalWeightedFibreKernel isOpen_Ioi (isClosed_equalInterlacing n)
    (actualPhysicalDualSpeed (Ioi 0) D.a
      (fun x => deriv D.a x-wideDrift D.a D.b (D.eigenfunction θ) x) 1 (1/(D.a 1*1)))

instance generalEqualPhysicalKernel_isSFinite (D : DiffusionFamily) (θ : ℝ) (n : ℕ) :
    IsSFiniteKernel (generalEqualPhysicalKernel D θ n) :=
  physicalWeightedFibreKernel_isSFinite isOpen_Ioi (isClosed_equalInterlacing n)
    actualPhysicalDualSpeed_ne_top

def generalEqualNormalizer {n : ℕ} (D : DiffusionFamily) (rate : Row n) (θ : ℝ) :=
  kernelNormalizer (generalEqualPhysicalKernel D θ n)
    ((fun x : interiorStrictChamber (Ioi 0) n =>
      ENNReal.ofReal (relativeDeterminantH D.eigenfunction rate θ x.val)) ∘ liveYProjection)

def generalEqualLink {n : ℕ} (D : DiffusionFamily) (rate : Row n) (θ : ℝ) :
    Kernel (interiorStrictChamber (Ioi 0) n) (GeneralEqualLive n) :=
  normalizedLink (generalEqualPhysicalKernel D θ n)
    ((fun x : interiorStrictChamber (Ioi 0) n =>
      ENNReal.ofReal (relativeDeterminantH D.eigenfunction rate θ x.val)) ∘ liveYProjection)

namespace commonTwoLevelAssumptions

variable {n : ℕ} {D : DiffusionFamily} {rate : Row n} {θ : ℝ}
  {dualP : Time → ℝ → ℝ → ℝ} (h : commonTwoLevelAssumptions D rate θ dualP)

include h

theorem equal_static_inputs :
    let H := fun x : interiorStrictChamber (Ioi 0) n =>
      ENNReal.ofReal (relativeDeterminantH D.eigenfunction rate θ x.val)
    Measurable H ∧ (∀ x, 0 < H x ∧ H x < ∞) ∧
      ∀ y, 0 < generalEqualNormalizer D rate θ y ∧ generalEqualNormalizer D rate θ y < ∞ :=
  upstreamEqual_static_inputs h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
    h.2.2.2.2.2.1 h.2.2.2.2.2.2.1

theorem equalNormalizer_eq (x : interiorStrictChamber (Ioi 0) n) :
    generalEqualNormalizer D rate θ x = ENNReal.ofReal (equalLinkNormalizer D rate θ x.val) :=
  upstreamEqual_kernelNormalizer h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
    h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 x

theorem equalLink_map_lower (x : interiorStrictChamber (Ioi 0) n) :
    (generalEqualLink D rate θ x).map (fun z : GeneralEqualLive n => z.val.2) =
      equalLevelLink D rate θ x.val :=
  upstreamEqual_normalizedLink_map_lower h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
    h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 x

theorem equalLink_map_pair (x : interiorStrictChamber (Ioi 0) n) :
    (generalEqualLink D rate θ x).map (fun z : GeneralEqualLive n => (z.val.2,z.val.1)) =
      (equalLevelLink D rate θ x.val).map (fun y => (y,x.val)) := by
  have he := upstreamEqual_normalizedLink_map_pair h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
    h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 x
  have hs := congrArg (fun μ : Measure (Row n × Row n) => μ.map Prod.swap) he
  rw [Measure.map_map measurable_swap measurable_subtype_coe,
    Measure.map_map measurable_swap (show Measurable (Prod.mk x.val) from measurable_const.prodMk measurable_id)] at hs
  exact hs

/-- Double Siegmund duality returns the literal primal drift. -/
theorem equal_doubleDual_drift : wideDrift D.a D.b (D.eigenfunction θ) =
    fun x => deriv D.a x-(deriv D.a x-wideDrift D.a D.b (D.eigenfunction θ) x) := by
  funext x
  ring

/-- The lower family in the equal-width orientation is the genuine primal family. -/
def equalPrimalAsDualFamily : ConstructedBesqLifetimeKernelFamily D.a
    (fun x => deriv D.a x-(deriv D.a x-wideDrift D.a D.b (D.eigenfunction θ) x))
    h.scalarExhaustion := h.equal_doubleDual_drift ▸ h.scalarPrimalFamily

omit h in
private theorem kernel_cast_drift {a b d : ℝ → ℝ} {c : ℝ}
    {E : ScalarInteriorExhaustion (Ioi 0) c} (he : b = d)
    (F : ConstructedBesqLifetimeKernelFamily a b E)
    (R : ScalarDiffusionRegularOn a b (Ioi 0)) (R' : ScalarDiffusionRegularOn a d (Ioi 0))
    (x : Ioi (0 : ℝ)) (t : Time) :
    (he ▸ F : ConstructedBesqLifetimeKernelFamily a d E).kernel R' (x,t) = F.kernel R (x,t) := by
  subst d
  rfl

theorem equalPrimalAsDualFamily_kernel (x : Ioi (0 : ℝ)) (t : Time) :
    h.equalPrimalAsDualFamily.kernel h.dual_regularOn.dual (x,t) = (D.transitions θ).kernel t x.val :=
  (kernel_cast_drift h.equal_doubleDual_drift h.scalarPrimalFamily h.primal_regularOn
    h.dual_regularOn.dual x t).trans (h.scalarPrimalFamily_kernel x t).symm

theorem equalPrimalAsDualFamily_hasDensity (x : Ioi (0 : ℝ)) {t : Time} (ht : 0 < t) :
    HasDensityOn (h.equalPrimalAsDualFamily.kernel h.dual_regularOn.dual (x,t)) volume (Ioi 0)
      (tiltedScalarDensity D θ t x.val) := by
  rw [h.equalPrimalAsDualFamily_kernel]
  have hd := (h.2.2.2.2.2.2.1.2.2.2 x.val (h.1.ge x.property)).2.2.2 t ht
  rwa [h.1] at hd

theorem equalPrimalAsDual_scale_pos : 0 < 1/(D.a 1*(1/(D.a 1*1))) :=
  one_div_pos.mpr (mul_pos (h.primal_regularOn.positive 1 zero_lt_one) h.dualScaleFactor_pos)

theorem equal_dual_lower_nonentrance :
    scalarFellerLowerN D.a
      (fun x => deriv D.a x-wideDrift D.a D.b (D.eigenfunction θ) x)
      (Ioi 0) 1 (1/(D.a 1*1)) 1 = ⊤ :=
  (h.primal_boundary.interlacing_nonregular_bounds h.primal_regularOn).2.2.1

end commonTwoLevelAssumptions
end MatrixBMDrift
