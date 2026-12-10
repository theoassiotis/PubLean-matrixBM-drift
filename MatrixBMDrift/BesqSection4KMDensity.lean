module

public import MatrixBMDrift.BesqKilledDualFamily
public import MatrixBMDrift.UpstreamAdjacentLinks
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualFellerKMKernel
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualFellerYDoob

/-! Exact canonical KM density and conversion from the ordered real
spectral integral to the nonnegative eigenintegral used upstream. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open Set Filter MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal Topology BigOperators
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw

attribute [local instance] constructedScalarMeasure_probability

namespace MatrixBMDrift

/-- The actual canonical KM transition, returned to ambient coordinates,
has exactly its determinant density on the strict positive chamber. -/
theorem actualFellerKMKernel_hasDensityOn {a b : ℝ → ℝ} {c k : ℝ} {n : ℕ}
    {E : ScalarInteriorExhaustion (Ioi 0) c}
    (F : ConstructedBesqLifetimeKernelFamily a b E)
    (R : ScalarDiffusionRegularOn a b (Ioi 0)) (hc : c ∈ Ioi (0 : ℝ)) (hk : 0 < k)
    {t : Time} (ht : 0 < t) (x : interiorStrictChamber (Ioi 0) n) :
    let p := actualLifetimeRegularDensity F R constructedScalarFiltration_null_initial hc hk
    HasDensityOn ((actualFellerKMKernel F R constructedScalarFiltration_null_initial hc hk t x).map
      (Subtype.val : interiorStrictChamber (Ioi 0) n → Row n)) volume (positiveChamber n)
      (fun y => (Matrix.of fun i j : Fin n => p t (x.val i) (y j)).det) := by
  let p := actualLifetimeRegularDensity F R constructedScalarFiltration_null_initial hc hk
  let d (q : Ioi (0 : ℝ) × ScalarPositiveTime) := p q.2.val q.1.val
  let detp := fun y : Row n => (Matrix.of fun i j : Fin n => p t (x.val i) (y j)).det
  have hd : Measurable (uncurry d) := actualLifetimeRegularDensity_measurable F R
    constructedScalarFiltration_null_initial hc hk
  have hP := actualLifetimeRegularDensity_properties F R constructedScalarFiltration_null_initial hc hk ht
  have hpMeas (i : Fin n) : Measurable (p t (x.val i)) := by
    exact hd.comp (measurable_const.prodMk measurable_id : Measurable
      (fun z : ℝ => ((⟨x.val i,x.property.2 i⟩,
        (⟨t,ht⟩ : ScalarPositiveTime)),z)))
  have hMeas : Measurable detp := by
    apply continuous_id.matrix_det.measurable.comp
    apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro j
    exact (hpMeas i).comp (measurable_pi_apply j)
  have hNN := (lifetimeKMPositiveKernel_properties_of_regular d F R hc
    (fun N _ hN => constructedScalarFiltration_null_initial N hN) hd
    (fun q z => (actualLifetimeRegularDensity_properties F R
      constructedScalarFiltration_null_initial hc hk q.2.property).2.1 q.1 z)
    (fun q => ((actualLifetimeRegularDensity_properties F R
      constructedScalarFiltration_null_initial hc hk q.2.property).1 q.1).2) (x,⟨t,ht⟩)).1
  have hx (i : Fin n) : x.val i ∈ Ioi (0 : ℝ) := x.property.2 i
  have heq : determinantKernel (realStartDensity d ⟨t,ht⟩) x.val = detp := by
    funext y
    apply congrArg Matrix.det
    ext i j
    exact realStartDensity_of_mem d ⟨t,ht⟩ ⟨x.val i,hx i⟩ (y j)
  change 0 ≤ᵐ[(Measure.pi (fun _ : Fin n => volume)).restrict (strictChamber n)]
    determinantKernel (realStartDensity d ⟨t,ht⟩) x.val at hNN
  rw [heq] at hNN
  have hNN' : 0 ≤ᵐ[(volume : Measure (Row n)).restrict (strictChamber n)] detp := by
    simpa only [← volume_pi] using hNN
  have hN : 0 ≤ᵐ[(volume : Measure (Row n)).restrict (positiveChamber n)] detp :=
    ae_restrict_of_ae_restrict_of_subset (fun _ hy => hy.2) hNN'
  refine ⟨hMeas.aemeasurable,hN,?_⟩
  rw [actualFellerKMKernel_map F R constructedScalarFiltration_null_initial hc hk ht x]
  let law := actualLifetimeRegularKMMeasure F R constructedScalarFiltration_null_initial hc hk t x.val
  have hSupp := (actualLifetimeRegularKMMeasure_properties F R constructedScalarFiltration_null_initial
    hc hk x.val hx x.property.1.monotone t ht).2
  have hRestr : law.restrict (scalarInteriorProduct (Ioi 0) n) = law :=
    Measure.restrict_eq_self_of_ae_mem hSupp
  change law = densityOn volume (positiveChamber n) detp
  rw [← hRestr]
  dsimp only [law,actualLifetimeRegularKMMeasure]
  rw [restrict_withDensity (measurableSet_scalarInteriorProduct measurableSet_Ioi n),
    Measure.restrict_restrict (measurableSet_scalarInteriorProduct measurableSet_Ioi n),← volume_pi]
  have hSets : scalarInteriorProduct (Ioi (0 : ℝ)) n ∩ strictChamber n = positiveChamber n := by
    ext y
    simp only [mem_inter_iff,strictChamber,scalarInteriorProduct,positiveChamber,orderedIn,mem_ofPred_eq,mem_Ioi]
  rw [hSets]
  rfl

/-- An integrable real ordered determinant eigenrelation gives exactly the
ENNReal KM eigenintegral needed by the pinned weighted Doob consumers. -/
theorem actualFellerKMKernel_lintegral_of_ordered_spectral
    {a b : ℝ → ℝ} {c k : ℝ} {n : ℕ}
    {E : ScalarInteriorExhaustion (Ioi 0) c}
    (F : ConstructedBesqLifetimeKernelFamily a b E)
    (R : ScalarDiffusionRegularOn a b (Ioi 0)) (hc : c ∈ Ioi (0 : ℝ)) (hk : 0 < k)
    {t : Time} (ht : 0 < t) (x : interiorStrictChamber (Ioi 0) n)
    (H : Row n → ℝ)
    (hH : Measurable (fun y : interiorStrictChamber (Ioi 0) n => ENNReal.ofReal (H y.val)))
    (hH0 : ∀ y ∈ positiveChamber n, 0 ≤ H y) (factor : ℝ) (hFactor : 0 ≤ factor)
    (hSpectral :
      let p := actualLifetimeRegularDensity F R constructedScalarFiltration_null_initial hc hk
      IntegrableOn (fun y => (Matrix.of fun i j : Fin n => p t (x.val i) (y j)).det * H y)
        (positiveChamber n) ∧
      (∫ y in positiveChamber n, (Matrix.of fun i j : Fin n => p t (x.val i) (y j)).det * H y) =
        factor * H x.val) :
    (∫⁻ y, ENNReal.ofReal (H y.val)
      ∂actualFellerKMKernel F R constructedScalarFiltration_null_initial hc hk t x) =
        ENNReal.ofReal factor * ENNReal.ofReal (H x.val) := by
  let p := actualLifetimeRegularDensity F R constructedScalarFiltration_null_initial hc hk
  let detp := fun y : Row n => (Matrix.of fun i j : Fin n => p t (x.val i) (y j)).det
  have hD := actualFellerKMKernel_hasDensityOn F R hc hk ht x
  have hCm : MeasurableSet (interiorStrictChamber (Ioi (0 : ℝ)) n) :=
    (isOpen_interiorStrictChamber isOpen_Ioi n).measurableSet
  have hHa : AEMeasurable (fun y => ENNReal.ofReal (H y))
      ((volume : Measure (Row n)).restrict (positiveChamber n)) := by
    rw [positiveChamber_eq_interiorStrictChamber]
    exact aemeasurable_restrict_of_measurable_subtype hCm hH
  change (∫⁻ y : interiorStrictChamber (Ioi 0) n,
    (fun z : Row n => ENNReal.ofReal (H z)) y.val ∂_) = _
  have hMap := (MeasurableEmbedding.subtype_coe hCm).lintegral_map
    (μ := actualFellerKMKernel F R constructedScalarFiltration_null_initial hc hk t x)
    (fun y : Row n => ENNReal.ofReal (H y))
  rw [← hMap,hD.2.2,densityOn,
    lintegral_withDensity_eq_lintegral_mul₀ hD.1.ennreal_ofReal hHa]
  have hNonneg : 0 ≤ᵐ[(volume : Measure (Row n)).restrict (positiveChamber n)]
      (fun y => detp y * H y) := by
    filter_upwards [hD.2.1,ae_restrict_mem (measurableSet_positiveChamber n)] with y hd hy
    exact mul_nonneg hd (hH0 y hy)
  calc
    _ = ∫⁻ y in positiveChamber n, ENNReal.ofReal (detp y * H y) := by
      apply lintegral_congr_ae
      filter_upwards [hD.2.1] with y hy
      exact (ENNReal.ofReal_mul hy).symm
    _ = ENNReal.ofReal (∫ y in positiveChamber n, detp y * H y) :=
      (ofReal_integral_eq_lintegral_ofReal hSpectral.1 hNonneg).symm
    _ = ENNReal.ofReal factor * ENNReal.ofReal (H x.val) := by
      rw [hSpectral.2,ENNReal.ofReal_mul hFactor]

/-- A real positive normalizer gives the exact real density of a canonical
actual KM Doob kernel after returning to ambient chamber coordinates. -/
theorem actualFellerKMDoobKernel_hasDensityOn {a b : ℝ → ℝ} {c k eigenRate : ℝ} {m : ℕ}
    {E : ScalarInteriorExhaustion (Ioi 0) c}
    (F : ConstructedBesqLifetimeKernelFamily a b E)
    (R : ScalarDiffusionRegularOn a b (Ioi 0)) (hc : c ∈ Ioi (0 : ℝ)) (hk : 0 < k)
    (H : Row m → ℝ) (hH : Measurable H) (hHpos : ∀ y ∈ positiveChamber m, 0 < H y)
    (h : interiorStrictChamber (Ioi 0) m → ℝ≥0∞)
    (hh : ∀ y, h y = ENNReal.ofReal (H y.val))
    {t : Time} (ht : 0 < t) (x : interiorStrictChamber (Ioi 0) m) :
    let p := actualLifetimeRegularDensity F R constructedScalarFiltration_null_initial hc hk
    HasDensityOn
      ((actualFellerKMDoobKernel F R constructedScalarFiltration_null_initial hc hk
        t (fellerDoobEigenvalue eigenRate t) h x).map
          (Subtype.val : interiorStrictChamber (Ioi 0) m → Row m)) volume (positiveChamber m)
      (fun y => (Matrix.of fun i j : Fin m => p t (x.val i) (y j)).det *
        (Real.exp (-eigenRate*(t : ℝ)) * (H y / H x.val))) := by
  have hC (y : interiorStrictChamber (Ioi 0) m) : y.val ∈ positiveChamber m := by
    rw [positiveChamber_eq_interiorStrictChamber]
    exact y.property
  have hHx := hHpos x.val (hC x)
  let g : Row m → ℝ := fun y => Real.exp (-eigenRate*(t : ℝ)) * (max 0 (H y) / H x.val)
  have hg : Measurable g := measurable_const.mul ((measurable_const.max hH).div_const _)
  have hg0 (y : Row m) : 0 ≤ g y :=
    mul_nonneg (Real.exp_pos _).le (div_nonneg (le_max_left _ _) hHx.le)
  have hhM : Measurable h := by
    have heq : h = fun y => ENNReal.ofReal (H y.val) := funext hh
    rw [heq]
    exact hH.ennreal_ofReal.comp measurable_subtype_coe
  have hW (y : interiorStrictChamber (Ioi 0) m) :
      ENNReal.ofReal (Real.exp (-eigenRate*(t : ℝ))) * h y / h x = ENNReal.ofReal (g y.val) := by
    rw [hh y,hh x]
    dsimp only [g]
    rw [max_eq_right (hHpos y.val (hC y)).le,ENNReal.ofReal_mul (Real.exp_pos _).le,
      ENNReal.ofReal_div_of_pos hHx]
    rw [mul_div_assoc]
  rw [actualFellerKMDoobKernel_apply F R constructedScalarFiltration_null_initial hc hk t eigenRate h hhM x]
  have hWeight : (fun y => ENNReal.ofReal (Real.exp (-eigenRate*(t : ℝ))) * h y / h x) =
      (fun z => ENNReal.ofReal (g z)) ∘ (Subtype.val : interiorStrictChamber (Ioi 0) m → Row m) :=
    funext hW
  rw [hWeight,map_withDensity_observable _ _ _ measurable_subtype_coe hg.ennreal_ofReal]
  have hD := (actualFellerKMKernel_hasDensityOn F R hc hk ht x).withDensity_mul hg hg0
  apply hD.congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_positiveChamber m)] with y hy
  dsimp only [g]
  rw [max_eq_right (hHpos y hy).le]


end MatrixBMDrift
