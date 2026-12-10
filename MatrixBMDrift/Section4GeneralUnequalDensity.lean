module
public import MatrixBMDrift.Section4GeneralUnequal
public import MatrixBMDrift.Section4InitialReadout
public import MatrixBMDrift.BesqSection4UnequalAutonomy

/-! Literal upper and lower densities of the actual general unequal kernels. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw ContinuousPathHorizon
attribute [local instance] constructedScalarMeasure_probability
namespace MatrixBMDrift
namespace commonTwoLevelAssumptions
variable {n : ℕ} {D : DiffusionFamily} {rate : Row n} {θ : ℝ}
  {dualP : Time → ℝ → ℝ → ℝ} (h : commonTwoLevelAssumptions D rate θ dualP)
include h

/-- The actual upper normalizer retains the literal appended determinant ratio. -/
theorem unequalUpperKernel_hasDensityOn {t : Time} (ht : 0 < t)
    (x : interiorStrictChamber (Ioi 0) (n+1)) :
    HasDensityOn ((h.unequalUpperKernel t x).map
      (Subtype.val : interiorStrictChamber (Ioi 0) (n+1) → Row (n+1)))
      volume (positiveChamber (n+1))
      (generalConditionedDensity D.eigenfunction D.p (appendParameter rate θ) t x.val) := by
  classical
  let S := interiorStrictChamber (Ioi (0 : ℝ)) (n+1)
  let N := generalUnequalNormalizer D rate θ
  let W := relativeDeterminantH D.eigenfunction (appendParameter rate θ) θ
  let H (y : Row (n+1)) := if hy : y ∈ S then (N ⟨y,hy⟩).toReal else 0
  obtain ⟨hWeight,_,hNorm⟩ := h.unequal_static_inputs
  have hNm : Measurable N := measurable_kernelNormalizer (generalUnequalPhysicalKernel D θ n)
    (hWeight.comp measurable_liveYProjection)
  have hH : Measurable H := hNm.ennreal_toReal.dite measurable_const
    (isOpen_interiorStrictChamber isOpen_Ioi (n+1)).measurableSet
  have hHval (y : S) : H y.val = (N y).toReal := dite_eq_left y.property
  have hs (y : Row (n+1)) (hy : y ∈ positiveChamber (n+1)) : y ∈ S := by
    change y ∈ interiorStrictChamber (Ioi 0) (n+1)
    exact positiveChamber_eq_interiorStrictChamber (n+1) ▸ hy
  have hHp (y : Row (n+1)) (hy : y ∈ positiveChamber (n+1)) : 0 < H y := by
    rw [show H y = (N ⟨y,hs y hy⟩).toReal from hHval ⟨y,hs y hy⟩]
    exact ENNReal.toReal_pos_iff.mpr (hNorm _)
  have hh (y : S) : N y = ENNReal.ofReal (H y.val) := by
    rw [hHval,ENNReal.ofReal_toReal (hNorm y).2.ne]
  have hHreal (y : S) : H y.val = W y.val := by
    have hn : N y = ENNReal.ofReal (W y.val) := h.unequalNormalizer_eq y
    rw [hHval,hn]
    exact ENNReal.toReal_ofReal (ENNReal.ofReal_pos.mp (hn ▸ (hNorm y).1)).le
  let p := actualLifetimeRegularDensity h.scalarPrimalFamily h.primal_regularOn
    constructedScalarFiltration_null_initial zero_lt_one (show (0 : ℝ) < 1 from zero_lt_one)
  have hp (i : Fin (n+1)) : p t (x.val i) =ᵐ[volume.restrict (Ioi 0)]
      tiltedScalarDensity D θ t (x.val i) :=
    (actualLifetimeRegularDensity_hasDensityOn h.scalarPrimalFamily h.primal_regularOn
      zero_lt_one (show (0 : ℝ) < 1 from zero_lt_one) ⟨x.val i,x.property.2 i⟩ ht).ae_eq
      (h.scalarPrimalFamily_hasDensity ⟨x.val i,x.property.2 i⟩ ht)
  have hd := determinant_ae_eq_of_scalar_ae hp
  change (fun y : Row (n+1) => (Matrix.of fun i j => p t (x.val i) (y j)).det)
    =ᵐ[volume.restrict (positiveChamber (n+1))]
      (fun y : Row (n+1) => (Matrix.of fun i j => tiltedScalarDensity D θ t (x.val i) (y j)).det) at hd
  have hD := actualFellerKMDoobKernel_hasDensityOn h.scalarPrimalFamily h.primal_regularOn
    zero_lt_one (show (0 : ℝ) < 1 from zero_lt_one) H hH hHp N hh ht x
    (eigenRate := ∑ i, (rate i-θ))
  have hsum : (∑ i, (appendParameter rate θ i-θ)) = ∑ i, (rate i-θ) := by
    rw [Fin.sum_univ_castSucc]
    simp [appendParameter]
  apply hD.congr_ae
  filter_upwards [hd,ae_restrict_mem (measurableSet_positiveChamber (n+1))] with y hy hyC
  change (Matrix.of fun i j => p t (x.val i) (y j)).det *
      (Real.exp (-(∑ i, (rate i-θ))*(t : ℝ))*(H y/H x.val)) = _
  rw [hy,hHreal x,show H y = W y from hHreal ⟨y,hs y hyC⟩,mul_comm]
  rw [← hsum]
  exact relative_doob_density_eq_generalConditionedDensity D (appendParameter rate θ) θ t x.val y
    (fun i => (h.2.2.2.2.2.2.1.2.2.1 _ (h.1.ge (x.property.2 i))).ne')
    (fun i => (h.2.2.2.2.2.2.1.2.2.1 _ (h.1.ge (hyC.1 i))).ne')

 
theorem unequalLowerKernel_hasDensityOn {t : Time} (ht : 0 < t)
    (x : interiorStrictChamber (Ioi 0) n) :
    HasDensityOn ((h.unequalLowerKernel t x).map
      (Subtype.val : interiorStrictChamber (Ioi 0) n → Row n)) volume (positiveChamber n)
      (dualConditionedDensity D dualP rate θ t x.val) := by
  obtain ⟨hh,hPos,_⟩ := h.unequal_static_inputs
  let H := dualWeight D.a D.b D.eigenfunction rate θ
  have hPosR (y : interiorStrictChamber (Ioi 0) n) : 0 < H y.val :=
    ENNReal.ofReal_pos.mp (hPos y).1
  have hReal : Measurable (fun y : interiorStrictChamber (Ioi 0) n => H y.val) := by
    convert hh.ennreal_toReal using 1
    funext y
    exact (ENNReal.toReal_ofReal (hPosR y).le).symm
  have hCm : MeasurableSet (interiorStrictChamber (Ioi (0 : ℝ)) n) :=
    (isOpen_interiorStrictChamber isOpen_Ioi n).measurableSet
  obtain ⟨G,hG,hEq⟩ := (MeasurableEmbedding.subtype_coe hCm).exists_measurable_extend hReal
    (fun _ => ⟨(0 : ℝ)⟩)
  have heq (y : interiorStrictChamber (Ioi 0) n) : G y.val = H y.val := congrFun hEq y
  have hGpos (y : Row n) (hy : y ∈ positiveChamber n) : 0 < G y := by
    let Y : interiorStrictChamber (Ioi 0) n := ⟨y,positiveChamber_eq_interiorStrictChamber n ▸ hy⟩
    rw [heq Y]
    exact hPosR Y
  let p := actualLifetimeRegularDensity h.scalarDualFamily h.primal_regularOn.dual
    constructedScalarFiltration_null_initial zero_lt_one h.dualScaleFactor_pos
  have hp (i : Fin n) : p t (x.val i) =ᵐ[volume.restrict (Ioi 0)] dualP t (x.val i) :=
    (actualLifetimeRegularDensity_hasDensityOn h.scalarDualFamily h.primal_regularOn.dual
      zero_lt_one h.dualScaleFactor_pos ⟨x.val i,x.property.2 i⟩ ht).ae_eq
      (h.scalarDualFamily_hasDensity ⟨x.val i,x.property.2 i⟩ ht)
  have hd := determinant_ae_eq_of_scalar_ae hp
  change (fun y : Row n => (Matrix.of fun i j => p t (x.val i) (y j)).det)
    =ᵐ[volume.restrict (positiveChamber n)]
      (fun y : Row n => (Matrix.of fun i j => dualP t (x.val i) (y j)).det) at hd
  have hD := actualFellerKMDoobKernel_hasDensityOn h.scalarDualFamily h.primal_regularOn.dual
    zero_lt_one h.dualScaleFactor_pos G hG hGpos
    (fun y => ENNReal.ofReal (H y.val)) (fun y => by rw [heq y]) ht x
    (eigenRate := ∑ i, (rate i-θ))
  apply hD.congr_ae
  filter_upwards [hd,ae_restrict_mem (measurableSet_positiveChamber n)] with y hy hyC
  let Y : interiorStrictChamber (Ioi 0) n := ⟨y,positiveChamber_eq_interiorStrictChamber n ▸ hyC⟩
  rw [heq x,heq Y,hy]
  exact mul_comm _ _

/-- The ambient lower transition is identified by its common density. -/
theorem unequal_lower_kernel_readout (Q : MarkovSemigroup (Row n))
    (hDensity : HasInteriorDensity Q (dualConditionedDensity D dualP rate θ))
    (y₀ : interiorStrictChamber (Ioi 0) n) (t : Time) (x : Row n) (hx : x ∈ positiveChamber n) :
    (Q.kernel t x).map (observationIn y₀ id) =
      h.unequalLowerSemigroup.kernel t (observationIn y₀ id x) :=
  chamberKernel_readout_of_common_density Q h.unequalLowerSemigroup _ hDensity
    (fun x _ ht => h.unequalLowerKernel_hasDensityOn ht x) y₀ t x hx

theorem unequal_autonomous_lower_readout
    {Ω B : Type*} [MeasurableSpace Ω] [MeasurableSpace B]
    {P : Measure Ω} (X : Time → Ω → Row n) (label : Ω → B) (Q : MarkovSemigroup (Row n))
    (hAut : HasMarkovLawIn P X Q (fun s => naturalPast X s ⊔ MeasurableSpace.comap label inferInstance))
    (hStay : ∀ t, ∀ᵐ ω ∂P, X t ω ∈ positiveChamber n)
    (hDensity : HasInteriorDensity Q (dualConditionedDensity D dualP rate θ))
    (y₀ : interiorStrictChamber (Ioi 0) n) :
    HasMarkovLawIn P (fun t ω => observationIn y₀ id (X t ω)) h.unequalLowerSemigroup
      (fun s => naturalPast (fun t ω => observationIn y₀ id (X t ω)) s ⊔
        MeasurableSpace.comap label inferInstance) :=
  HasMarkovLawIn.map_observation_retaining_label label hAut (observationIn y₀ id)
    (measurable_observationIn (isOpen_interiorStrictChamber isOpen_Ioi n).measurableSet y₀ measurable_id)
    h.unequalLowerSemigroup (fun x => x ∈ positiveChamber n) hStay
    (h.unequal_lower_kernel_readout Q hDensity y₀)

end commonTwoLevelAssumptions
end MatrixBMDrift
