module

public import MatrixBMDrift.Section4GeneralEqual

/-! The general equal-width Doob kernels have the literal densities of
Lemma 4.11, for the supplied scalar density versions. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators Topology
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw

attribute [local instance] constructedScalarMeasure_probability

namespace MatrixBMDrift
namespace commonTwoLevelAssumptions

variable {m : ℕ} {D : DiffusionFamily} {rate : Row m} {θ : ℝ}
  {dualP : Time → ℝ → ℝ → ℝ} (h : commonTwoLevelAssumptions D rate θ dualP)

include h

theorem equalUpperKernel_hasDensityOn {t : Time} (ht : 0 < t)
    (x : interiorStrictChamber (Ioi 0) m) :
    HasDensityOn ((h.equalUpperKernel t x).map
      (Subtype.val : interiorStrictChamber (Ioi 0) m → Row m)) volume (positiveChamber m)
      (dualConditionedDensity D dualP rate θ t x.val) := by
  classical
  let S := interiorStrictChamber (Ioi (0 : ℝ)) m
  let N := generalEqualNormalizer D rate θ
  let W := dualWeight D.a D.b D.eigenfunction rate θ
  let H (y : Row m) := if hy : y ∈ S then (N ⟨y,hy⟩).toReal else 0
  obtain ⟨hWeight,_,hNorm⟩ := h.equal_static_inputs
  have hNm : Measurable N := measurable_kernelNormalizer (generalEqualPhysicalKernel D θ m)
    (hWeight.comp measurable_liveYProjection)
  have hH : Measurable H := hNm.ennreal_toReal.dite measurable_const
    (isOpen_interiorStrictChamber isOpen_Ioi m).measurableSet
  have hHval (y : S) : H y.val = (N y).toReal := dite_eq_left y.property
  have hs (y : Row m) (hy : y ∈ positiveChamber m) : y ∈ S := by
    change y ∈ interiorStrictChamber (Ioi 0) m
    exact positiveChamber_eq_interiorStrictChamber m ▸ hy
  have hHp (y : Row m) (hy : y ∈ positiveChamber m) : 0 < H y := by
    rw [show H y = (N ⟨y,hs y hy⟩).toReal from hHval ⟨y,hs y hy⟩]
    exact ENNReal.toReal_pos_iff.mpr (hNorm _)
  have hh (y : S) : N y = ENNReal.ofReal (H y.val) := by
    rw [hHval,ENNReal.ofReal_toReal (hNorm y).2.ne]
  let C : ℝ := ∏ i, (θ-rate i)
  have hC : C ≠ 0 := (Finset.prod_pos fun i _ => sub_pos.mpr (h.2.2.2.2.1.2.2 i).2).ne'
  have hHreal (y : S) : H y.val = W y.val/C := by
    have hn : N y = ENNReal.ofReal (W y.val/C) := h.equalNormalizer_eq y
    rw [hHval,hn]
    exact ENNReal.toReal_ofReal (ENNReal.ofReal_pos.mp (hn ▸ (hNorm y).1)).le
  let p := actualLifetimeRegularDensity h.scalarDualFamily h.dual_regularOn
    constructedScalarFiltration_null_initial zero_lt_one h.dualScaleFactor_pos
  have hp (i : Fin m) : p t (x.val i) =ᵐ[volume.restrict (Ioi 0)] dualP t (x.val i) :=
    (actualLifetimeRegularDensity_hasDensityOn h.scalarDualFamily h.dual_regularOn
      zero_lt_one h.dualScaleFactor_pos ⟨x.val i,x.property.2 i⟩ ht).ae_eq
      (h.scalarDualFamily_hasDensity ⟨x.val i,x.property.2 i⟩ ht)
  have hd := determinant_ae_eq_of_scalar_ae hp
  change (fun y : Row m => (Matrix.of fun i j => p t (x.val i) (y j)).det)
    =ᵐ[volume.restrict (positiveChamber m)]
      (fun y : Row m => (Matrix.of fun i j => dualP t (x.val i) (y j)).det) at hd
  have hD := actualFellerKMDoobKernel_hasDensityOn h.scalarDualFamily h.dual_regularOn
    zero_lt_one h.dualScaleFactor_pos H hH hHp N hh ht x (eigenRate := ∑ i, (rate i-θ))
  apply hD.congr_ae
  filter_upwards [hd,ae_restrict_mem (measurableSet_positiveChamber m)] with y hy hyC
  change (Matrix.of fun i j => p t (x.val i) (y j)).det *
      (Real.exp (-(∑ i, (rate i-θ))*(t : ℝ))*(H y/H x.val)) = _
  rw [hy,hHreal x,show H y = W y/C from hHreal ⟨y,hs y hyC⟩,
    div_div_div_cancel_right₀ hC]
  exact mul_comm _ _

theorem equalLowerKernel_hasWideDensityOn {t : Time} (ht : 0 < t)
    (x : interiorStrictChamber (Ioi 0) m) :
    HasDensityOn ((h.equalLowerKernel t x).map
      (Subtype.val : interiorStrictChamber (Ioi 0) m → Row m)) volume (positiveChamber m)
      (fun y => (Matrix.of fun i j => tiltedScalarDensity D θ t (x.val i) (y j)).det *
        (Real.exp (-(∑ i, (rate i-θ))*(t : ℝ)) *
          (relativeDeterminantH D.eigenfunction rate θ y /
            relativeDeterminantH D.eigenfunction rate θ x.val))) := by
  obtain ⟨hh,hPos,_⟩ := h.equal_static_inputs
  let H := relativeDeterminantH D.eigenfunction rate θ
  have hPosR (y : interiorStrictChamber (Ioi 0) m) : 0 < H y.val :=
    ENNReal.ofReal_pos.mp (hPos y).1
  have hReal : Measurable (fun y : interiorStrictChamber (Ioi 0) m => H y.val) := by
    convert hh.ennreal_toReal using 1
    funext y
    exact (ENNReal.toReal_ofReal (hPosR y).le).symm
  have hCm : MeasurableSet (interiorStrictChamber (Ioi (0 : ℝ)) m) :=
    (isOpen_interiorStrictChamber isOpen_Ioi m).measurableSet
  obtain ⟨G,hG,hEq⟩ := (MeasurableEmbedding.subtype_coe hCm).exists_measurable_extend hReal
    (fun _ => ⟨(0 : ℝ)⟩)
  have heq (y : interiorStrictChamber (Ioi 0) m) : G y.val = H y.val := congrFun hEq y
  have hGpos (y : Row m) (hy : y ∈ positiveChamber m) : 0 < G y := by
    let Y : interiorStrictChamber (Ioi 0) m := ⟨y,positiveChamber_eq_interiorStrictChamber m ▸ hy⟩
    rw [heq Y]
    exact hPosR Y
  let p := actualLifetimeRegularDensity h.equalPrimalAsDualFamily h.dual_regularOn.dual
    constructedScalarFiltration_null_initial zero_lt_one h.equalPrimalAsDual_scale_pos
  have hp (i : Fin m) : p t (x.val i) =ᵐ[volume.restrict (Ioi 0)]
      tiltedScalarDensity D θ t (x.val i) :=
    (actualLifetimeRegularDensity_hasDensityOn h.equalPrimalAsDualFamily h.dual_regularOn.dual
      zero_lt_one h.equalPrimalAsDual_scale_pos ⟨x.val i,x.property.2 i⟩ ht).ae_eq
      (h.equalPrimalAsDualFamily_hasDensity ⟨x.val i,x.property.2 i⟩ ht)
  have hd := determinant_ae_eq_of_scalar_ae hp
  change (fun y : Row m => (Matrix.of fun i j => p t (x.val i) (y j)).det)
    =ᵐ[volume.restrict (positiveChamber m)]
      (fun y : Row m => (Matrix.of fun i j => tiltedScalarDensity D θ t (x.val i) (y j)).det) at hd
  have hD := actualFellerKMDoobKernel_hasDensityOn h.equalPrimalAsDualFamily h.dual_regularOn.dual
    zero_lt_one h.equalPrimalAsDual_scale_pos G hG hGpos
    (fun y => ENNReal.ofReal (H y.val)) (fun y => by rw [heq y]) ht x
    (eigenRate := ∑ i, (rate i-θ))
  apply hD.congr_ae
  filter_upwards [hd,ae_restrict_mem (measurableSet_positiveChamber m)] with y hy hyC
  let Y : interiorStrictChamber (Ioi 0) m := ⟨y,positiveChamber_eq_interiorStrictChamber m ▸ hyC⟩
  rw [heq x,heq Y]
  exact congrArg (fun v => v * (Real.exp (-(∑ i, (rate i-θ))*(t : ℝ))*(H y/H x.val))) hy



theorem equalLowerKernel_hasDensityOn {t : Time} (ht : 0 < t)
    (x : interiorStrictChamber (Ioi 0) m) :
    HasDensityOn ((h.equalLowerKernel t x).map
      (Subtype.val : interiorStrictChamber (Ioi 0) m → Row m)) volume (positiveChamber m)
      (generalConditionedDensity D.eigenfunction D.p rate t x.val) := by
  apply (h.equalLowerKernel_hasWideDensityOn ht x).congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_positiveChamber m)] with y hy
  rw [mul_comm]
  exact relative_doob_density_eq_generalConditionedDensity D rate θ t x.val y
    (fun i => (h.2.2.2.2.2.2.1.2.2.1 _ (h.1.ge (x.property.2 i))).ne')
    (fun i => (h.2.2.2.2.2.2.1.2.2.1 _ (h.1.ge (hy.1 i))).ne')

end commonTwoLevelAssumptions
end MatrixBMDrift
