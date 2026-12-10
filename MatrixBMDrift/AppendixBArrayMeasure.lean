module

public import MatrixBMDrift.AppendixBArrayFactorization
public import MatrixBMDrift.GibbsNormalization
public import Mathlib.MeasureTheory.Measure.Haar.Disintegration

/-! Ambient Lebesgue densities of Gibbs mixtures and removal of the finitely
many adjacent-coordinate ties. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators ENNReal

namespace MatrixBMDrift.AppendixB

private theorem measurable_fixedTop_density {n : ℕ} (hn : 0<n)
    (w : HalfArray n → ℝ)
    (hw : Measurable ({x | InHalfArray x}.indicator (fun x=>ENNReal.ofReal (w x)))) :
    Measurable (fun z : Row n => densityOn (gibbsReference hn z) {x | InHalfArray x} w) := by
  rw [Measure.measurable_measure]
  intro S hS
  have heq (z : Row n) : densityOn (gibbsReference hn z) {x | InHalfArray x} w S =
      ∫⁻ x, S.indicator ({x | InHalfArray x}.indicator (fun x=>ENNReal.ofReal (w x))) x
        ∂gibbsReference hn z := by
    rw [densityOn, ← withDensity_indicator (measurableSet_InHalfArray n),
      withDensity_apply _ hS, lintegral_indicator hS]
  simp_rw [heq]
  exact measurable_lintegral_gibbsReference hn _ (hw.indicator hS)

/-- Mixing the fixed-top reference measures against a Lebesgue density
gives an actual density on the full dependent array carrier. -/
theorem gibbsLaw_withDensity_eq {n : ℕ} (hn : 0<n)
    (a b : ℝ→ℝ) (ψ : ℝ→ℝ→ℝ) (rate : Row n) (F : Row n → ℝ≥0∞) (hF : Measurable F)
    (hw : Measurable ({x : HalfArray n | InHalfArray x}.indicator
      (fun x=>ENNReal.ofReal (gibbsDensity hn a b ψ rate x)))) :
    gibbsLaw hn a b ψ rate ((volume : Measure (Row n)).withDensity F) =
      (volume : Measure (HalfArray n)).withDensity
        (fun x => F (topRow hn x) * {x | InHalfArray x}.indicator
          (fun x=>ENNReal.ofReal (gibbsDensity hn a b ψ rate x)) x) := by
  let w := gibbsDensity hn a b ψ rate
  let W := {x : HalfArray n | InHalfArray x}.indicator (fun x=>ENNReal.ofReal (w x))
  have hW : Measurable W := hw
  ext S hS
  rw [gibbsLaw, Measure.bind_apply hS (measurable_fixedTop_density hn w hw).aemeasurable,
    withDensity_apply _ hS,
    lintegral_withDensity_eq_lintegral_mul _ hF]
  have hk (z : Row n) : densityOn (gibbsReference hn z) {x | InHalfArray x} w S =
      ∫⁻ x, S.indicator W x ∂gibbsReference hn z := by
    rw [densityOn, ← withDensity_indicator (measurableSet_InHalfArray n),
      withDensity_apply _ hS, lintegral_indicator hS]
  simp_rw [hk]
  have hind : S.indicator (fun x => F (topRow hn x) * W x) =
      fun x => F (topRow hn x) * S.indicator W x := by
    funext x
    by_cases hx : x∈S <;> simp [hx]
  rw [← lintegral_indicator hS, hind]
  have hd := lintegral_volume_gibbsReference_all hn
    (fun x=>F (topRow hn x) * S.indicator W x)
    ((hF.comp (measurable_topRow hn)).mul (hW.indicator hS))
  rw [hd]
  apply lintegral_congr
  intro z
  change F z * (∫⁻ x, S.indicator W x ∂gibbsReference hn z) = _
  rw [← lintegral_const_mul _ (hW.indicator hS)]
  apply lintegral_congr_ae
  filter_upwards [ae_topRow_gibbsReference hn z] with x hx
  rw [hx]
  exact (Measure.measurable_coe hS).comp (measurable_fixedTop_density hn w hw)

/-- Distinct row-coordinate linear functionals disagree almost everywhere
for actual full-array Lebesgue measure. -/
theorem ae_array_coordinate_ne {n : ℕ} (k l : Level n) (hkl : k≠l)
    (i : Fin (rowWidth k)) (j : Fin (rowWidth l)) :
    ∀ᵐ x : HalfArray n ∂volume, x k i ≠ x l j := by
  classical
  let L : HalfArray n →ₗ[ℝ] ℝ :=
    { toFun x := x k i - x l j
      map_add' x y := by simp only [Pi.add_apply]; ring
      map_smul' c x := by simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring }
  have hL : Function.Surjective L := by
    intro u
    refine ⟨Pi.single k (Pi.single i u), ?_⟩
    simp [L,hkl.symm]
  have h := (ae_comp_linearMap_mem_iff L (volume : Measure (HalfArray n))
    (volume : Measure ℝ) hL (measurableSet_singleton (0:ℝ)).compl).mpr
    (show ∀ᵐ u : ℝ ∂volume, u∈({0}:Set ℝ)ᶜ by simp [ae_iff])
  simpa only [L,LinearMap.coe_mk,AddHom.coe_mk,
    Set.mem_compl_iff,Set.mem_singleton_iff,sub_ne_zero] using h

/-- Natural-coordinate form of the same null hyperplane calculation. -/
theorem ae_arrayAt_ne {n k l i j : ℕ}
    (hk : k<2*n-1) (hl : l<2*n-1) (hkl : k≠l)
    (hi : i<rowWidth (⟨k,hk⟩ : Level n)) (hj : j<rowWidth (⟨l,hl⟩ : Level n)) :
    ∀ᵐ x : HalfArray n ∂volume, arrayAt x k i ≠ arrayAt x l j := by
  have h := ae_array_coordinate_ne (⟨k,hk⟩ : Level n) ⟨l,hl⟩
    (fun h=>hkl (congrArg Fin.val h)) ⟨i,hi⟩ ⟨j,hj⟩
  simpa only [arrayAt,dite_eq_left hk,dite_eq_left hl,dite_eq_left hi,dite_eq_left hj] using h

/-- All adjacent cross-coordinate ties can be discarded simultaneously
under full-array Lebesgue measure, in every finite width. -/
theorem ae_arrayAdjacentSeparated (n : ℕ) :
    ∀ᵐ x : HalfArray n ∂volume, ArrayAdjacentSeparated x := by
  apply ae_all_iff.mpr
  intro j
  apply ae_all_iff.mpr
  intro hj
  apply Filter.Eventually.and
  · apply ae_all_iff.mpr
    intro i
    apply ae_all_iff.mpr
    intro k
    exact ae_arrayAt_ne (by omega) (by omega) (by omega)
      (by change i.val<(2*j+2)/2; have := i.isLt; omega)
      (by change k.val<(2*j+1+2)/2; have := k.isLt; omega)
  · apply ae_all_iff.mpr
    intro i
    apply ae_all_iff.mpr
    intro k
    exact ae_arrayAt_ne (by omega) (by omega) (by omega)
      (by change i.val<(2*j+1+2)/2; have := i.isLt; omega)
      (by change k.val<(2*(j+1)+2)/2; have := k.isLt; omega)

end MatrixBMDrift.AppendixB
