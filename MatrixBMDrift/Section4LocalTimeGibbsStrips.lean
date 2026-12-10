module

public import MatrixBMDrift.Section4LocalTimeGibbsCoordinates

/-! Actual two-coordinate curvature-strip estimate under the scalar Gibbs
reference. The remaining stochastic use requires a compact chart cutoff and
the receiving row-induction hypotheses, not a new density assumption. -/

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped ENNReal NNReal
open LaguerreGeneral.Internal InterlacingDiffusions

namespace MatrixBMDrift

/-- Curvature in the first gap, restricted to a strip of the neighboring
second gap and a bounded first scalar coordinate. -/
def neighborCurvatureTest {E : Type*} (R : Set E) (wall : E → ℝ)
    (a b ε δ : ℝ) (ρ : (ℝ × ℝ) × E → ℝ≥0∞) (p : (ℝ × ℝ) × E) : ℝ≥0∞ := by
  classical
  exact if p.2 ∈ R ∧ p.1.2 ∈ Icc (wall p.2-δ) (wall p.2+δ) ∧ p.1.1 ∈ Icc a b then
    ENNReal.ofReal (softAbsoluteCurvature ε (p.1.1-p.1.2))*ρ p else 0

theorem measurable_neighborCurvatureTest {E : Type*} [MeasurableSpace E]
    (R : Set E) (hR : MeasurableSet R) (wall : E → ℝ) (hw : Measurable wall)
    (a b ε δ : ℝ) (hε : 0 < ε) (ρ : (ℝ × ℝ) × E → ℝ≥0∞) (hρ : Measurable ρ) :
    Measurable (neighborCurvatureTest R wall a b ε δ ρ) := by
  have hS : MeasurableSet {p : (ℝ × ℝ) × E |
      p.2 ∈ R ∧ p.1.2 ∈ Icc (wall p.2-δ) (wall p.2+δ) ∧ p.1.1 ∈ Icc a b} := by
    exact (hR.preimage measurable_snd).inter
      (((measurableSet_le ((hw.comp measurable_snd).sub measurable_const) measurable_fst.snd).inter
        (measurableSet_le measurable_fst.snd ((hw.comp measurable_snd).add measurable_const))).inter
        (measurableSet_Icc.preimage measurable_fst.fst))
  have hfun : neighborCurvatureTest R wall a b ε δ ρ =
      {p : (ℝ × ℝ) × E | p.2 ∈ R ∧ p.1.2 ∈ Icc (wall p.2-δ) (wall p.2+δ) ∧ p.1.1 ∈ Icc a b}.indicator
        (fun p => ENNReal.ofReal (softAbsoluteCurvature ε (p.1.1-p.1.2))*ρ p) := by
    funext p
    rw [neighborCurvatureTest]
    split_ifs with h
    · have hh : p ∈ {q : (ℝ × ℝ) × E | q.2 ∈ R ∧ q.1.2 ∈ Icc (wall q.2-δ) (wall q.2+δ) ∧ q.1.1 ∈ Icc a b} := h
      rw [Set.indicator_of_mem hh]
    · have hh : p ∉ {q : (ℝ × ℝ) × E | q.2 ∈ R ∧ q.1.2 ∈ Icc (wall q.2-δ) (wall q.2+δ) ∧ q.1.1 ∈ Icc a b} := h
      rw [Set.indicator_of_notMem hh]
  rw [hfun]
  exact ((((continuous_softAbsoluteCurvature ε hε).measurable.comp
    (measurable_fst.fst.sub measurable_fst.snd)).ennreal_ofReal).mul hρ).indicator hS

/-- The exact product-coordinate estimate. The wall may depend on all the
remaining coordinates, including a fixed top label. -/
theorem lintegral_neighborCurvatureTest_le {E : Type*} [MeasurableSpace E]
    (μ : Measure E) [SigmaFinite μ] (R : Set E) (hR : MeasurableSet R)
    (wall : E → ℝ) (a b ε δ C : ℝ) (hab : a ≤ b) (hε : 0 < ε) (hδ : 0 ≤ δ) (hC : 0 ≤ C)
    (ρ : (ℝ × ℝ) × E → ℝ≥0∞)
    (hρ : ∀ r ∈ R, ∀ y ∈ Icc (wall r-δ) (wall r+δ), ∀ z ∈ Icc a b,
      ρ ((z,y),r) ≤ ENNReal.ofReal C)
    (hm : Measurable (neighborCurvatureTest R wall a b ε δ ρ)) :
    (∫⁻ p, neighborCurvatureTest R wall a b ε δ ρ p ∂((volume.prod volume).prod μ)) ≤
      ENNReal.ofReal (4*C*δ)*μ R := by
  rw [lintegral_prod _ hm.aemeasurable]
  rw [lintegral_lintegral_swap (f := fun p r => neighborCurvatureTest R wall a b ε δ ρ (p,r)) hm.aemeasurable]
  have he (r : E) :
      (∫⁻ p : ℝ × ℝ, neighborCurvatureTest R wall a b ε δ ρ (p,r) ∂volume.prod volume) =
      R.indicator (fun r => ∫⁻ y in Icc (wall r-δ) (wall r+δ), ∫⁻ z in Icc a b,
        ENNReal.ofReal (softAbsoluteCurvature ε (z-y))*ρ ((z,y),r)) r := by
    have hmr : Measurable (fun p : ℝ × ℝ => neighborCurvatureTest R wall a b ε δ ρ (p,r)) :=
      hm.comp (measurable_id.prodMk measurable_const)
    rw [lintegral_prod _ hmr.aemeasurable]
    rw [lintegral_lintegral_swap
      (f := fun z y => neighborCurvatureTest R wall a b ε δ ρ ((z,y),r)) hmr.aemeasurable]
    by_cases hr : r ∈ R
    · rw [indicator_of_mem hr,← lintegral_indicator measurableSet_Icc]
      apply lintegral_congr
      intro y
      by_cases hy : y ∈ Icc (wall r-δ) (wall r+δ)
      · rw [indicator_of_mem hy,← lintegral_indicator measurableSet_Icc]
        apply lintegral_congr
        intro z
        by_cases hz : z ∈ Icc a b <;> simp [neighborCurvatureTest,hr,hy,hz]
      · simp [neighborCurvatureTest,hr,hy]
    · simp [neighborCurvatureTest,hr]
  simp_rw [he]
  rw [lintegral_indicator hR]
  calc
    _ ≤ ∫⁻ _r in R, ENNReal.ofReal (4*C*δ) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := μ) hR] with r hr
      exact lintegral_neighbor_strip_curvature_le hab hε hδ hC
        (fun q => ρ ((q.1,q.2),r)) (hρ r hr)
    _ = _ := by rw [lintegral_const,Measure.restrict_apply_univ]

/-- The neighboring curvature strip bound on the exact original Gibbs
reference, after selecting two literal scalar particles below the top row. -/
theorem gibbsReference_neighborCurvatureTest_le {n : ℕ} (hn : 0 < n) (label : Row n)
    (i j : Particle n) (hij : i ≠ j)
    (hi : i.1.val < (topLevel hn).val) (hj : j.1.val < (topLevel hn).val)
    (R : Set ({k : Particle n // ¬(k=i ∨ k=j)} → ℝ)) (hR : MeasurableSet R)
    (wall : ({k : Particle n // ¬(k=i ∨ k=j)} → ℝ) → ℝ)
    (hw : Measurable wall) (a b ε δ C : ℝ)
    (hab : a ≤ b) (hε : 0 < ε) (hδ : 0 ≤ δ) (hC : 0 ≤ C)
    (ρ : ((ℝ × ℝ) × ({k : Particle n // ¬(k=i ∨ k=j)} → ℝ)) → ℝ≥0∞)
    (hρm : Measurable ρ)
    (hρ : ∀ r ∈ R, ∀ y ∈ Icc (wall r-δ) (wall r+δ), ∀ z ∈ Icc a b,
      ρ ((z,y),r) ≤ ENNReal.ofReal C) :
    (∫⁻ x, neighborCurvatureTest R wall a b ε δ ρ
      (twoCoordinateSplit i j hij
        ((MeasurableEquiv.piCurry (fun (k : Level n) (_ : Fin (rowWidth k)) => ℝ)).symm x))
      ∂gibbsReference hn label) ≤
      ENNReal.ofReal (4*C*δ) *
        (Measure.pi (fun k : {k : Particle n // ¬(k=i ∨ k=j)} => gibbsScalarReference hn label k.val)) R := by
  let flat := (MeasurableEquiv.piCurry (fun (k : Level n) (_ : Fin (rowWidth k)) => ℝ)).symm
  let e := twoCoordinateSplit i j hij
  let test := neighborCurvatureTest R wall a b ε δ ρ
  have hm : Measurable test := measurable_neighborCurvatureTest R hR wall hw a b ε δ hε ρ hρm
  have hflat := flat.measurableEmbedding.lintegral_map (μ := gibbsReference hn label)
    (f := fun x => test (e x))
  rw [gibbsReference_map_scalar_coordinates] at hflat
  have hp := measurePreserving_twoCoordinateSplit (gibbsScalarReference hn label) i j hij
  rw [gibbsScalarReference_lower hn label i hi,gibbsScalarReference_lower hn label j hj] at hp
  have hs := e.measurableEmbedding.lintegral_map (μ := Measure.pi (gibbsScalarReference hn label))
    (f := test)
  rw [hp.map_eq] at hs
  rw [← hflat,← hs]
  exact lintegral_neighborCurvatureTest_le _ R hR wall a b ε δ C hab hε hδ hC ρ hρ hm

end MatrixBMDrift
