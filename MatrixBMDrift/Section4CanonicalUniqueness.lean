module

public import MatrixBMDrift.Section4CanonicalCausalReadout
import MatrixBMDrift.UpstreamAdjacentLinks
public import InterlacingDiffusions.Stochastic.CanonicalSDERMixture
import Mathlib.Probability.Distributions.Bernoulli

/-! A single causal prefix factor for two supplied solutions. The
two-law mixture is used only to select a common factor for both actual
canonical records; the conclusion concerns the original supplied space. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw

namespace MatrixBMDrift

/-- All-time lower support and incidence expressed on the canonical record. -/
def Section4CanonicalAdmissibleWalls {m n : ℕ}
    (w : InterlacingWallIndices (Fin m) (Fin (n+1)))
    (f : Section4CanonicalRowPath m n) : Prop :=
  (∀ t, (f t).1.2 ∈ positiveChamber (n+1)) ∧
  ∀ t, (∀ i j, w.lower i = some j → (f t).1.2 j ≤ (f t).1.1 i) ∧
    (∀ i j, w.upper i = some j → (f t).1.1 i ≤ (f t).1.2 j)

/-- The conditions needed for the causal factor are Borel properties of
the full continuous record, so they can be checked on its original readout. -/
theorem measurableSet_section4CanonicalAdmissibleWalls {m n : ℕ}
    (w : InterlacingWallIndices (Fin m) (Fin (n+1))) :
    MeasurableSet {f | Section4CanonicalAdmissibleWalls w f} := by
  let V := ReflectedPathValues (Fin m) (Fin (n+1))
  let lower : Set V := {v | v.1.2 ∈ positiveChamber (n+1)}
  let incidence : Set V := {v |
    (∀ i j, w.lower i = some j → v.1.2 j ≤ v.1.1 i) ∧
    (∀ i j, w.upper i = some j → v.1.1 i ≤ v.1.2 j)}
  have hLower : IsOpen lower := by
    change IsOpen ((fun v : V => v.1.2) ⁻¹' positiveChamber (n+1))
    rw [positiveChamber_eq_interiorStrictChamber]
    exact (isOpen_interiorStrictChamber isOpen_Ioi _).preimage (continuous_snd.comp continuous_fst)
  have hInc : IsClosed incidence := by
    simp only [incidence, ofPred_and, ofPred_forall]
    apply IsClosed.inter
    · exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
        isClosed_le ((continuous_apply j).comp (continuous_snd.comp continuous_fst))
          ((continuous_apply i).comp (continuous_fst.comp continuous_fst))
    · exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
        isClosed_le ((continuous_apply i).comp (continuous_fst.comp continuous_fst))
          ((continuous_apply j).comp (continuous_snd.comp continuous_fst))
  exact (OneWallRegularTwoLevelStage.measurableSet_continuousPath_all_time_mem hLower.isLocallyClosed).inter
    (OneWallRegularTwoLevelStage.measurableSet_continuousPath_all_time_mem hInc.isLocallyClosed)

/-- Two supplied laws for the same reflected equation admit a common
causal Borel factor. Their own initial positions, driver prefixes and
lower prefixes are the only inputs to that factor. -/
theorem section4Canonical_common_prefixPositionFactor
    {m n : ℕ} {a b : ℝ → ℝ}
    (R : ScalarDiffusionRegularOn a b (Ioi 0))
    (L K : ℝ≥0) (hb : LipschitzOnWith L b (Ioi 0))
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
    (hNoise : ∀ z ∈ Ioi (0 : ℝ), ∀ z' ∈ Ioi (0 : ℝ), z ≠ z' →
      (Real.sqrt (2*a z)-Real.sqrt (2*a z'))^2 ≤ (K : ℝ) * ρ |z-z'|)
    (w : InterlacingWallIndices (Fin m) (Fin (n+1)))
    (μ₁ μ₂ : Measure (Section4CanonicalRowPath m n))
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hSDER₁ : HasCanonicalReflectedSDER μ₁ a b (Ioi 0) w)
    (hSDER₂ : HasCanonicalReflectedSDER μ₂ a b (Ioi 0) w)
    (hGeometry₁ : ∀ᵐ f ∂μ₁, Section4CanonicalAdmissibleWalls w f)
    (hGeometry₂ : ∀ᵐ f ∂μ₂, Section4CanonicalAdmissibleWalls w f)
    (T : Time) :
    ∃ F : ReflectedRowHistory (Row m) (Row m) (Row (n+1)) T → Iic T → Row m,
      Measurable F ∧
        (∀ᵐ f ∂μ₁, ∀ s : Iic T, (f s.val).1.1 = F (section4CanonicalRowHistory T f) s) ∧
        (∀ᵐ f ∂μ₂, ∀ s : Iic T, (f s.val).1.1 = F (section4CanonicalRowHistory T f) s) := by
  classical
  let half : unitInterval := ⟨1/2, by constructor <;> norm_num⟩
  let π : Measure Bool := bernoulliMeasure false true half
  let K₀ := Kernel.boolKernel μ₁ μ₂
  let μ := K₀ ∘ₘ π
  let : IsProbabilityMeasure π := inferInstanceAs
    (IsProbabilityMeasure (bernoulliMeasure false true half))
  let : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (K₀ ∘ₘ π))
  have hSDER : HasCanonicalReflectedSDER μ a b (Ioi 0) w :=
    hasCanonicalReflectedSDER_mixture R w π K₀ (fun i => by
      cases i
      · exact hSDER₁
      · exact hSDER₂)
  have hGeometry : ∀ᵐ f ∂μ, Section4CanonicalAdmissibleWalls w f := by
    change ∀ᵐ f ∂Kernel.boolKernel μ₁ μ₂ ∘ₘ π, _
    rw [boolKernel_comp_measure, ae_add_measure_iff]
    exact ⟨Measure.ae_smul_measure hGeometry₂ _, Measure.ae_smul_measure hGeometry₁ _⟩
  have hπ0 : π {false} ≠ 0 := by
    change bernoulliMeasure false true half {false} ≠ 0
    simp only [bernoulliMeasure_apply _ (measurableSet_singleton false), mem_singleton_iff,
      Bool.true_eq_false, ite_false, ite_true, ENNReal.coe_ne_zero]
    intro h
    have he := congrArg NNReal.toReal h
    change (1 : ℝ)/2 = 0 at he
    norm_num at he
  have hπ1 : π {true} ≠ 0 := by
    change bernoulliMeasure false true half {true} ≠ 0
    simp only [bernoulliMeasure_apply _ (measurableSet_singleton true), mem_singleton_iff,
      Bool.false_eq_true, ite_false, ite_true, ENNReal.coe_ne_zero]
    intro h
    have he := congrArg NNReal.toReal h
    change (unitInterval.symm half : ℝ) = 0 at he
    rw [unitInterval.coe_symm_eq] at he
    norm_num [half] at he
  obtain ⟨F, hF, hFactor⟩ := section4Canonical_prefixPositionFactor R L K hb hρ hNoise w μ hSDER
    (hGeometry.mono fun _ h t => ⟨(h.1 t).2, (h.1 t).1⟩) (hGeometry.mono fun _ h => h.2) T
  exact ⟨F, hF, hFactor.filter_mono
      (absolutelyContinuous_boolKernel_comp_left μ₁ μ₂ hπ0).ae_le,
    hFactor.filter_mono (absolutelyContinuous_boolKernel_comp_right μ₁ μ₂ hπ1).ae_le⟩

/-- The common factor identifies the actual upper histories of two
supplied canonical records on their original probability space. -/
theorem section4Canonical_path_agreement
    {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {a b : ℝ → ℝ} (R : ScalarDiffusionRegularOn a b (Ioi 0))
    (L K : ℝ≥0) (hb : LipschitzOnWith L b (Ioi 0))
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
    (hNoise : ∀ z ∈ Ioi (0 : ℝ), ∀ z' ∈ Ioi (0 : ℝ), z ≠ z' →
      (Real.sqrt (2*a z)-Real.sqrt (2*a z'))^2 ≤ (K : ℝ) * ρ |z-z'|)
    (w : InterlacingWallIndices (Fin m) (Fin (n+1)))
    (V V' : Ω → Section4CanonicalRowPath m n) (hV : Measurable V) (hV' : Measurable V')
    (hSDER : @HasCanonicalReflectedSDER (Fin m) (Fin (n+1)) _ _ _ (P.map V)
      ((Measure.isProbabilityMeasure_map_iff hV.aemeasurable).mpr inferInstance) a b (Ioi 0) w)
    (hSDER' : @HasCanonicalReflectedSDER (Fin m) (Fin (n+1)) _ _ _ (P.map V')
      ((Measure.isProbabilityMeasure_map_iff hV'.aemeasurable).mpr inferInstance) a b (Ioi 0) w)
    (hGeometry : ∀ᵐ ω ∂P, Section4CanonicalAdmissibleWalls w (V ω))
    (hGeometry' : ∀ᵐ ω ∂P, Section4CanonicalAdmissibleWalls w (V' ω))
    (hInputs : ∀ᵐ ω ∂P, (V ω 0).1.1 = (V' ω 0).1.1 ∧
      ∀ t, (V ω t).1.2 = (V' ω t).1.2 ∧ (V ω t).2.2.2 = (V' ω t).2.2.2) :
    ∀ᵐ ω ∂P, ∀ t, (V ω t).1.1 = (V' ω t).1.1 := by
  let : IsProbabilityMeasure (P.map V) :=
    (Measure.isProbabilityMeasure_map_iff hV.aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure (P.map V') :=
    (Measure.isProbabilityMeasure_map_iff hV'.aemeasurable).mpr inferInstance
  have hGeo : ∀ᵐ f ∂P.map V, Section4CanonicalAdmissibleWalls w f :=
    (ae_map_iff hV.aemeasurable (measurableSet_section4CanonicalAdmissibleWalls w)).mpr hGeometry
  have hGeo' : ∀ᵐ f ∂P.map V', Section4CanonicalAdmissibleWalls w f :=
    (ae_map_iff hV'.aemeasurable (measurableSet_section4CanonicalAdmissibleWalls w)).mpr hGeometry'
  have hPrefix (j : ℕ) : ∀ᵐ ω ∂P, ∀ t : Iic (j : Time),
      (V ω t.val).1.1 = (V' ω t.val).1.1 := by
    obtain ⟨F, _, h₁, h₂⟩ := section4Canonical_common_prefixPositionFactor
      R L K hb hρ hNoise w (P.map V) (P.map V') hSDER hSDER' hGeo hGeo' (j : Time)
    filter_upwards [ae_of_ae_map hV.aemeasurable h₁, ae_of_ae_map hV'.aemeasurable h₂, hInputs]
      with ω h₁ h₂ hEq t
    have hData : section4CanonicalRowHistory (j : Time) (V ω) =
        section4CanonicalRowHistory (j : Time) (V' ω) := by
      exact Prod.ext hEq.1 (Prod.ext (funext fun s => (hEq.2 s.val).2)
        (funext fun s => (hEq.2 s.val).1))
    rw [h₁ t, h₂ t, hData]
  filter_upwards [ae_all_iff.mpr hPrefix] with ω hω t
  exact hω ⌈t⌉₊ ⟨t, Nat.le_ceil t⟩

end MatrixBMDrift
