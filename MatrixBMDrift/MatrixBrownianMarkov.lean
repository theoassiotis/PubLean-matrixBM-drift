module

public import MatrixBMDrift.GramSemigroup
public import MatrixBMDrift.MarkovHistory
import InterlacingDiffusions.Stochastic.RandomInitialDriverTiltBasis

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped Matrix NNReal ENNReal

namespace MatrixBMDrift

/-- A matrix increment has the centered matrix Gaussian law at its elapsed time. -/
theorem IsComplexMatrixBrownian.hasLaw_increment
    {Ω : Type*} [MeasurableSpace Ω] {k n : ℕ} {P : Measure Ω}
    {B : Time → Ω → CMatrix k n} (h : IsComplexMatrixBrownian P B) (s t : Time) :
    HasLaw (fun ω => B (s + t) ω - B s ω) (matrixGaussian k n t) P := by
  have hind := h.2.2.2.comp (fun _ (path : Time → ℝ) => path (s+t) - path s)
    (fun _ => (measurable_pi_apply (s+t)).sub (measurable_pi_apply s))
  have hlaw := hind.hasLaw_pi fun i => ((h.2.2.1 i).toIsPreBrownianReal.shift s).hasLaw_eval t
  have hc := (show HasLaw (@complexCoordinates k n) (matrixGaussian k n t)
      (Measure.pi (fun _ : (Fin k × Fin n) × Bool => gaussianReal 0 t)) from
    ⟨measurable_complexCoordinates.aemeasurable, rfl⟩).comp hlaw
  change HasLaw (fun ω => complexCoordinates (realCoordinate (B (s+t) ω) -
    realCoordinate (B s ω))) _ _ at hc
  simpa only [complexCoordinates_sub, complexCoordinates_realCoordinate] using hc

/-- The entire matrix increment is independent of the entire matrix past. -/
theorem IsComplexMatrixBrownian.increment_indep_past
    {Ω : Type*} [MeasurableSpace Ω] {k n : ℕ} {P : Measure Ω}
    {B : Time → Ω → CMatrix k n} (h : IsComplexMatrixBrownian P B) (s t : Time) :
    IndepFun (fun ω => B (s+t) ω - B s ω) (fun ω (u : Iic s) => B u ω) P := by
  let _ := h.1
  have hreal := InterlacingDiffusions.Stochastic.driverVector_increment_indep_past P
    (fun i t ω => realCoordinate (B t ω) i)
    h.2.2.1 (fun i t => (measurable_realCoordinate i).comp (h.2.1 t)) h.2.2.2
    s (s+t) (by exact le_self_add)
  let f : (Iic s → ((Fin k × Fin n) × Bool) → ℝ) → Iic s → CMatrix k n :=
    fun w u => complexCoordinates (w u)
  have hf : Measurable f := Measurable.of_eval fun u =>
    measurable_complexCoordinates.comp (measurable_pi_apply u)
  have hc := hreal.comp measurable_complexCoordinates hf
  convert hc using 1
  · funext ω
    change B (s+t) ω - B s ω = complexCoordinates
      (realCoordinate (B (s+t) ω) - realCoordinate (B s ω))
    simp only [complexCoordinates_sub, complexCoordinates_realCoordinate]
  · funext ω u
    exact (complexCoordinates_realCoordinate (B u ω)).symm

/-- The central Gram process is Markov even relative to the full history
of the underlying matrix Brownian motion. -/
theorem IsComplexMatrixBrownian.hasMarkovLawIn_gram
    {Ω : Type*} [MeasurableSpace Ω] {k n : ℕ} {P : Measure Ω}
    {B : Time → Ω → CMatrix k n} (h : IsComplexMatrixBrownian P B) (hkn : n ≤ k) :
    HasMarkovLawIn P (fun u ω => gram (B u ω)) (centralGramSemigroup hkn)
      (naturalPast B) := by
  let _ := h.1
  refine ⟨h.1, fun t => measurable_gram.comp (h.2.1 t), ?_⟩
  intro s t A S hA hS
  let history : Ω → Iic s → CMatrix k n := fun ω u => B u ω
  let increment : Ω → CMatrix k n := fun ω => B (s+t) ω - B s ω
  let last (w : Iic s → CMatrix k n) := w ⟨s, le_rfl⟩
  have hh : Measurable history := Measurable.of_eval fun u => h.2.1 u
  have hi : Measurable increment := (h.2.1 (s+t)).sub (h.2.1 s)
  have hlast : Measurable last := measurable_pi_apply _
  rw [naturalPast_eq_comap_restriction B s] at hA
  obtain ⟨U, hU, rfl⟩ := hA
  let F : (Iic s → CMatrix k n) × CMatrix k n → PSDMatrix n :=
    fun q => gram (last q.1 + q.2)
  have hF : Measurable F := measurable_gram.comp ((hlast.comp measurable_fst).add measurable_snd)
  let T := (Prod.fst ⁻¹' U) ∩ F ⁻¹' S
  have hT : MeasurableSet T := (measurable_fst hU).inter (hF hS)
  have hB : (fun ω => (history ω, increment ω)) ⁻¹' T =
      history ⁻¹' U ∩ (fun ω => gram (B (s+t) ω)) ⁻¹' S := by
    ext ω
    change (history ω ∈ U ∧ gram (B s ω + (B (s+t) ω - B s ω)) ∈ S) ↔ _
    have hsum : B s ω + (B (s+t) ω - B s ω) = B (s+t) ω := by abel
    rw [hsum]
    rfl
  have hlaw := (h.increment_indep_past s t).symm.map_prod_eq_prod_map_map
    hh.aemeasurable hi.aemeasurable
  rw [← hB, ← Measure.map_apply (hh.prodMk hi) hT, hlaw,
    (h.hasLaw_increment s t).map_eq, Measure.prod_apply hT]
  let g := fun w : Iic s → CMatrix k n => centralGramKernel hkn t (gram (last w)) S
  have hg : Measurable g := (Kernel.measurable_coe _ hS).comp (measurable_gram.comp hlast)
  have hslice (w : Iic s → CMatrix k n) :
      (matrixGaussian k n t) (Prod.mk w ⁻¹' T) = U.indicator g w := by
    classical
    by_cases hw : w ∈ U
    · rw [indicator_of_mem hw]
      change (matrixGaussian k n t) (Prod.mk w ⁻¹' T) =
        centralGramKernel hkn t (gram (last w)) S
      have hm : Measurable (fun Z => gram (last w + Z)) :=
        measurable_gram.comp (measurable_const.add measurable_id)
      rw [centralGramKernel_apply, Measure.map_apply hm hS]
      congr 1
      ext z
      exact ⟨fun hz => hz.2, fun hz => ⟨hw, hz⟩⟩
    · rw [indicator_of_notMem hw]
      have hempty : Prod.mk w ⁻¹' T = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro z hz
        exact hw hz.1
      rw [hempty, measure_empty]
  simp_rw [hslice]
  rw [lintegral_indicator hU, setLIntegral_map hU hg hh]
  rfl

theorem IsComplexMatrixBrownian.hasMarkovLaw_gram
    {Ω : Type*} [MeasurableSpace Ω] {k n : ℕ} {P : Measure Ω}
    {B : Time → Ω → CMatrix k n} (h : IsComplexMatrixBrownian P B) (hkn : n ≤ k) :
    HasMarkovLaw P (fun u ω => gram (B u ω)) (centralGramSemigroup hkn) := by
  apply (h.hasMarkovLawIn_gram hkn).mono
  intro s
  apply iSup_le
  intro u
  exact (MeasurableSpace.comap_le_comap_of_eq_comp gram measurable_gram rfl).trans <|
    le_iSup (fun v : Iic s => MeasurableSpace.comap (B v) inferInstance) u

end MatrixBMDrift
