module

public import MatrixBMDrift.MatrixPathInvariance
public import MatrixBMDrift.GramSemigroup
public import MatrixBMDrift.GramOrbitWeight
import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal Matrix NNReal

namespace MatrixBMDrift
noncomputable section

/-- An invariant transformation can be applied inside a density whenever the
observable is fixed by that transformation. -/
theorem map_withDensity_eq_of_invariant {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α)
    (A : α → α) (G : α → β) (w : α → ℝ≥0∞)
    (hA : Measurable A) (hG : Measurable G) (hw : Measurable w)
    (hμ : μ.map A = μ) (hGA : ∀ x, G (A x) = G x) :
    (μ.withDensity (fun x => w (A x))).map G = (μ.withDensity w).map G := by
  calc
    _ = ((μ.withDensity (fun x => w (A x))).map A).map G := by
      rw [Measure.map_map hG hA]
      congr 1
      funext x
      exact (hGA x).symm
    _ = ((μ.map A).withDensity w).map G := by rw [map_withDensity_comp μ A hA w hw]
    _ = _ := by rw [hμ]

/-- Nonnegative Tonelli averages a family of density representations of the
same measure. -/
theorem map_withDensity_average {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μ : Measure α) (σ : Measure γ) [SFinite μ] [IsProbabilityMeasure σ]
    (G : α → β) (hG : Measurable G) (w : γ → α → ℝ≥0∞)
    (hw : Measurable (Function.uncurry w)) (ν : Measure β)
    (hν : ∀ u, (μ.withDensity (w u)).map G = ν) :
    (μ.withDensity (fun x => ∫⁻ u, w u x ∂σ)).map G = ν := by
  apply Measure.ext_of_lintegral
  intro f hf
  have hwm (u : γ) : Measurable (w u) := hw.comp measurable_prodMk_left
  have hJ : Measurable (fun p : α × γ => w p.2 p.1 * f (G p.1)) :=
    (hw.comp measurable_swap).mul ((hf.comp hG).comp measurable_fst)
  have havgm : Measurable (fun x => ∫⁻ u, w u x ∂σ) := hw.lintegral_prod_left
  rw [lintegral_map hf hG]
  calc
    _ = ∫⁻ x, (∫⁻ u, w u x ∂σ) * f (G x) ∂μ :=
      lintegral_withDensity_eq_lintegral_mul μ havgm (hf.comp hG)
    _ = ∫⁻ x, ∫⁻ u, w u x * f (G x) ∂σ ∂μ := by
      apply lintegral_congr
      intro x
      exact (lintegral_mul_const'' (f (G x)) (hw.comp measurable_prodMk_right).aemeasurable).symm
    _ = ∫⁻ u, ∫⁻ x, w u x * f (G x) ∂μ ∂σ :=
      lintegral_lintegral_swap hJ.aemeasurable
    _ = ∫⁻ u, ∫⁻ y, f y ∂ν ∂σ := by
      apply lintegral_congr
      intro u
      rw [← hν u, lintegral_map hf hG]
      exact (lintegral_withDensity_eq_lintegral_mul μ (hwm u) (hf.comp hG)).symm
    _ = _ := by simp

/-- Taking the Gram matrix at every time is measurable on the full product path space. -/
theorem measurable_gramPath {k n : ℕ} (T : Time) :
    Measurable (fun w : Set.Iic T → CMatrix k n => fun s => gram (w s)) :=
  Measurable.of_eval fun s => measurable_gram.comp (measurable_pi_apply s)

/-- Averaging the matrix path likelihood over the actual left unitary Haar
measure produces a terminal Gram-matrix likelihood on the same horizon. -/
theorem IsComplexMatrixBrownian.map_gramPath_drift
    {Ω : Type*} [MeasurableSpace Ω] {k n : ℕ} {P : Measure Ω}
    {B : Time → Ω → CMatrix k n} (h : IsComplexMatrixBrownian P B)
    (hkn : n ≤ k) (M : CMatrix k n) (T : Time) :
    P.map (fun ω (s : Set.Iic T) => driftedGram B M s ω) =
      (P.map (fun ω (s : Set.Iic T) => gram (B s ω))).withDensity
        (fun w => ENNReal.ofReal (Real.exp (-driftEnergy M * (T : ℝ) / 2) *
          gramOrbitWeight hkn M (w ⟨T, le_rfl⟩))) := by
  let _ : IsProbabilityMeasure P := h.1
  let τ : Set.Iic T := ⟨T, le_rfl⟩
  let path : Ω → Set.Iic T → CMatrix k n := fun ω s => B s ω
  let μ : Measure (Set.Iic T → CMatrix k n) := P.map path
  let G : (Set.Iic T → CMatrix k n) → Set.Iic T → PSDMatrix n := fun w s => gram (w s)
  let A : Matrix.unitaryGroup (Fin k) ℂ → (Set.Iic T → CMatrix k n) →
      Set.Iic T → CMatrix k n := fun U w s => U.val * w s
  let L : (Set.Iic T → CMatrix k n) → ℝ≥0∞ := fun w => ENNReal.ofReal
    (Real.exp (((Mᴴ * w τ).trace).re - driftEnergy M * (T : ℝ) / 2))
  let K : (Set.Iic T → PSDMatrix n) → ℝ≥0∞ := fun w => ENNReal.ofReal
    (Real.exp (-driftEnergy M * (T : ℝ) / 2) * gramOrbitWeight hkn M (w τ))
  have hpath : Measurable path := Measurable.of_eval fun s => h.2.1 s
  have hG : Measurable G := measurable_gramPath T
  have hAm (U : Matrix.unitaryGroup (Fin k) ℂ) : Measurable (A U) :=
    Measurable.of_eval fun s =>
      ((continuous_const.matrix_mul continuous_id).measurable :
        Measurable (fun Z : CMatrix k n => U.val * Z)).comp (measurable_pi_apply s)
  have hm : Measurable (fun Z : CMatrix k n => ENNReal.ofReal
      (Real.exp (((Mᴴ * Z).trace).re - driftEnergy M * (T : ℝ) / 2))) := by
    have hmul : Continuous (fun Z : CMatrix k n => Mᴴ * Z) :=
      continuous_const.matrix_mul continuous_id
    have htrace : Continuous (fun Z : CMatrix k n => ((Mᴴ * Z).trace).re) :=
      Complex.continuous_re.comp hmul.matrix_trace
    exact (ENNReal.continuous_ofReal.comp
      (Real.continuous_exp.comp (htrace.sub continuous_const))).measurable
  have hLm : Measurable L := hm.comp (measurable_pi_apply τ)
  have hKm : Measurable K :=
    ((measurable_gramOrbitWeight hkn M).comp (measurable_pi_apply τ)).const_mul _ |>.ennreal_ofReal
  have hμ (U : Matrix.unitaryGroup (Fin k) ℂ) : μ.map (A U) = μ := by
    change (P.map path).map (A U) = P.map path
    rw [Measure.map_map (hAm U) hpath]
    simpa [A, path, Function.comp_def] using
      h.map_path_unitary T U (1 : Matrix.unitaryGroup (Fin n) ℂ)
  have hGA (U : Matrix.unitaryGroup (Fin k) ℂ) (w : Set.Iic T → CMatrix k n) :
      G (A U w) = G w := by
    funext s
    exact gram_mul_unitary U (w s)
  have hj : Measurable (Function.uncurry (fun U w => L (A U w))) := by
    have hrot : Measurable (fun p : Matrix.unitaryGroup (Fin k) ℂ × CMatrix k n =>
        p.1.val * p.2) := (continuous_fst.subtype_val.matrix_mul continuous_snd).measurable
    exact hm.comp (hrot.comp (measurable_fst.prodMk
      ((measurable_pi_apply τ).comp measurable_snd)))
  have havg : ∀ w : Set.Iic T → CMatrix k n,
      (∫⁻ U, L (A U w) ∂unitaryHaar k) = K (G w) := by
    intro w
    have he (U : Matrix.unitaryGroup (Fin k) ℂ) :
        L (A U w) = ENNReal.ofReal (Real.exp (-driftEnergy M * (T : ℝ) / 2)) *
          ENNReal.ofReal (unitaryOrbitExponential M (w τ) U) := by
      dsimp only [L, A, unitaryOrbitExponential]
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
      congr 2
      ring
    simp_rw [he]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← ofReal_unitaryOrbitWeight, ← gramOrbitWeight_gram hkn M (w τ),
      ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  have hfixed (U : Matrix.unitaryGroup (Fin k) ℂ) :
      (μ.withDensity (fun w => L (A U w))).map G = (μ.withDensity L).map G :=
    map_withDensity_eq_of_invariant μ (A U) G L (hAm U) hG hLm (hμ U) (hGA U)
  have haverage := map_withDensity_average μ (unitaryHaar k) G hG
    (fun U w => L (A U w)) hj ((μ.withDensity L).map G) hfixed
  simp_rw [havg] at haverage
  rw [map_withDensity_comp μ G hG K hKm] at haverage
  have hshift : Measurable (fun ω (s : Set.Iic T) => B s ω + (s.val : ℝ) • M) := by
    apply Measurable.of_eval
    intro s
    exact (h.2.1 s).add measurable_const
  have hd := congrArg (fun ν : Measure (Set.Iic T → CMatrix k n) => ν.map G)
    (h.map_path_drift M T)
  change ((P.withDensity (fun ω => L (path ω))).map path).map G =
    (P.map (fun ω (s : Set.Iic T) => B s ω + (s.val : ℝ) • M)).map G at hd
  rw [map_withDensity_comp P path hpath L hLm, Measure.map_map hG hshift] at hd
  change (μ.withDensity L).map G = P.map (fun ω (s : Set.Iic T) => driftedGram B M s ω) at hd
  dsimp only [μ] at haverage
  rw [Measure.map_map hG hpath] at haverage
  exact hd.symm.trans haverage.symm

end
end MatrixBMDrift
