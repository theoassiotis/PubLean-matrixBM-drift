module

public import MatrixBMDrift.AppendixBBesqSpatialChapman
public import MatrixBMDrift.AppendixBBesqSpatialPropagationChain

/-! The actual cumulative Volterra kernel advances the checked positive
forward sources. A source also dominates every positive-start section,
which controls the absolute terminal pairing. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal

namespace MatrixBMDrift.AppendixB

private theorem ae_besqSpatialVolume_pos : ∀ᵐ z ∂besqSpatialVolume, 0 < z :=
  ae_restrict_mem measurableSet_Ioi

theorem PositiveThresholdForwardData.lintegral_spatialThreshold {w F : ℕ → ℝ → ℝ} {N : ℕ}
    (H : PositiveThresholdForwardData w F N) {a : ℕ} (ha : a < N) {y : ℝ} (hy : 0 < y) :
    (∫⁻ z, ENNReal.ofReal (F a z) * spatialThresholdNN (w a) z y ∂besqSpatialVolume) =
      ENNReal.ofReal (F (a+1) y) := by
  have hI : Integrable (fun z => F a z * positiveThresholdTransfer (w a) z y) besqSpatialVolume :=
    positiveThresholdTransfer_forward_integrable (H.local_integrable a ha y hy)
  have hn : 0 ≤ᵐ[besqSpatialVolume] (fun z => F a z * positiveThresholdTransfer (w a) z y) := by
    filter_upwards [ae_besqSpatialVolume_pos] with z hz
    apply mul_nonneg (H.source_positive a ha.le z hz).le
    unfold positiveThresholdTransfer
    split_ifs
    · exact (H.weight_positive a ha z hz).le
    · exact le_rfl
  have hEq : (fun z => ENNReal.ofReal (F a z) * spatialThresholdNN (w a) z y)
      =ᵐ[besqSpatialVolume]
        (fun z => ENNReal.ofReal (F a z * positiveThresholdTransfer (w a) z y)) := by
    filter_upwards [ae_besqSpatialVolume_pos] with z hz
    by_cases hzy : z ≤ y
    · simp only [spatialThresholdNN, positiveThresholdTransfer, hzy, ite_true]
      exact (ENNReal.ofReal_mul (H.source_positive a ha.le z hz).le).symm
    · simp [spatialThresholdNN, positiveThresholdTransfer, hzy]
  rw [lintegral_congr_ae hEq, ← ofReal_integral_eq_lintegral_ofReal hI hn]
  rw [H.forward_eq a ha]
  exact congrArg ENNReal.ofReal (positiveThresholdTransfer_forward_eq _ _ _)

theorem PositiveThresholdForwardData.lintegral_spatialChain {w F : ℕ → ℝ → ℝ} {N : ℕ}
    (H : PositiveThresholdForwardData w F N) (hw : ∀ i, Measurable (w i))
    (s k : ℕ) (hsk : s+k+1 ≤ N) {y : ℝ} (hy : 0 < y) :
    (∫⁻ z, ENNReal.ofReal (F s z) * spatialChainNN w s k z y ∂besqSpatialVolume) =
      ENNReal.ofReal (F (s+k+1) y) := by
  induction k generalizing y with
  | zero =>
    simpa only [spatialChainNN, Nat.add_zero] using
      H.lintegral_spatialThreshold (a := s) (by omega) hy
  | succ k ih =>
    let A (u : ℝ) := ENNReal.ofReal (F s u)
    let B := spatialChainNN w s k
    let C (v : ℝ) := spatialThresholdNN (w (s+k+1)) v y
    have hAm : Measurable A := (H.source_measurable s (by omega)).ennreal_ofReal
    have hBm : Measurable (Function.uncurry B) := measurable_uncurry_spatialChainNN w hw s k
    have hCm : Measurable C :=
      (measurable_uncurry_spatialThresholdNN (hw _)).comp (measurable_id.prodMk measurable_const)
    have hAb (v : ℝ) : Measurable (fun u => A u * B u v) :=
      hAm.mul (hBm.comp (measurable_id.prodMk measurable_const))
    have hBc (u : ℝ) : Measurable (fun v => B u v * C v) :=
      (hBm.comp (measurable_const.prodMk measurable_id)).mul hCm
    have hABC : Measurable (fun p : ℝ × ℝ => A p.1 * (B p.1 p.2 * C p.2)) :=
      (hAm.comp measurable_fst).mul (hBm.mul (hCm.comp measurable_snd))
    change (∫⁻ u, A u * (∫⁻ v, B u v * C v ∂besqSpatialVolume) ∂besqSpatialVolume) = _
    simp_rw [← lintegral_const_mul _ (hBc _)]
    rw [lintegral_lintegral_swap hABC.aemeasurable]
    simp_rw [← mul_assoc, lintegral_mul_const _ (hAb _)]
    have he : (fun v => (∫⁻ u, A u * B u v ∂besqSpatialVolume) * C v)
        =ᵐ[besqSpatialVolume] fun v => ENNReal.ofReal (F (s+k+1) v) * C v := by
      filter_upwards [ae_besqSpatialVolume_pos] with v hv
      exact congrArg (fun p => p*C v) (ih (by omega) hv)
    rw [lintegral_congr_ae he]
    have hIndex : s+(k+1)+1 = (s+k+1)+1 := by omega
    simpa only [C, hIndex] using H.lintegral_spatialThreshold (a := s+k+1) (by omega) hy

/-- Actual scalar forward action of the cumulative real kernel, with
absolute integrability, at every positive terminal coordinate. -/
theorem PositiveThresholdForwardData.integral_spatialChain {w F : ℕ → ℝ → ℝ} {N : ℕ}
    (H : PositiveThresholdForwardData w F N) (hw : ∀ i, Measurable (w i))
    (hc : ∀ i, ContinuousOn (w i) (Ioi (0:ℝ)))
    (s k : ℕ) (hsk : s+k+1 ≤ N) {y : ℝ} (hy : 0 < y) :
    Integrable (fun z => F s z * spatialChain w s k z y) besqSpatialVolume ∧
    (∫ z, F s z * spatialChain w s k z y ∂besqSpatialVolume) = F (s+k+1) y := by
  let f (z : ℝ) := ENNReal.ofReal (F s z) * spatialChainNN w s k z y
  let g (z : ℝ) := F s z * spatialChain w s k z y
  have hfm : Measurable f := (H.source_measurable s (by omega)).ennreal_ofReal.mul
    ((measurable_uncurry_spatialChainNN w hw s k).comp (measurable_id.prodMk measurable_const))
  have hli : (∫⁻ z, f z ∂besqSpatialVolume) = ENNReal.ofReal (F (s+k+1) y) :=
    H.lintegral_spatialChain hw s k hsk hy
  have hfFin : ∀ᵐ z ∂besqSpatialVolume, f z ≠ ∞ := by
    filter_upwards [ae_besqSpatialVolume_pos] with z hz
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (spatialChainNN_ne_top w hc s k hz hy)
  have hEq : (fun z => (f z).toReal) =ᵐ[besqSpatialVolume] g := by
    filter_upwards [ae_besqSpatialVolume_pos] with z hz
    simp [f,g,spatialChain,hz,hy,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (H.source_positive s (by omega) z hz).le]
  have hi := integrable_toReal_of_lintegral_ne_top hfm.aemeasurable (hli ▸ ENNReal.ofReal_ne_top)
  refine ⟨hi.congr hEq, ?_⟩
  have hh : (fun z => ENNReal.ofReal ((f z).toReal)) =ᵐ[besqSpatialVolume] f :=
    hfFin.mono fun _ hz => ENNReal.ofReal_toReal hz
  change (∫ z, g z ∂besqSpatialVolume) = _
  rw [integral_congr_ae hEq.symm, integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) hi.aestronglyMeasurable,
    lintegral_congr_ae hh, hli, ENNReal.toReal_ofReal (H.source_positive _ hsk y hy).le]

/-- The positive source started one level earlier dominates the section of
every descendant cumulative kernel at a fixed positive spatial start. -/
theorem PositiveThresholdForwardData.spatialChainNN_le_mul {w F : ℕ → ℝ → ℝ} {N : ℕ}
    (H : PositiveThresholdForwardData w F N) {s : ℕ} {x : ℝ} (hx : 0 < x)
    (k : ℕ) (hsk : s+k+1 ≤ N) {y : ℝ} (hy : 0 < y) :
    spatialChainNN w s k x y ≤ ENNReal.ofReal (w s x / F (s+1) x) *
      ENNReal.ofReal (F (s+k+1) y) := by
  let C := ENNReal.ofReal (w s x / F (s+1) x)
  have hw0 : 0 ≤ w s x := (H.weight_positive s (by omega) x hx).le
  have hf := H.source_positive (s+1) (by omega) x hx
  induction k generalizing y with
  | zero =>
    have hn : 0 ≤ w s x / F (s+1) x := div_nonneg hw0 hf.le
    change spatialThresholdNN (w s) x y ≤ C * ENNReal.ofReal (F (s+1) y)
    by_cases hxy : x ≤ y
    · have hM : F (s+1) x ≤ F (s+1) y := by
        rw [H.forward_eq s (by omega)]
        exact positiveThresholdForward_mono (fun z hz => (H.source_positive s (by omega) z hz).le)
          (fun z hz => (H.weight_positive s (by omega) z hz).le) hxy
          (H.local_integrable s (by omega) y hy)
      rw [spatialThresholdNN, ite_eq_left hxy]
      dsimp only [C]
      rw [← ENNReal.ofReal_mul hn]
      apply ENNReal.ofReal_le_ofReal
      calc
        _ = (w s x / F (s+1) x) * F (s+1) x := (div_mul_cancel₀ _ hf.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hM hn
    · rw [spatialThresholdNN, ite_eq_right hxy]
      exact zero_le
  | succ k ih =>
    let a := s+k+1
    let g (z : ℝ) := ENNReal.ofReal (F a z) * spatialThresholdNN (w a) z y
    have hg : Measurable g := (H.source_measurable a (by dsimp [a]; omega)).ennreal_ofReal.mul
      ((measurable_uncurry_spatialThresholdNN (H.weight_measurable a (by dsimp [a]; omega))).comp
        (measurable_id.prodMk measurable_const))
    have hmono : (fun z => spatialChainNN w s k x z * spatialThresholdNN (w a) z y)
        ≤ᵐ[besqSpatialVolume] (fun z => C * g z) := by
      filter_upwards [ae_besqSpatialVolume_pos] with z hz
      simpa only [g, ← mul_assoc] using mul_le_mul_of_nonneg_right (ih (by omega) hz)
        (show 0 ≤ spatialThresholdNN (w a) z y from zero_le)
    change (∫⁻ z, spatialChainNN w s k x z * spatialThresholdNN (w a) z y
      ∂besqSpatialVolume) ≤ _
    apply (lintegral_mono_ae hmono).trans_eq
    rw [lintegral_const_mul C hg, H.lintegral_spatialThreshold (a := a) (by dsimp [a]; omega) hy]
    rfl

/-- Pointwise backward absolute integrability from any genuine positive
carry source and its absolute moment at the terminal level. -/
theorem PositiveThresholdForwardData.spatialChain_absolute_terminal {w F : ℕ → ℝ → ℝ} {N : ℕ}
    (H : PositiveThresholdForwardData w F N) (hw : ∀ i, Measurable (w i))
    (s k : ℕ) (hsk : s+k+1 ≤ N) {x : ℝ} (hx : 0 < x) {g : ℝ → ℝ} (hg : Measurable g)
    (hterminal : Integrable (fun y => F (s+k+1) y * |g y|) besqSpatialVolume) :
    Integrable (fun y => spatialChain w s k x y * |g y|) besqSpatialVolume := by
  let C := w s x / F (s+1) x
  have hC : 0 ≤ C := div_nonneg (H.weight_positive s (by omega) x hx).le
    (H.source_positive (s+1) (by omega) x hx).le
  have hP : Measurable (spatialChain w s k x) :=
    (measurable_uncurry_spatialChain w hw s k).comp (measurable_const.prodMk measurable_id)
  apply (hterminal.const_mul C).mono'
    (hP.aestronglyMeasurable.mul (continuous_abs.measurable.comp hg).aestronglyMeasurable)
  filter_upwards [ae_besqSpatialVolume_pos] with y hy
  have hB := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    (H.spatialChainNN_le_mul (s := s) hx k hsk hy)
  have hB' : spatialChain w s k x y ≤ C * F (s+k+1) y := by
    simpa only [spatialChain, hx, hy, and_self, ite_true, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hC, ENNReal.toReal_ofReal (H.source_positive _ hsk y hy).le, C] using hB
  have hP0 : 0 ≤ spatialChain w s k x y := by simp [spatialChain,hx,hy,ENNReal.toReal_nonneg]
  change ‖spatialChain w s k x y * |g y|‖ ≤ C * (F (s+k+1) y * |g y|)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hP0 (abs_nonneg _)), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hB' (abs_nonneg _)

end MatrixBMDrift.AppendixB
