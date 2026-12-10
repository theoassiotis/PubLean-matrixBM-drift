module

public import MatrixBMDrift.Interacting
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal

namespace MatrixBMDrift

/-- A finite left endpoint quadrature forces every strictly smaller inner mass to be finite. -/
theorem endpointIntegral_left_inner_lt_top {f g : ℝ → ℝ}
    (hg : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < g x)
    (hfin : endpointIntegral true f g < ∞) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    (∫⁻ x in Ioo 0 y, ENNReal.ofReal (f x)) < ∞ := by
  by_contra h
  have hinf : (∫⁻ x in Ioo 0 y, ENNReal.ofReal (f x)) = ∞ :=
    top_le_iff.mp (not_lt.mp h)
  have heq : (∫⁻ x in Ioo y 1,
      (∫⁻ z in Ioo 0 x, ENNReal.ofReal (f z)) * ENNReal.ofReal (g x)) = ∞ := by
    calc
      _ = ∫⁻ _x in Ioo y 1, (∞ : ℝ≥0∞) := by
        apply setLIntegral_congr_fun measurableSet_Ioo
        intro x hx
        have hx' : x ∈ Ioo (0 : ℝ) 1 := ⟨hy.1.trans hx.1, hx.2⟩
        have hinner : (∫⁻ z in Ioo 0 x, ENNReal.ofReal (f z)) = ∞ := by
          apply top_le_iff.mp
          rw [← hinf]
          exact lintegral_mono_set (Ioo_subset_Ioo_right hx.1.le)
        dsimp only
        rw [hinner, ENNReal.top_mul]
        simp [ENNReal.ofReal_eq_zero, not_le.mpr (hg x hx')]
      _ = ∞ := by
        rw [lintegral_const, Measure.restrict_apply_univ]
        simp [Real.volume_Ioo, ENNReal.ofReal_eq_zero, not_le.mpr (sub_pos.mpr hy.2)]
  have hle : (∫⁻ x in Ioo y 1,
      (∫⁻ z in Ioo 0 x, ENNReal.ofReal (f z)) * ENNReal.ofReal (g x)) ≤
      endpointIntegral true f g := by
    simpa [endpointIntegral] using
      (lintegral_mono_set (f := fun x =>
        (∫⁻ z in Ioo 0 x, ENNReal.ofReal (f z)) * ENNReal.ofReal (g x))
        (Ioo_subset_Ioo_left hy.1.le))
  rw [heq] at hle
  exact (not_lt_of_ge hle) hfin

/-- Extending the upper limit inside the positive half-line preserves finite positive-part mass. -/
theorem lintegral_Ioo_zero_lt_top_of_continuousOn {f : ℝ → ℝ}
    (hf : ContinuousOn f (Ioi 0)) {b : ℝ} (hb : 0 < b)
    (hbase : (∫⁻ x in Ioo 0 b, ENNReal.ofReal (f x)) < ∞) (y : ℝ) :
    (∫⁻ x in Ioo 0 y, ENNReal.ofReal (f x)) < ∞ := by
  have hcompact : IntegrableOn f (Icc b y) :=
    (hf.mono (fun x hx => hb.trans_le hx.1)).integrableOn_Icc
  have hcover : Ioo (0 : ℝ) y ⊆ Ioo 0 b ∪ Icc b y := by
    intro x hx
    by_cases hxb : x < b
    · exact Or.inl ⟨hx.1, hxb⟩
    · exact Or.inr ⟨le_of_not_gt hxb, hx.2.le⟩
  exact (lintegral_mono_set hcover).trans_lt
    ((lintegral_union_le _ _ _).trans_lt
      (ENNReal.add_lt_top.mpr ⟨hbase, hcompact.setLIntegral_lt_top⟩))

/-- The entrance quadrature gives finite speed mass on every initial interval. -/
theorem endpointIntegral_left_lintegral_lt_top {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Ioi 0))
    (hg : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < g x)
    (hfin : endpointIntegral true f g < ∞) (y : ℝ) :
    (∫⁻ x in Ioo 0 y, ENNReal.ofReal (f x)) < ∞ := by
  apply lintegral_Ioo_zero_lt_top_of_continuousOn hf (b := 1 / 2) (by norm_num)
  exact endpointIntegral_left_inner_lt_top hg hfin (by norm_num)

/-- For a nonnegative continuous density, finite endpoint mass is Bochner integrability. -/
theorem endpointIntegral_left_integrableOn {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Ioi 0)) (hfpos : ∀ x > 0, 0 ≤ f x)
    (hg : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < g x)
    (hfin : endpointIntegral true f g < ∞) (y : ℝ) :
    IntegrableOn f (Ioo 0 y) := by
  apply (lintegral_ofReal_ne_top_iff_integrable
    ((hf.mono (fun _ hx => hx.1)).aestronglyMeasurable measurableSet_Ioo) ?_).mp
  · exact (endpointIntegral_left_lintegral_lt_top hf hg hfin y).ne
  · exact (ae_restrict_mem measurableSet_Ioo).mono (fun x hx => hfpos x hx.1)

/-- Two finite initial masses force the left endpoint quadrature to be finite. -/
theorem endpointIntegral_left_lt_top_of_lintegral_lt_top {f g : ℝ → ℝ}
    (hf : (∫⁻ x in Ioo 0 1, ENNReal.ofReal (f x)) < ∞)
    (hg : (∫⁻ x in Ioo 0 1, ENNReal.ofReal (g x)) < ∞) :
    endpointIntegral true f g < ∞ := by
  unfold endpointIntegral
  simp only [ite_true]
  calc
    _ ≤ ∫⁻ x in Ioo (0 : ℝ) 1,
        (∫⁻ z in Ioo 0 1, ENNReal.ofReal (f z)) * ENNReal.ofReal (g x) := by
      apply setLIntegral_mono' measurableSet_Ioo
      intro x hx
      exact mul_le_mul' (lintegral_mono_set (Ioo_subset_Ioo_right hx.2.le)) le_rfl
    _ = (∫⁻ z in Ioo (0 : ℝ) 1, ENNReal.ofReal (f z)) *
        (∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (g x)) :=
      lintegral_const_mul' _ _ hf.ne
    _ < ∞ := ENNReal.mul_lt_top hf hg

/-- Infinite opposite quadrature and finite speed mass force infinite scale mass
on every interval abutting the entrance endpoint. -/
theorem endpointIntegral_left_lintegral_eq_top {s m : ℝ → ℝ}
    (hs : ContinuousOn s (Ioi 0))
    (hmass : (∫⁻ x in Ioo 0 1, ENNReal.ofReal (m x)) < ∞)
    (hinf : endpointIntegral true s m = ∞) {y : ℝ} (hy : 0 < y) :
    (∫⁻ x in Ioo 0 y, ENNReal.ofReal (s x)) = ∞ := by
  by_contra h
  have hsfin := lintegral_Ioo_zero_lt_top_of_continuousOn hs hy
    (lt_top_iff_ne_top.mpr h) 1
  have hfin := endpointIntegral_left_lt_top_of_lintegral_lt_top hsfin hmass
  rw [hinf] at hfin
  exact (lt_irrefl _) hfin

/-- The two entrance tests imply finite speed mass and infinite scale mass at zero. -/
theorem entranceEndpoint_masses {s m : ℝ → ℝ}
    (hs : ContinuousOn s (Ioi 0)) (hm : ContinuousOn m (Ioi 0))
    (hspos : ∀ x > 0, 0 < s x)
    (hfinite : endpointIntegral true m s < ∞)
    (hinfinite : endpointIntegral true s m = ∞) {y : ℝ} (hy : 0 < y) :
    (∫⁻ x in Ioo 0 y, ENNReal.ofReal (m x)) < ∞ ∧
      (∫⁻ x in Ioo 0 y, ENNReal.ofReal (s x)) = ∞ := by
  have hpos : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < s x := fun x hx => hspos x hx.1
  exact ⟨endpointIntegral_left_lintegral_lt_top hm hpos hfinite y,
    endpointIntegral_left_lintegral_eq_top hs
      (endpointIntegral_left_lintegral_lt_top hm hpos hfinite 1) hinfinite hy⟩

/-- Bochner form of the entrance-endpoint consequences for positive densities. -/
theorem entranceEndpoint_integrableOn_and_lintegral_eq_top {s m : ℝ → ℝ}
    (hs : ContinuousOn s (Ioi 0)) (hm : ContinuousOn m (Ioi 0))
    (hspos : ∀ x > 0, 0 < s x) (hmpos : ∀ x > 0, 0 ≤ m x)
    (hfinite : endpointIntegral true m s < ∞)
    (hinfinite : endpointIntegral true s m = ∞) {y : ℝ} (hy : 0 < y) :
    IntegrableOn m (Ioo 0 y) ∧
      (∫⁻ x in Ioo 0 y, ENNReal.ofReal (s x)) = ∞ := by
  exact ⟨endpointIntegral_left_integrableOn hm hmpos
      (fun x hx => hspos x hx.1) hfinite y,
    (entranceEndpoint_masses hs hm hspos hfinite hinfinite hy).2⟩

end MatrixBMDrift
