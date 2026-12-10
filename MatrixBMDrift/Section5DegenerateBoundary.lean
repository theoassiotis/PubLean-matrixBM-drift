module

public import MatrixBMDrift.Section4GeneralScalarRegularity

/-! Boundary estimates for the recursive unperturbed weights in Section 5.1.
A bound for the primal weight gives an equal-fibre bound with a cumulative
speed mass in each coordinate. The entrance integral controls the next
unequal fibre, including at zero. -/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal
open InterlacingDiffusions

namespace MatrixBMDrift

/-- The scale measure density on the positive half-line, extended by zero. -/
def degenerateScale (a b : ℝ → ℝ) : ℝ → ℝ≥0∞ :=
  fun x => ENNReal.ofReal ((Ioi 0).piecewise (scaleDensity a b) (fun _ => 0) x)

/-- The speed measure density on the positive half-line, extended by zero. -/
def degenerateSpeed (a b : ℝ → ℝ) : ℝ → ℝ≥0∞ :=
  fun x => ENNReal.ofReal ((Ioi 0).piecewise (speedDensity a b) (fun _ => 0) x)

/-- Positive speed mass below a spatial point. -/
def degenerateSpeedMass (a b : ℝ → ℝ) (x : ℝ) : ℝ≥0∞ :=
  ∫⁻ z in Ioo 0 x, degenerateSpeed a b z

/-- The finite cumulative scale-speed integral at the entrance endpoint. -/
def degenerateEntranceMass (a b : ℝ → ℝ) (x : ℝ) : ℝ≥0∞ :=
  ∫⁻ z in Ioo 0 x, degenerateSpeedMass a b z * degenerateScale a b z

theorem degenerateScale_of_pos (a b : ℝ → ℝ) {x : ℝ} (hx : 0 < x) :
    degenerateScale a b x = ENNReal.ofReal (scaleDensity a b x) := by
  simp only [degenerateScale, Set.piecewise, mem_Ioi, ite_eq_left hx]

theorem degenerateSpeed_of_pos (a b : ℝ → ℝ) {x : ℝ} (hx : 0 < x) :
    degenerateSpeed a b x = ENNReal.ofReal (speedDensity a b x) := by
  simp only [degenerateSpeed, Set.piecewise, mem_Ioi, ite_eq_left hx]

theorem measurable_degenerateScale {a b : ℝ → ℝ} (R : ScalarDiffusionRegularOn a b (Ioi 0)) :
    Measurable (degenerateScale a b) := by
  have hs : ContinuousOn (scaleDensity a b) (Ioi 0) := by
    simpa only [scalarScaleDensity_one_one] using R.scaleDensity_continuousOn zero_lt_one 1
  exact (hs.measurable_piecewise continuousOn_const measurableSet_Ioi).ennreal_ofReal

theorem measurable_degenerateSpeed {a b : ℝ → ℝ} (R : ScalarDiffusionRegularOn a b (Ioi 0)) :
    Measurable (degenerateSpeed a b) := by
  have hs : ContinuousOn (speedDensity a b) (Ioi 0) := by
    simpa only [scalarSpeedDensity_one_one] using R.speedDensity_continuousOn zero_lt_one zero_lt_one
  exact (hs.measurable_piecewise continuousOn_const measurableSet_Ioi).ennreal_ofReal

theorem degenerateSpeedMass_mono (a b : ℝ → ℝ) : Monotone (degenerateSpeedMass a b) :=
  fun _ _ hxy => lintegral_mono_set (Ioo_subset_Ioo_right hxy)

theorem degenerateSpeedMass_eq (a b : ℝ → ℝ) (x : ℝ) :
    degenerateSpeedMass a b x = ∫⁻ z in Ioo 0 x, ENNReal.ofReal (speedDensity a b z) := by
  classical
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro z hz
  exact degenerateSpeed_of_pos a b hz.1

theorem degenerateSpeedMass_lt_top {a b : ℝ → ℝ} (R : ScalarDiffusionRegularOn a b (Ioi 0))
    (hE : EntranceZeroNaturalInfinity a b) (x : ℝ) :
    degenerateSpeedMass a b x < ∞ := by
  rw [degenerateSpeedMass_eq]
  have hm : ContinuousOn (speedDensity a b) (Ioi 0) := by
    simpa only [scalarSpeedDensity_one_one] using R.speedDensity_continuousOn zero_lt_one zero_lt_one
  exact endpointIntegral_left_lintegral_lt_top hm (fun z _ => scaleDensity_pos _ _ _) hE.2.1 x

theorem degenerateEntranceMass_one_eq (a b : ℝ → ℝ) :
    degenerateEntranceMass a b 1 = endpointIntegral true (speedDensity a b) (scaleDensity a b) := by
  classical
  unfold degenerateEntranceMass endpointIntegral
  simp only [ite_true, degenerateSpeedMass_eq]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro z hz
  dsimp only
  rw [degenerateScale_of_pos a b hz.1]

/-- The entrance test at the reference point implies finiteness at any
positive cutoff. On the part bounded away from zero the scale density is
locally integrable and the cumulative speed mass is bounded. -/
theorem degenerateEntranceMass_lt_top {a b : ℝ → ℝ} (R : ScalarDiffusionRegularOn a b (Ioi 0))
    (hE : EntranceZeroNaturalInfinity a b) (x : ℝ) :
    degenerateEntranceMass a b x < ∞ := by
  classical
  let F := fun z => degenerateSpeedMass a b z * degenerateScale a b z
  have hs : ContinuousOn (scaleDensity a b) (Ioi 0) := by
    simpa only [scalarScaleDensity_one_one] using R.scaleDensity_continuousOn zero_lt_one 1
  have hc : IntegrableOn (scaleDensity a b) (Icc 1 x) :=
    (hs.mono (fun _ hz => zero_lt_one.trans_le hz.1)).integrableOn_Icc
  have hc' : (∫⁻ z in Icc 1 x, degenerateScale a b z) < ∞ := by
    have he : (∫⁻ z in Icc 1 x, degenerateScale a b z) =
        ∫⁻ z in Icc 1 x, ENNReal.ofReal (scaleDensity a b z) := by
      apply setLIntegral_congr_fun measurableSet_Icc
      intro z hz
      exact degenerateScale_of_pos a b (zero_lt_one.trans_le hz.1)
    rw [he]
    exact hc.setLIntegral_lt_top
  have hx := degenerateSpeedMass_lt_top R hE x
  have hcompact : (∫⁻ z in Icc 1 x, F z) < ∞ := by
    calc
      _ ≤ ∫⁻ z in Icc 1 x, degenerateSpeedMass a b x * degenerateScale a b z := by
        apply setLIntegral_mono' measurableSet_Icc
        intro z hz
        exact mul_le_mul' (degenerateSpeedMass_mono a b hz.2) le_rfl
      _ = _ := lintegral_const_mul' _ _ hx.ne
      _ < ∞ := ENNReal.mul_lt_top hx hc'
  have hcover : Ioo (0 : ℝ) x ⊆ Ioo 0 1 ∪ Icc 1 x := by
    intro z hz
    rcases lt_or_ge z 1 with h | h
    · exact Or.inl ⟨hz.1,h⟩
    · exact Or.inr ⟨h,hz.2.le⟩
  have hone : (∫⁻ z in Ioo 0 1, F z) < ∞ := by
    rw [← degenerateEntranceMass, degenerateEntranceMass_one_eq]
    exact hE.2.1
  exact (lintegral_mono_set hcover).trans_lt
    ((lintegral_union_le _ _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨hone,hcompact⟩))

end MatrixBMDrift
