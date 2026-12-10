module

public import MatrixBMDrift.Section4LocalTimeStieltjesLimit
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-! Passing nonnegative curvature bounds to actual regulator contact measures.
The source-facing array theorem is not changed: the coordinate-density estimate
and its stopped localization remain explicit inputs to this intermediate bridge. -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped NNReal ENNReal Topology
open InterlacingDiffusions.Reflection

namespace MatrixBMDrift

/-- Fatou's inequality for a real sequence converging in measure, written in
terms of its actual nonnegative expectation. -/
theorem lintegral_ofReal_le_of_tendstoInMeasure
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {f : ℕ → Ω → ℝ} {g : Ω → ℝ} {C : ℝ≥0∞}
    (hf : ∀ n, AEStronglyMeasurable (f n) P)
    (hconv : TendstoInMeasure P f atTop g)
    (hbound : ∀ n, (∫⁻ ω, ENNReal.ofReal (f n ω) ∂P) ≤ C) :
    (∫⁻ ω, ENNReal.ofReal (g ω) ∂P) ≤ C := by
  obtain ⟨ns,hns,hlim⟩ := hconv.exists_seq_tendsto_ae
  have hlim' : ∀ᵐ ω ∂P, Tendsto (fun n => ENNReal.ofReal (f (ns n) ω)) atTop
      (𝓝 (ENNReal.ofReal (g ω))) :=
    hlim.mono fun ω hω => ENNReal.continuous_ofReal.continuousAt.tendsto.comp hω
  calc
    _ = ∫⁻ ω, liminf (fun n => ENNReal.ofReal (f (ns n) ω)) atTop ∂P :=
      lintegral_congr_ae (hlim'.mono fun ω hω => hω.liminf_eq.symm)
    _ ≤ liminf (fun n => ∫⁻ ω, ENNReal.ofReal (f (ns n) ω) ∂P) atTop :=
      lintegral_liminf_le' fun n => (hf (ns n)).aemeasurable.ennreal_ofReal
    _ ≤ C := (liminf_le_limsup).trans (limsup_le_of_le
      (h := Filter.Eventually.of_forall fun n => hbound (ns n)))

/-- A continuous nonnegative cutoff that is at least one on a contact face
majorizes its actual regulator mass, including any singular part. -/
theorem stieltjes_contact_measure_le_cutoff
    (K : StieltjesFunction ℝ≥0) (T : ℝ≥0) (A : Set ℝ≥0) (hA : MeasurableSet A)
    (L : ℝ≥0 → ℝ) (hL : ContinuousOn L (Icc 0 T))
    (hLpos : ∀ t ∈ Icc 0 T, 0 ≤ L t)
    (hLone : ∀ t ∈ Icc 0 T, t ∈ A → 1 ≤ L t) :
    (K.measure.restrict (Icc 0 T)) A ≤
      ENNReal.ofReal (∫ t in Icc 0 T, L t ∂K.measure) := by
  rw [ofReal_integral_eq_lintegral_ofReal hL.integrableOn_Icc
    ((ae_restrict_mem measurableSet_Icc).mono fun t ht => hLpos t ht)]
  rw [← lintegral_indicator_one hA]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (μ := K.measure) measurableSet_Icc] with t ht
  by_cases hta : t ∈ A
  · simpa only [indicator_of_mem hta,Pi.one_apply] using
      (show (1 : ℝ≥0∞) ≤ ENNReal.ofReal (L t) from
        (by simpa using ENNReal.ofReal_le_ofReal (hLone t ht hta)))
  · simp only [indicator_of_notMem hta,zero_le]

/-- If continuous contact cutoffs have uniformly vanishing nonnegative
expectation along genuine cumulative curvature approximants, the limiting
actual regulator gives the contact face zero mass. This is the finite bridge
needed by induction through neighboring rows; no zero regulator-mass premise
is assumed. -/
theorem ae_stieltjes_contact_null_of_curvature_bounds
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (k : ℕ → Ω → StieltjesFunction ℝ≥0) (K : Ω → StieltjesFunction ℝ≥0)
    (T : ℝ≥0) (A : Ω → Set ℝ≥0) (hA : ∀ᵐ ω ∂P, MeasurableSet (A ω))
    (hAm : AEMeasurable (fun ω => ((K ω).measure.restrict (Icc 0 T)) (A ω)) P)
    (L : ℕ → Ω → ℝ≥0 → ℝ)
    (hL : ∀ d, ∀ᵐ ω ∂P, ContinuousOn (L d ω) (Icc 0 T))
    (hLpos : ∀ d, ∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T, 0 ≤ L d ω t)
    (hLone : ∀ d, ∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T, t ∈ A ω → 1 ≤ L d ω t)
    (hmesh : ∀ n i : ℕ, TendstoInMeasure P
      (fun m ω => k m ω (uniformTime T n i)) atTop
      (fun ω => K ω (uniformTime T n i)))
    (hT : TendstoInMeasure P (fun m ω => k m ω T) atTop (fun ω => K ω T))
    (hm : ∀ d m, AEStronglyMeasurable
      (fun ω => ∫ t in Icc 0 T, L d ω t ∂(k m ω).measure) P)
    (C : ℕ → ℝ≥0∞) (hC : Tendsto C atTop (𝓝 0))
    (hbound : ∀ d m,
      (∫⁻ ω, ENNReal.ofReal (∫ t in Icc 0 T, L d ω t ∂(k m ω).measure) ∂P) ≤ C d) :
    ∀ᵐ ω ∂P, ((K ω).measure.restrict (Icc 0 T)) (A ω) = 0 := by
  have hlimit (d : ℕ) :
      (∫⁻ ω, ENNReal.ofReal (∫ t in Icc 0 T, L d ω t ∂(K ω).measure) ∂P) ≤ C d :=
    lintegral_ofReal_le_of_tendstoInMeasure P (hm d)
      (stieltjesIntegral_tendstoInMeasure_of_cumulative P k K (L d) T (hL d) hmesh hT (hm d))
      (hbound d)
  have hmass (d : ℕ) : (∫⁻ ω, ((K ω).measure.restrict (Icc 0 T)) (A ω) ∂P) ≤ C d := by
    apply le_trans (lintegral_mono_ae _) (hlimit d)
    filter_upwards [hA,hL d,hLpos d,hLone d] with ω ha hc hp ho
    exact stieltjes_contact_measure_le_cutoff (K ω) T (A ω) ha (L d ω) hc hp ho
  have hz : (∫⁻ ω, ((K ω).measure.restrict (Icc 0 T)) (A ω) ∂P) = 0 :=
    le_antisymm (ge_of_tendsto' hC hmass) zero_le
  exact (lintegral_eq_zero_iff' hAm).mp hz

end MatrixBMDrift
