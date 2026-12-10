module
public import MatrixBMDrift.AppendixAGlobalStoppedBounds
public import LaguerreEvolution.Internal.IntegralGronwallBound

/-! # Raw-exit stopped Gronwall comparison for actual vector Itô equations -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators
open LaguerreGeneral.Internal
namespace MatrixBMDrift

/-- A true-martingale square estimate implies stopped pathwise equality. All
measurability and time/expectation interchange are supplied by the actual raw
closed-exit approximations; no raw stopping-time assertion is used. -/
theorem appendixStoppedSquare_pathwise_equal {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    (ℱ : Filtration Time mΩ) (f : Time → Ω → ℝ) (hfa : StronglyAdapted ℱ f)
    (hfc : ∀ᵐ ω ∂P, Continuous (fun t => f t ω))
    (X Y : Time → Ω → Row n) (hXa : StronglyAdapted ℱ X) (hYa : StronglyAdapted ℱ Y)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω)) (T : Time) (C : ℝ≥0)
    (hb : ∀ᵐ ω ∂P, ∀ s ≤ boundedClosedExitTime f T ω, ∀ i,
      ‖X s ω i‖ ≤ (C:ℝ) ∧ ‖Y s ω i‖ ≤ (C:ℝ))
    (M : Fin n → Time → Ω → ℝ)
    (hMm : ∀ i, Martingale (M i) ℱ P)
    (hMc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t => M i t ω))
    (hM0 : ∀ i, ∫ ω, M i 0 ω ∂P = 0) (L : ℝ) (hL : 0 ≤ L)
    (hestimate : ∀ᵐ ω ∂P, ∀ t ≤ T,
      appendixSquareDistance (X (min t (boundedClosedExitTime f T ω)) ω)
          (Y (min t (boundedClosedExitTime f T ω)) ω) ≤
        (∑ i, M i (min t (boundedClosedExitTime f T ω)) ω) +
          L * ∫ r in Ioc (0:ℝ) (t:ℝ),
            appendixSquareDistance (X (min r.toNNReal (boundedClosedExitTime f T ω)) ω)
              (Y (min r.toNNReal (boundedClosedExitTime f T ω)) ω)) :
    ∀ᵐ ω ∂P, ∀ t ≤ boundedClosedExitTime f T ω, X t ω = Y t ω := by
  let q := boundedClosedExitTime f T
  let U := fun t ω => appendixSquareDistance (X (min t (q ω)) ω) (Y (min t (q ω)) ω)
  let D := fun t => ∫ ω, U t ω ∂P
  have hDU := appendixStoppedSquare_expectation ℱ f hfa hfc X Y hXa hYa hXc hYc T C hb
  have hUi (t) : Integrable (U t) P := hDU.1 t
  have hDn (t) : 0 ≤ D t := integral_nonneg (fun _ => appendixSquareDistance_nonneg _ _)
  have hvol (t : Time) (ht : t ≤ T) : D t ≤ L * ∫ r in Ioc (0:ℝ) (t:ℝ), D r.toNNReal := by
    have hIs (i : Fin n) := continuous_martingale_closed_exit_prefix_mean ℱ f hfa hfc
      (M i) (hMm i) (hMc i) T t ht
    have hMi := integrable_finsetSum Finset.univ (fun i _ => (hIs i).1)
    have hMean : (∫ ω, ∑ i, M i (min t (q ω)) ω ∂P) = 0 := by
      rw [integral_finsetSum _ (fun i _ => (hIs i).1)]
      simp only [fun i => (hIs i).2.trans (hM0 i),Finset.sum_const_zero]
    have hVi := (hDU.2.2 t).1
    have hp := integral_mono_ae (hUi t) (hMi.add (hVi.const_mul L))
      (hestimate.mono (fun _ h => h t ht))
    dsimp only [Pi.add_apply] at hp
    rw [integral_add hMi (hVi.const_mul L),integral_const_mul,hMean,zero_add,(hDU.2.2 t).2] at hp
    exact hp
  have hgr := continuous_volterra_le_exp (fun r : ℝ => D r.toNNReal)
    (hDU.2.1.comp continuous_real_toNNReal) 0 L T le_rfl hL
    (fun r _ => hDn r.toNNReal) (by
      intro r hr
      have h := hvol r.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hr.2)
      have he : (r.toNNReal : ℝ) = r := Real.coe_toNNReal _ hr.1
      rw [he] at h
      rw [intervalIntegral.integral_of_le hr.1]
      simpa only [zero_add] using h)
  have hfixed (t : Time) (ht : t ≤ T) :
      (fun ω => X (min t (q ω)) ω) =ᵐ[P] (fun ω => Y (min t (q ω)) ω) := by
    have hz : D t = 0 := by
      apply le_antisymm _ (hDn t)
      have h := hgr t ⟨t.coe_nonneg,ht⟩
      simpa only [Real.toNNReal_coe,zero_mul] using h
    have he := (integral_eq_zero_iff_of_nonneg
      (fun ω => appendixSquareDistance_nonneg (X (min t (q ω)) ω) (Y (min t (q ω)) ω)) (hUi t)).mp hz
    filter_upwards [he] with ω hω
    funext i
    have hs : (X (min t (q ω)) ω i-Y (min t (q ω)) ω i)^2 = 0 := by
      have hl := Finset.single_le_sum (fun j _ =>
        sq_nonneg (X (min t (q ω)) ω j-Y (min t (q ω)) ω j)) (Finset.mem_univ i)
      change appendixSquareDistance _ _ = 0 at hω
      dsimp only [appendixSquareDistance] at hω
      nlinarith only [hl,hω,sq_nonneg (X (min t (q ω)) ω i-Y (min t (q ω)) ω i)]
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hs)
  have hci (i : Fin n) := continuous_process_indistinguishable
    (fun t ω => X (min (min t T) (q ω)) ω i) (fun t ω => Y (min (min t T) (q ω)) ω i)
    (hXc.mono (fun _ h => ((continuous_apply i).comp h).comp
      ((continuous_id.min continuous_const).min continuous_const)))
    (hYc.mono (fun _ h => ((continuous_apply i).comp h).comp
      ((continuous_id.min continuous_const).min continuous_const)))
    (fun t => (hfixed (min t T) (min_le_right _ _)).mono (fun _ h => congrFun h i))
  have hall : ∀ᵐ ω ∂P, ∀ i, ∀ t, X (min (min t T) (q ω)) ω i =
      Y (min (min t T) (q ω)) ω i := ae_all_iff.mpr hci
  filter_upwards [hall] with ω hω t ht
  have htT : t ≤ T := ht.trans (boundedClosedExitTime_le f T ω)
  change t ≤ q ω at ht
  funext i
  simpa only [min_eq_left htT,min_eq_left ht] using hω i t

end MatrixBMDrift
