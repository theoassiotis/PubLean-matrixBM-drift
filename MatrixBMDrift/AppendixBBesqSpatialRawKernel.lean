module

public import MatrixBMDrift.AppendixBBesqSpatialForwardAction
public import MatrixBMDrift.AppendixBBesqSpatialBackwardChapman
public import MatrixBMDrift.AppendixBVirtualBiorthogonal

/-! # Raw finite spatial propagation and terminal backward columns -/

@[expose] public section
noncomputable section
open Filter Set MeasureTheory

namespace MatrixBMDrift.AppendixB

/-- The cumulative physical kernel, made causal on the integer levels. -/
def spatialRawPropagation (w : ℕ → ℝ → ℝ) (s t : ℕ) (x y : ℝ) : ℝ :=
  if s < t then spatialChain w s (t-s-1) x y else 0

/-- The backward terminal column, with the positive carrier made explicit. -/
def spatialRawBackward (w : ℕ → ℝ → ℝ) (N : ℕ) (g : ℝ → ℝ)
    (a : ℕ) (x : ℝ) : ℝ :=
  if 0 < x then
    if a < N then ∫ y, spatialRawPropagation w a N x y * g y ∂besqSpatialVolume
    else g x
  else 0

theorem spatialRawPropagation_nonneg (w : ℕ → ℝ → ℝ) (s t : ℕ) (x y : ℝ) :
    0 ≤ spatialRawPropagation w s t x y := by
  unfold spatialRawPropagation spatialChain
  split_ifs <;> positivity

theorem spatialRawPropagation_causal (w : ℕ → ℝ → ℝ) (s t : ℕ)
    (hst : ¬ s < t) (x y : ℝ) : spatialRawPropagation w s t x y = 0 :=
  ite_eq_right hst

theorem measurable_uncurry_spatialRawPropagation (w : ℕ → ℝ → ℝ)
    (hm : ∀ i, Measurable (w i)) (s t : ℕ) :
    Measurable (Function.uncurry (spatialRawPropagation w s t)) := by
  by_cases hst : s < t
  · simpa only [Function.uncurry_def, spatialRawPropagation, hst, ite_true] using
      measurable_uncurry_spatialChain w hm s (t-s-1)
  · simp only [spatialRawPropagation, hst, ite_false, Function.uncurry_def]
    exact measurable_const

theorem measurable_spatialRawBackward (w : ℕ → ℝ → ℝ)
    (hm : ∀ i, Measurable (w i)) (N a : ℕ) (g : ℝ → ℝ) (hg : Measurable g) :
    Measurable (spatialRawBackward w N g a) := by
  have hi : Measurable (fun x =>
      ∫ y, spatialRawPropagation w a N x y * g y ∂besqSpatialVolume) :=
    (((measurable_uncurry_spatialRawPropagation w hm a N).mul
      (hg.comp measurable_snd)).stronglyMeasurable.integral_prod_right').measurable
  unfold spatialRawBackward
  by_cases ha : a < N
  · simpa only [ha, ite_true] using hi.ite measurableSet_Ioi measurable_const
  · simpa only [ha, ite_false] using hg.ite measurableSet_Ioi measurable_const

/-- Translating the level origin leaves the physical cumulative transfer unchanged. -/
theorem spatialChainNN_shift (w : ℕ → ℝ → ℝ) (r s k : ℕ) :
    spatialChainNN (fun j => w (r+j)) s k = spatialChainNN w (r+s) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [spatialChainNN, ih, Nat.add_assoc]

theorem spatialChain_shift (w : ℕ → ℝ → ℝ) (r s k : ℕ) :
    spatialChain (fun j => w (r+j)) s k = spatialChain w (r+s) k := by
  funext x y
  simp only [spatialChain, spatialChainNN_shift]

/-- All spatial arguments are allowed: nonpositive endpoints vanish, while
positive endpoints use the genuine absolutely integrable convolution. -/
theorem spatialRawPropagation_chapman (w : ℕ → ℝ → ℝ)
    (hm : ∀ i, Measurable (w i))
    (hc : ∀ i, ContinuousOn (w i) (Ioi (0:ℝ)))
    (s a t : ℕ) (hsa : s < a) (hat : a < t) (x y : ℝ) :
    Integrable (fun z => spatialRawPropagation w s a x z * spatialRawPropagation w a t z y)
      besqSpatialVolume ∧
    (∫ z, spatialRawPropagation w s a x z * spatialRawPropagation w a t z y
      ∂besqSpatialVolume) = spatialRawPropagation w s t x y := by
  have hst : s < t := hsa.trans hat
  simp only [spatialRawPropagation, hsa, hat, hst, ite_true]
  by_cases hx : 0 < x
  · by_cases hy : 0 < y
    · have hs : s+(a-s-1)+1 = a := by omega
      have hk : (a-s-1)+(t-a-1)+1 = t-s-1 := by omega
      simpa only [hs, hk] using spatialChain_chapman w hm hc s (a-s-1) (t-a-1) hx hy
    · simp [spatialChain, hy]
  · simp [spatialChain, hx]

/-- An independent positive carry source supplies actual signed and absolute
backward L1 at every positive start, using only its terminal absolute moment. -/
theorem PositiveThresholdForwardData.spatialRawPropagation_terminal
    {w A : ℕ → ℝ → ℝ} {N : ℕ} (H : PositiveThresholdForwardData w A N)
    (hm : ∀ i, Measurable (w i)) (s : ℕ) (hs : s < N)
    {x : ℝ} (hx : 0 < x) (g : ℝ → ℝ) (hg : Measurable g)
    (hterminal : Integrable (fun y => A N y * |g y|) besqSpatialVolume) :
    Integrable (fun y => spatialRawPropagation w s N x y * g y) besqSpatialVolume ∧
    Integrable (fun y => spatialRawPropagation w s N x y * |g y|) besqSpatialVolume := by
  have hi : Integrable (fun y => spatialChain w s (N-s-1) x y * |g y|)
      besqSpatialVolume := by
    apply H.spatialChain_absolute_terminal hm s (N-s-1) (by omega) hx hg
    simpa only [show s+(N-s-1)+1=N by omega] using hterminal
  have hia : Integrable (fun y => spatialRawPropagation w s N x y * |g y|)
      besqSpatialVolume := by simpa only [spatialRawPropagation, hs, ite_true] using hi
  refine ⟨hia.mono' ?_ ?_, hia⟩
  · exact ((measurable_uncurry_spatialRawPropagation w hm s N).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable.mul hg.aestronglyMeasurable
  · exact Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (spatialRawPropagation_nonneg w s N x y)]

/-- The naive backward propagation law for the actual cumulative terminal
column. The independent anchor supplies the absolute Fubini input. -/
theorem PositiveThresholdForwardData.spatialRawBackward_propagation
    {w A : ℕ → ℝ → ℝ} {N : ℕ} (H : PositiveThresholdForwardData w A N)
    (hm : ∀ i, Measurable (w i))
    (hc : ∀ i, ContinuousOn (w i) (Ioi (0:ℝ)))
    (s a : ℕ) (hsa : s < a) (ha : a ≤ N)
    (g : ℝ → ℝ) (hg : Measurable g)
    (hterminal : Integrable (fun y => A N y * |g y|) besqSpatialVolume) (x : ℝ) :
    Integrable (fun z => spatialRawPropagation w s a x z * spatialRawBackward w N g a z)
      besqSpatialVolume ∧
    (∫ z, spatialRawPropagation w s a x z * spatialRawBackward w N g a z
      ∂besqSpatialVolume) = spatialRawBackward w N g s x := by
  have hs : s < N := hsa.trans_le ha
  by_cases hx : 0 < x
  · have hp : ∀ᵐ z ∂besqSpatialVolume, 0 < z := ae_restrict_mem measurableSet_Ioi
    by_cases hat : a < N
    · have hAbs := (H.spatialRawPropagation_terminal hm s hs hx g hg hterminal).2
      have hAbs' : Integrable
          (fun y => spatialChain w s ((a-s-1)+(N-a-1)+1) x y * |g y|)
          besqSpatialVolume := by
        simpa only [spatialRawPropagation, hs, ite_true,
          show (a-s-1)+(N-a-1)+1=N-s-1 by omega] using hAbs
      have hB := (spatialChain_backward_chapman w hm hc s (a-s-1) (N-a-1)
        hx g hg hAbs').2
      have he : (fun z => spatialRawPropagation w s a x z * spatialRawBackward w N g a z)
          =ᵐ[besqSpatialVolume] fun z => spatialChain w s (a-s-1) x z *
            (∫ y, spatialChain w (s+(a-s-1)+1) (N-a-1) z y * g y
              ∂besqSpatialVolume) := by
        filter_upwards [hp] with z hz
        simp only [spatialRawPropagation, spatialRawBackward, hsa, hat, hz, ite_true,
          show s+(a-s-1)+1=a by omega]
      refine ⟨hB.1.congr he.symm, ?_⟩
      rw [integral_congr_ae he, hB.2]
      simp only [spatialRawBackward, spatialRawPropagation, hx, hs, ite_true,
        show (a-s-1)+(N-a-1)+1=N-s-1 by omega]
    · have haN : a = N := by omega
      subst a
      have he : (fun z => spatialRawPropagation w s N x z * spatialRawBackward w N g N z)
          =ᵐ[besqSpatialVolume] fun z => spatialRawPropagation w s N x z * g z := by
        filter_upwards [hp] with z hz
        simp [spatialRawBackward, hz]
      exact ⟨(H.spatialRawPropagation_terminal hm s hs hx g hg hterminal).1.congr he.symm,
        (integral_congr_ae he).trans (by simp [spatialRawBackward, hx, hs])⟩
  · simp [spatialRawPropagation, spatialRawBackward, spatialChain, hx, hsa]

end MatrixBMDrift.AppendixB
