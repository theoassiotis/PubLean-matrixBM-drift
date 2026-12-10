module

public import MatrixBMDrift.AppendixBBesqSpatialRawKernel

/-! # Genuine terminal pairings and source-birth forward propagation -/

@[expose] public section
noncomputable section
open Filter Set MeasureTheory

namespace MatrixBMDrift.AppendixB

/-- The forward source is absent before birth and outside the positive carrier. -/
def spatialBornForward {n : ℕ} (birth : Fin n → ℕ)
    (F : Fin n → ℕ → ℝ → ℝ) (a : ℕ) (i : Fin n) (x : ℝ) : ℝ :=
  if birth i ≤ a ∧ 0 < x then F i a x else 0

/-- The cutoff forward columns are globally measurable from the actual
post-birth carry data; no regularity before birth is required. -/
theorem measurable_spatialBornForward {n N : ℕ}
    (w : ℕ → ℝ → ℝ) (birth : Fin n → ℕ) (F : Fin n → ℕ → ℝ → ℝ)
    (H : ∀ i, PositiveThresholdForwardData (fun k => w (birth i+k))
      (fun k => F i (birth i+k)) (N-birth i))
    (a : ℕ) (ha : a ≤ N) (i : Fin n) :
    Measurable (spatialBornForward birth F a i) := by
  change Measurable (fun x => if birth i ≤ a ∧ 0 < x then F i a x else 0)
  by_cases hb : birth i ≤ a
  · have hf : Measurable (F i a) := by
      simpa only [show birth i+(a-birth i)=a by omega] using
        (H i).source_measurable (a-birth i) (by omega)
    have hi : Measurable (fun x : ℝ => if 0 < x then F i a x else 0) :=
      hf.ite measurableSet_Ioi measurable_const
    simpa only [hb, true_and] using hi
  · simp only [hb, false_and, ite_false]
    exact measurable_const

/-- Scalar forward action of a positive carry source, including zero terminal
coordinates outside the scalar reference carrier. -/
theorem PositiveThresholdForwardData.spatialRawPropagation_forward
    {w F : ℕ → ℝ → ℝ} {N : ℕ} (H : PositiveThresholdForwardData w F N)
    (hm : ∀ i, Measurable (w i))
    (hc : ∀ i, ContinuousOn (w i) (Ioi (0:ℝ)))
    (a t : ℕ) (hat : a < t) (ht : t ≤ N) (y : ℝ) :
    Integrable (fun z => F a z * spatialRawPropagation w a t z y) besqSpatialVolume ∧
    (∫ z, F a z * spatialRawPropagation w a t z y ∂besqSpatialVolume) =
      if 0 < y then F t y else 0 := by
  by_cases hy : 0 < y
  · have h := H.integral_spatialChain hm hc a (t-a-1) (by omega) hy
    simpa only [spatialRawPropagation, hat, hy, ite_true,
      show a+(t-a-1)+1=t by omega] using h
  · simp [spatialRawPropagation, spatialChain, hat, hy]

/-- Forward/backward terminal duality for the actual raw terminal column.
Both the pairing product and its value are obtained from absolute Fubini. -/
theorem PositiveThresholdForwardData.spatialRawBackward_pair
    {w F : ℕ → ℝ → ℝ} {N : ℕ} (H : PositiveThresholdForwardData w F N)
    (hm : ∀ i, Measurable (w i))
    (hc : ∀ i, ContinuousOn (w i) (Ioi (0:ℝ)))
    (a : ℕ) (ha : a ≤ N) (g : ℝ → ℝ) (hg : Measurable g)
    (hterminal : Integrable (fun y => F N y * |g y|) besqSpatialVolume) :
    Integrable (fun z => F a z * spatialRawBackward w N g a z) besqSpatialVolume ∧
    (∫ z, F a z * spatialRawBackward w N g a z ∂besqSpatialVolume) =
      ∫ y, F N y * g y ∂besqSpatialVolume := by
  have hp : ∀ᵐ z ∂besqSpatialVolume, 0 < z := ae_restrict_mem measurableSet_Ioi
  by_cases hat : a < N
  · have hcol := H.spatialRawPropagation_forward hm hc a N hat le_rfl
    have hterminal' : Integrable (fun y =>
        (∫ z, F a z * spatialRawPropagation w a N z y ∂besqSpatialVolume) * |g y|)
        besqSpatialVolume := by
      apply hterminal.congr
      filter_upwards [hp] with y hy
      rw [(hcol y).2, ite_eq_left hy]
    have hF0 : ∀ᵐ z ∂besqSpatialVolume, 0 ≤ F a z :=
      hp.mono fun z hz => (H.source_positive a ha z hz).le
    have hB := nonnegativeForward_absoluteTerminal besqSpatialVolume besqSpatialVolume
      (spatialRawPropagation w a N) (F a) g
      (measurable_uncurry_spatialRawPropagation w hm a N)
      (H.source_measurable a ha) hg
      (fun y => Eventually.of_forall fun z => spatialRawPropagation_nonneg w a N z y)
      hF0 (fun y => (hcol y).1) hterminal'
    have he : (fun z => F a z * spatialRawBackward w N g a z)
        =ᵐ[besqSpatialVolume] fun z => F a z *
          (∫ y, spatialRawPropagation w a N z y * g y ∂besqSpatialVolume) := by
      filter_upwards [hp] with z hz
      simp only [spatialRawBackward, hz, hat, ite_true]
    refine ⟨hB.2.1.congr he.symm, (integral_congr_ae he).trans (hB.2.2.trans ?_)⟩
    apply integral_congr_ae
    filter_upwards [hp] with y hy
    rw [(hcol y).2, ite_eq_left hy]
  · have haN : a = N := by omega
    subst a
    have hi : Integrable (fun z => F N z * g z) besqSpatialVolume := by
      apply hterminal.mono'
        ((H.source_measurable N le_rfl).aestronglyMeasurable.mul hg.aestronglyMeasurable)
      filter_upwards [hp] with z hz
      change ‖F N z * g z‖ ≤ F N z * |g z|
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (H.source_positive N le_rfl z hz).le]
    have he : (fun z => F N z * spatialRawBackward w N g N z)
        =ᵐ[besqSpatialVolume] fun z => F N z * g z := by
      filter_upwards [hp] with z hz
      simp [spatialRawBackward, hz]
    exact ⟨hi.congr he.symm, integral_congr_ae he⟩

/-- Translating all level labels also translates the causal physical kernel. -/
theorem spatialRawPropagation_shift (w : ℕ → ℝ → ℝ) (r s t : ℕ) :
    spatialRawPropagation (fun j => w (r+j)) s t = spatialRawPropagation w (r+s) (r+t) := by
  funext x y
  have hlt : (r+s < r+t) ↔ s < t := by omega
  have hsub : r+t-(r+s)-1=t-s-1 := by omega
  simp only [spatialRawPropagation, hlt, hsub, spatialChain_shift]

theorem spatialRawBackward_shift (w : ℕ → ℝ → ℝ) (r N a : ℕ) (g : ℝ → ℝ) :
    spatialRawBackward (fun j => w (r+j)) N g a = spatialRawBackward w (r+N) g (r+a) := by
  funext x
  have hlt : (r+a < r+N) ↔ a < N := by omega
  simp only [spatialRawBackward, spatialRawPropagation_shift, hlt]

/-- Birth-shifted positive carry data give the exact active-source forward
law on the original global integer levels, with actual product L1. -/
theorem spatialBornForward_propagation {n : ℕ}
    (w : ℕ → ℝ → ℝ) (hm : ∀ i, Measurable (w i))
    (hc : ∀ i, ContinuousOn (w i) (Ioi (0:ℝ))) (N : ℕ)
    (birth : Fin n → ℕ) (F : Fin n → ℕ → ℝ → ℝ)
    (H : ∀ i, PositiveThresholdForwardData (fun k => w (birth i+k))
      (fun k => F i (birth i+k)) (N-birth i))
    (a t : ℕ) (hat : a < t) (ht : t ≤ N) (i : Fin n) (y : ℝ) :
    Integrable (fun z => spatialBornForward birth F a i z * spatialRawPropagation w a t z y)
      besqSpatialVolume ∧
    (∫ z, spatialBornForward birth F a i z * spatialRawPropagation w a t z y
      ∂besqSpatialVolume) =
      if birth i ≤ a then spatialBornForward birth F t i y else 0 := by
  classical
  by_cases hb : birth i ≤ a
  · have h := (H i).spatialRawPropagation_forward (fun k => hm (birth i+k))
      (fun k => hc (birth i+k)) (a-birth i) (t-birth i) (by omega) (by omega) y
    have haEq : birth i+(a-birth i)=a := by omega
    have htEq : birth i+(t-birth i)=t := by omega
    simp only [spatialRawPropagation_shift, haEq, htEq] at h
    have he : (fun z => spatialBornForward birth F a i z * spatialRawPropagation w a t z y)
        =ᵐ[besqSpatialVolume] fun z => F i a z * spatialRawPropagation w a t z y := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
      change 0 < z at hz
      simp only [spatialBornForward, hb, hz, and_self, ite_true]
    refine ⟨h.1.congr he.symm, (integral_congr_ae he).trans (h.2.trans ?_)⟩
    simp [spatialBornForward, hb, show birth i ≤ t by omega]
  · simp [spatialBornForward, hb]

/-- Every active source pairs with a raw backward column by its unchanged
terminal moment; before birth the pairing is zero. -/
theorem spatialBornForward_backward_pair {n : ℕ}
    (w : ℕ → ℝ → ℝ) (hm : ∀ i, Measurable (w i))
    (hc : ∀ i, ContinuousOn (w i) (Ioi (0:ℝ))) (N : ℕ)
    (birth : Fin n → ℕ) (hbN : ∀ i, birth i ≤ N) (F : Fin n → ℕ → ℝ → ℝ)
    (H : ∀ i, PositiveThresholdForwardData (fun k => w (birth i+k))
      (fun k => F i (birth i+k)) (N-birth i))
    (a : ℕ) (ha : a ≤ N) (i : Fin n) (g : ℝ → ℝ) (hg : Measurable g)
    (hterminal : Integrable (fun y => F i N y * |g y|) besqSpatialVolume) :
    Integrable (fun z => spatialBornForward birth F a i z * spatialRawBackward w N g a z)
      besqSpatialVolume ∧
    (∫ z, spatialBornForward birth F a i z * spatialRawBackward w N g a z
      ∂besqSpatialVolume) =
      if birth i ≤ a then (∫ y, F i N y * g y ∂besqSpatialVolume) else 0 := by
  classical
  by_cases hb : birth i ≤ a
  · have haEq : birth i+(a-birth i)=a := by omega
    have hNEq : birth i+(N-birth i)=N := by have := hbN i; omega
    have ht : Integrable (fun y => F i (birth i+(N-birth i)) y * |g y|)
        besqSpatialVolume := by simpa only [hNEq] using hterminal
    have h := (H i).spatialRawBackward_pair (fun k => hm (birth i+k))
      (fun k => hc (birth i+k)) (a-birth i) (by omega) g hg ht
    simp only [spatialRawBackward_shift, haEq, hNEq] at h
    have he : (fun z => spatialBornForward birth F a i z * spatialRawBackward w N g a z)
        =ᵐ[besqSpatialVolume] fun z => F i a z * spatialRawBackward w N g a z := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
      change 0 < z at hz
      simp only [spatialBornForward, hb, hz, and_self, ite_true]
    exact ⟨h.1.congr he.symm, (integral_congr_ae he).trans (h.2.trans (ite_eq_left hb).symm)⟩
  · simp [spatialBornForward, hb]

end MatrixBMDrift.AppendixB
