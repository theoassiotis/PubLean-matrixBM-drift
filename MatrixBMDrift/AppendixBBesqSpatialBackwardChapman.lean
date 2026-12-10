module

public import MatrixBMDrift.AppendixBBesqSpatialChapman
public import MatrixBMDrift.AppendixBBesqSpatialPropagation

/-! # Signed backward Chapman propagation on the positive spatial carrier

The single absolute terminal convolution controls the genuine two-variable
product. Fubini then composes the backward action on an arbitrary signed
measurable terminal function; no intermediate terminal moment is assumed.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory

namespace MatrixBMDrift.AppendixB

private theorem spatialChain_nonneg_for_backward (w : ℕ → ℝ → ℝ)
    (s k : ℕ) (x y : ℝ) : 0 ≤ spatialChain w s k x y := by
  unfold spatialChain
  split_ifs
  · exact ENNReal.toReal_nonneg
  · exact le_rfl

/-- The actual signed backward Chapman identity, with both the two-variable
product and the outer backward integrand genuinely integrable. A single
absolute terminal pairing is the only global integrability hypothesis. -/
theorem spatialChain_backward_chapman
    (w : ℕ → ℝ → ℝ) (hm : ∀ i, Measurable (w i))
    (hw : ∀ i, ContinuousOn (w i) (Ioi (0:ℝ))) (s k l : ℕ)
    {x : ℝ} (hx : 0 < x) (g : ℝ → ℝ) (hg : Measurable g)
    (hterminal : Integrable
      (fun y => spatialChain w s (k+l+1) x y * |g y|) besqSpatialVolume) :
    Integrable (fun p : ℝ × ℝ =>
      spatialChain w s k x p.1 * spatialChain w (s+k+1) l p.1 p.2 * g p.2)
      (besqSpatialVolume.prod besqSpatialVolume) ∧
    Integrable (fun z => spatialChain w s k x z *
      (∫ y, spatialChain w (s+k+1) l z y * g y ∂besqSpatialVolume))
      besqSpatialVolume ∧
    (∫ z, spatialChain w s k x z *
      (∫ y, spatialChain w (s+k+1) l z y * g y ∂besqSpatialVolume)
      ∂besqSpatialVolume) =
      ∫ y, spatialChain w s (k+l+1) x y * g y ∂besqSpatialVolume := by
  have hcol (y : ℝ) :
      Integrable (fun z => spatialChain w s k x z * spatialChain w (s+k+1) l z y)
        besqSpatialVolume ∧
      (∫ z, spatialChain w s k x z * spatialChain w (s+k+1) l z y
        ∂besqSpatialVolume) = spatialChain w s (k+l+1) x y := by
    by_cases hy : 0 < y
    · exact spatialChain_chapman w hm hw s k l hx hy
    · simp [spatialChain, hy]
  have hterminal' : Integrable (fun y =>
      (∫ z, spatialChain w s k x z * spatialChain w (s+k+1) l z y
        ∂besqSpatialVolume) * |g y|) besqSpatialVolume := by
    simpa only [(hcol _).2] using hterminal
  have H := nonnegativeForward_absoluteTerminal besqSpatialVolume besqSpatialVolume
    (spatialChain w (s+k+1) l) (spatialChain w s k x) g
    (measurable_uncurry_spatialChain w hm (s+k+1) l)
    ((measurable_uncurry_spatialChain w hm s k).comp
      (measurable_const.prodMk measurable_id)) hg
    (fun y => Filter.Eventually.of_forall
      (fun z => spatialChain_nonneg_for_backward w (s+k+1) l z y))
    (Filter.Eventually.of_forall (fun z => spatialChain_nonneg_for_backward w s k x z))
    (fun y => (hcol y).1) hterminal'
  refine ⟨H.1, H.2.1, H.2.2.trans ?_⟩
  simp only [(hcol _).2]

/-- Absolute L1 of the full physical two-step terminal product. This is
explicitly the absolute product, not an assumption about formal kernels. -/
theorem spatialChain_backward_chapman_absolute_integrable
    (w : ℕ → ℝ → ℝ) (hm : ∀ i, Measurable (w i))
    (hw : ∀ i, ContinuousOn (w i) (Ioi (0:ℝ))) (s k l : ℕ)
    {x : ℝ} (hx : 0 < x) (g : ℝ → ℝ) (hg : Measurable g)
    (hterminal : Integrable
      (fun y => spatialChain w s (k+l+1) x y * |g y|) besqSpatialVolume) :
    Integrable (fun p : ℝ × ℝ =>
      |spatialChain w s k x p.1 * spatialChain w (s+k+1) l p.1 p.2 * g p.2|)
      (besqSpatialVolume.prod besqSpatialVolume) :=
  (spatialChain_backward_chapman w hm hw s k l hx g hg hterminal).1.abs

/-- Applying the same receiver to the absolute terminal function gives the
exact finite total absolute mass through the intermediate spatial level. -/
theorem spatialChain_backward_chapman_absolute
    (w : ℕ → ℝ → ℝ) (hm : ∀ i, Measurable (w i))
    (hw : ∀ i, ContinuousOn (w i) (Ioi (0:ℝ))) (s k l : ℕ)
    {x : ℝ} (hx : 0 < x) (g : ℝ → ℝ) (hg : Measurable g)
    (hterminal : Integrable
      (fun y => spatialChain w s (k+l+1) x y * |g y|) besqSpatialVolume) :
    Integrable (fun z => spatialChain w s k x z *
      (∫ y, spatialChain w (s+k+1) l z y * |g y| ∂besqSpatialVolume))
      besqSpatialVolume ∧
    (∫ z, spatialChain w s k x z *
      (∫ y, spatialChain w (s+k+1) l z y * |g y| ∂besqSpatialVolume)
      ∂besqSpatialVolume) =
      ∫ y, spatialChain w s (k+l+1) x y * |g y| ∂besqSpatialVolume := by
  apply (spatialChain_backward_chapman w hm hw s k l hx (fun y => |g y|)
    (by simpa only [Real.norm_eq_abs] using hg.norm) ?_).2
  simpa only [abs_abs] using hterminal

end MatrixBMDrift.AppendixB
