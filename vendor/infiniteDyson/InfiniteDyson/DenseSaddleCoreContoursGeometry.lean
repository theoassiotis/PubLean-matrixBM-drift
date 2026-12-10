module

public import InfiniteDyson.DenseSaddleCoreContours

/-! Actual triangular core graph parameters and their fixed length bounds. -/

@[expose] public section
open Set MeasureTheory
open scoped Topology Interval
namespace InfiniteDyson
noncomputable section

/-- Fixed triangular height, closing at the right endpoint. -/
def denseCoreHeight (c δ r : ℝ) : ℝ := c+δ-r

def denseCoreGraph (c δ sign : ℝ) : ℝ → ℂ :=
  denseSaddleGraphPoint (denseCoreHeight c δ) sign

def denseCoreGraphTangent (sign : ℝ) : ℂ := 1-Complex.I*(sign:ℂ)

def denseCoreChord (c δ : ℝ) : ℝ → ℂ :=
  finiteContourSegment (denseCoreGraph c δ 1 (c-δ)) (denseCoreGraph c δ (-1) (c-δ))

def denseCoreChordTangent (δ : ℝ) : ℂ := -(4*δ:ℝ)*Complex.I

def denseCoreLoopTrace (c δ : ℝ) : Set ℂ :=
  (denseCoreGraph c δ 1 '' Icc (c-δ) (c+δ)) ∪
    (denseCoreGraph c δ (-1) '' Icc (c-δ) (c+δ)) ∪
    (denseCoreChord c δ '' Icc 0 1)

theorem continuous_denseCoreHeight (c δ : ℝ) : Continuous (denseCoreHeight c δ) := by
  unfold denseCoreHeight
  fun_prop

theorem hasDerivAt_denseCoreHeight (c δ r : ℝ) :
    HasDerivAt (denseCoreHeight c δ) (-1) r := by
  simpa only [denseCoreHeight, zero_sub, Pi.sub_apply, id_eq] using! (hasDerivAt_const r (c+δ)).sub (hasDerivAt_id r)

theorem continuous_denseCoreGraph (c δ sign : ℝ) : Continuous (denseCoreGraph c δ sign) := by
  unfold denseCoreGraph denseSaddleGraphPoint denseCoreHeight
  fun_prop

theorem hasDerivAt_denseCoreGraph (c δ sign r : ℝ) :
    HasDerivAt (denseCoreGraph c δ sign) (denseCoreGraphTangent sign) r := by
  simpa [denseCoreGraph, denseCoreGraphTangent, mul_neg, sub_eq_add_neg] using!
    hasDerivAt_denseSaddleGraphPoint (hasDerivAt_denseCoreHeight c δ r) sign

theorem denseCoreChord_formula (c δ r : ℝ) :
    denseCoreChord c δ r = ((c-δ:ℝ):ℂ)+Complex.I*((2*δ-4*δ*r:ℝ):ℂ) := by
  simp only [denseCoreChord, finiteContourSegment, denseCoreGraph, denseSaddleGraphPoint,
    denseCoreHeight]
  push_cast
  ring

theorem continuous_denseCoreChord (c δ : ℝ) : Continuous (denseCoreChord c δ) := by
  unfold denseCoreChord finiteContourSegment
  fun_prop

theorem hasDerivAt_denseCoreChord (c δ r : ℝ) :
    HasDerivAt (denseCoreChord c δ) (denseCoreChordTangent δ) r := by
  let A := denseCoreGraph c δ 1 (c-δ)
  let B := denseCoreGraph c δ (-1) (c-δ)
  change HasDerivAt (fun s : ℝ => A+(s:ℂ)*(B-A)) (denseCoreChordTangent δ) r
  have hd : HasDerivAt (fun s : ℝ => A+(s:ℂ)*(B-A)) (B-A) r := by
    simpa only [zero_add,one_mul,Complex.ofRealCLM_apply,Complex.ofReal_one,Pi.add_apply] using!
      (hasDerivAt_const r A).add (Complex.ofRealCLM.hasDerivAt.mul_const (B-A))
  convert hd using 1
  dsimp [A,B,denseCoreGraph,denseSaddleGraphPoint,denseCoreHeight,denseCoreChordTangent]
  push_cast
  ring

theorem isCompact_denseCoreLoopTrace (c δ : ℝ) : IsCompact (denseCoreLoopTrace c δ) := by
  exact ((isCompact_Icc.image (continuous_denseCoreGraph c δ 1)).union
    (isCompact_Icc.image (continuous_denseCoreGraph c δ (-1)))).union
    (isCompact_Icc.image (continuous_denseCoreChord c δ))

/-- The real points on the trace can only occur at the two interval endpoints. -/
theorem denseCoreLoopTrace_ne_real {c δ r : ℝ}
    (hLeft : c-δ ≠ r) (hRight : c+δ ≠ r) :
    ∀ z ∈ denseCoreLoopTrace c δ, z ≠ (r:ℂ) := by
  intro z hz heq
  rcases hz with (⟨u,hu,rfl⟩ | ⟨u,hu,rfl⟩) | ⟨s,hs,rfl⟩
  · have hr := congrArg Complex.re heq
    have hi := congrArg Complex.im heq
    simp only [denseCoreGraph, denseSaddleGraphPoint, denseCoreHeight, Complex.add_re,
      Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im, Complex.I_im,
      zero_mul, one_mul, sub_self, add_zero, Complex.add_im, Complex.mul_im,
      zero_add] at hr hi
    apply hRight
    linarith
  · have hr := congrArg Complex.re heq
    have hi := congrArg Complex.im heq
    simp [denseCoreGraph, denseSaddleGraphPoint, denseCoreHeight] at hr hi
    apply hRight
    linarith
  · have hr := congrArg Complex.re heq
    rw [denseCoreChord_formula] at hr
    simp at hr
    exact hLeft hr

theorem norm_denseCoreGraphTangent_le {sign : ℝ} (hs : |sign| ≤ 1) :
    ‖denseCoreGraphTangent sign‖ ≤ 2 := by
  calc
    _ ≤ ‖(1:ℂ)‖+‖Complex.I*(sign:ℂ)‖ := norm_sub_le _ _
    _ ≤ 2 := by simp only [norm_one,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]; linarith

theorem norm_denseCoreChordTangent {δ : ℝ} (hδ : 0 ≤ δ) :
    ‖denseCoreChordTangent δ‖ = 4*δ := by
  simp [denseCoreChordTangent, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hδ]

/-- The sum of the two graph lengths and closing-chord length is at most
`12δ`, independently of the center. Tangents are literal derivatives. -/
theorem denseCoreLoop_length_le {c δ : ℝ} (hδ : 0 ≤ δ) :
    (∫ r in (c-δ)..(c+δ), ‖denseCoreGraphTangent 1‖) +
      (∫ r in (c-δ)..(c+δ), ‖denseCoreGraphTangent (-1)‖) +
      (∫ r in (0:ℝ)..1, ‖denseCoreChordTangent δ‖) ≤ 12*δ := by
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  have h₁ := norm_denseCoreGraphTangent_le (sign := 1) (by norm_num)
  have h₂ := norm_denseCoreGraphTangent_le (sign := -1) (by norm_num)
  rw [norm_denseCoreChordTangent hδ]
  nlinarith

/-- The triangular graph satisfies the existing positive-orientation
Cauchy theorem with the center strictly inside the loop. -/
theorem denseCoreLoop_cauchy_center {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (c : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    denseSaddleZContourIntegral (fun z => F z/(z-(c:ℂ)))
      (denseCoreHeight c δ) (fun _ => -1) (c-δ) (c+δ) =
      (2*(Real.pi:ℂ)*Complex.I)*F (c:ℂ) := by
  apply denseSaddleZContourIntegral_cauchy_inside hF (by linarith) (by linarith)
    (continuous_denseCoreHeight c δ).continuousOn
    (fun r hr => by dsimp [denseCoreHeight]; linarith [hr.2])
    (by simp [denseCoreHeight]) (fun r _ => hasDerivAt_denseCoreHeight c δ r)
    intervalIntegrable_const

end
end InfiniteDyson
