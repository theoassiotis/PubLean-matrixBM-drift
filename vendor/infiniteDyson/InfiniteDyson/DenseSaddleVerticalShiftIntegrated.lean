module

public import InfiniteDyson.DenseSaddleVerticalShiftBounds

/-! Integrating the exact vertical-line movement over a measurable real
chart of the outer contour, for Assiotis–Li v1, (5.41)–(5.42).
All interchanges are justified by the stated actual joint integrability. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped BigOperators Topology
namespace InfiniteDyson

/-- Literal outer-chart amplitude, with the chart tangent included. -/
def denseVerticalChartIntegrand (a : ℕ → ℝ) (N : ℕ) (ε : Bool) (t x : ℝ)
    (Z g : ℝ → ℂ) (line : ℝ) (p : ℝ × ℝ) : ℂ :=
  g p.1 * denseVerticalSourceKernel a N ε t x (Z p.1) (denseVerticalLinePoint line p.2)

/-- Joint contour integral on a measurable outer-chart window. The
upward imaginary Jacobian is retained explicitly. -/
def denseVerticalChartIntegral (a : ℕ → ℝ) (N : ℕ) (ε : Bool) (t x : ℝ)
    (Z g : ℝ → ℂ) (S : Set ℝ) (line : ℝ) : ℂ :=
  Complex.I * ∫ p in S ×ˢ (univ : Set ℝ), denseVerticalChartIntegrand a N ε t x Z g line p

/-- The positively signed portion of the outer chart crossed by the
vertical line movement. The tangent carries its actual orientation. -/
def denseVerticalChartResidue (Z g : ℝ → ℂ) (S : Set ℝ) (u : ℝ) : ℂ :=
  ∫ r in S, g r * (if u < (Z r).re then (1 : ℂ) else 0)

private theorem dense_chart_product_measure (S : Set ℝ) :
    (volume : Measure (ℝ × ℝ)).restrict (S ×ˢ (univ : Set ℝ)) =
      (volume.restrict S).prod volume := by
  rw [Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict, Measure.restrict_univ]

/-- Fubini identifies the joint chart convention with the literal outer
integral of upward vertical-line integrals. -/
theorem denseVerticalChartIntegral_eq_iterated
    (a : ℕ → ℝ) (N : ℕ) (ε : Bool) (t x : ℝ) (Z g : ℝ → ℂ)
    (S : Set ℝ) (line : ℝ)
    (hf : IntegrableOn (denseVerticalChartIntegrand a N ε t x Z g line) (S ×ˢ (univ : Set ℝ))) :
    denseVerticalChartIntegral a N ε t x Z g S line =
      ∫ r in S, g r * denseVerticalLineIntegral (denseVerticalSourceKernel a N ε t x (Z r)) line := by
  change Integrable _ _ at hf
  rw [dense_chart_product_measure] at hf
  unfold denseVerticalChartIntegral
  rw [dense_chart_product_measure, integral_prod _ hf, ← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall (fun r => by
    unfold denseVerticalChartIntegrand denseVerticalLineIntegral
    dsimp only
    rw [integral_const_mul]
    ring)

/-- The iterated weighted vertical integral is itself integrable on the
outer chart; this follows from actual joint integrability. -/
theorem integrable_denseVerticalChart_outer
    (a : ℕ → ℝ) (N : ℕ) (ε : Bool) (t x : ℝ) (Z g : ℝ → ℂ)
    (S : Set ℝ) (line : ℝ)
    (hf : IntegrableOn (denseVerticalChartIntegrand a N ε t x Z g line) (S ×ˢ (univ : Set ℝ))) :
    IntegrableOn (fun r => g r * denseVerticalLineIntegral
      (denseVerticalSourceKernel a N ε t x (Z r)) line) S := by
  change Integrable _ _ at hf
  rw [dense_chart_product_measure] at hf
  apply (hf.integral_prod_left.const_mul Complex.I).congr
  exact Eventually.of_forall (fun r => by
    unfold denseVerticalChartIntegrand denseVerticalLineIntegral
    dsimp only
    rw [integral_const_mul]
    ring)

/-- The integrated fixed-pole identity over an arbitrary measurable
outer-chart window. In particular the crossed residue has actual
integrability, derived from the two joint contour integrals. -/
theorem denseVerticalChart_shift
    (a : ℕ → ℝ) (N : ℕ) (ε : Bool) {t : ℝ} (ht : 0 < t) (x : ℝ)
    (Z g : ℝ → ℂ) (S : Set ℝ) {u B : ℝ} (huB : u < B)
    (hsource : ∀ᵐ r : ℝ ∂volume.restrict S,
      denseSaddlePairedPolynomial a N (Z r) ≠ 0 ∧ (ε = true → Z r ≠ 0) ∧
        (Z r).re < B ∧ (Z r).re ≠ u)
    (hRight : IntegrableOn (denseVerticalChartIntegrand a N ε t x Z g B) (S ×ˢ (univ : Set ℝ)))
    (hLeft : IntegrableOn (denseVerticalChartIntegrand a N ε t x Z g u) (S ×ˢ (univ : Set ℝ))) :
    IntegrableOn (fun r => g r * (if u < (Z r).re then (1 : ℂ) else 0)) S ∧
      denseVerticalChartIntegral a N ε t x Z g S B =
        denseVerticalChartIntegral a N ε t x Z g S u +
          (((2 * Real.pi : ℝ) : ℂ) * Complex.I) * denseVerticalChartResidue Z g S u := by
  let R := fun r => g r * denseVerticalLineIntegral (denseVerticalSourceKernel a N ε t x (Z r)) B
  let L := fun r => g r * denseVerticalLineIntegral (denseVerticalSourceKernel a N ε t x (Z r)) u
  let D := fun r => g r * (if u < (Z r).re then (1 : ℂ) else 0)
  let k : ℂ := (((2 * Real.pi : ℝ) : ℂ) * Complex.I)
  have hR : IntegrableOn R S := integrable_denseVerticalChart_outer a N ε t x Z g S B hRight
  have hL : IntegrableOn L S := integrable_denseVerticalChart_outer a N ε t x Z g S u hLeft
  have he : (fun r => R r - L r) =ᵐ[volume.restrict S] (fun r => k * D r) := by
    filter_upwards [hsource] with r hr
    have hh := denseVerticalSourceKernel_shift a N ε ht x hr.1 hr.2.1 huB hr.2.2.1 hr.2.2.2
    dsimp only [R, L, D, k]
    linear_combination g r * hh
  have hk : k ≠ 0 := by
    dsimp only [k]
    simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat] using Complex.two_pi_I_ne_zero
  have hD : IntegrableOn D S :=
    (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hk) D).mp ((hR.sub hL).congr he)
  refine ⟨hD, ?_⟩
  have hi := integral_congr_ae he
  rw [integral_sub hR hL, integral_const_mul] at hi
  rw [denseVerticalChartIntegral_eq_iterated a N ε t x Z g S B hRight,
    denseVerticalChartIntegral_eq_iterated a N ε t x Z g S u hLeft]
  change (∫ r in S, R r) = (∫ r in S, L r) + k * ∫ r in S, D r
  linear_combination hi

/-- The same outer residue occurs for both origin choices, so their
difference has an integrated residue-free vertical-line movement. -/
theorem denseVerticalChart_origin_difference_shift
    (a : ℕ → ℝ) (N : ℕ) {t : ℝ} (ht : 0 < t) (x : ℝ)
    (Z g : ℝ → ℂ) (S : Set ℝ) {u B : ℝ} (huB : u < B)
    (hsource : ∀ᵐ r : ℝ ∂volume.restrict S,
      denseSaddlePairedPolynomial a N (Z r) ≠ 0 ∧ Z r ≠ 0 ∧
        (Z r).re < B ∧ (Z r).re ≠ u)
    (hRight : ∀ ε : Bool, IntegrableOn (denseVerticalChartIntegrand a N ε t x Z g B)
      (S ×ˢ (univ : Set ℝ)))
    (hLeft : ∀ ε : Bool, IntegrableOn (denseVerticalChartIntegrand a N ε t x Z g u)
      (S ×ˢ (univ : Set ℝ))) :
    denseVerticalChartIntegral a N true t x Z g S B - denseVerticalChartIntegral a N false t x Z g S B =
      denseVerticalChartIntegral a N true t x Z g S u - denseVerticalChartIntegral a N false t x Z g S u := by
  have hSource (ε : Bool) : ∀ᵐ r : ℝ ∂volume.restrict S,
      denseSaddlePairedPolynomial a N (Z r) ≠ 0 ∧ (ε = true → Z r ≠ 0) ∧
        (Z r).re < B ∧ (Z r).re ≠ u := by
    filter_upwards [hsource] with r hr
    exact ⟨hr.1, fun _ => hr.2.1, hr.2.2⟩
  have hTrue := (denseVerticalChart_shift a N true ht x Z g S huB (hSource true) (hRight true) (hLeft true)).2
  have hFalse := (denseVerticalChart_shift a N false ht x Z g S huB (hSource false) (hRight false) (hLeft false)).2
  rw [hTrue, hFalse]
  ring

end InfiniteDyson
