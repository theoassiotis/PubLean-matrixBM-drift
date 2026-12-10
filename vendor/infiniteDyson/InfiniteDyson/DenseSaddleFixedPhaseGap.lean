module

public import InfiniteDyson.DenseSaddleFixedPhaseCompact
public import InfiniteDyson.DenseSaddleFixedPhaseSaddle
public import InfiniteDyson.DenseSaddleVerticalPhaseGraph

/-! The fixed-carrier phase gap, for the literal normalized finite phase. -/

@[expose] public section
open Set Filter MeasureTheory
open scoped Topology BigOperators
namespace InfiniteDyson
noncomputable section

theorem denseSaddleQuadraticPhase_re (t x : ℝ) (z : ℂ) :
    (denseSaddleQuadraticPhase t x z).re = ((z.re-x)^2-z.im^2)/(2*t) := by
  unfold denseSaddleQuadraticPhase
  rw [show (2:ℂ)*(t:ℂ)=((2*t:ℝ):ℂ) by push_cast; rfl,Complex.div_ofReal_re]
  simp [pow_two,Complex.mul_re,Complex.mul_im]

/-- A fixed bounded carrier with a uniform positive product lower bound
has a quadratic real phase lower bound, uniformly in the row. -/
theorem denseSaddleRealPhase_fixed_lower
    (a : ℕ → ℝ) {t M d : ℝ} (ht : 0 < t) (hM : 0 ≤ M) (hd : 0 < d)
    (N : ℕ) (x : ℝ) (z : ℂ) (hz : ‖z‖ ≤ M)
    (hQ : d ≤ ‖denseSaddlePairedPolynomial a N z‖) :
    x^2/(4*t)-M^2/(2*t)+Real.log d ≤ denseSaddleRealPhase a N t x z := by
  have hlog := Real.log_le_log hd hQ
  have hnorm : z.re^2+z.im^2 ≤ M^2 := by
    have hh := pow_le_pow_left₀ (norm_nonneg z) hz 2
    simpa only [Complex.sq_norm,Complex.normSq_apply,← sq] using hh
  have hquad : x^2/(4*t)-M^2/(2*t) ≤ ((z.re-x)^2-z.im^2)/(2*t) := by
    apply (le_div_iff₀ (by positivity : 0 < 2*t)).mpr
    field_simp
    nlinarith [sq_nonneg (x-2*z.re)]
  unfold denseSaddleRealPhase
  rw [denseSaddleQuadraticPhase_re]
  exact add_le_add hquad hlog

/-- Compact convergence and genuine root avoidance discharge every
fixed-carrier product lower bound in the preceding estimate. -/
theorem exists_denseSaddleRealPhase_fixed_lower
    {a : ℕ → ℝ} (hs : Summable (fun j : ℕ => (a (j+1))⁻¹^2))
    {K : Set ℂ} (hK : IsCompact K)
    (hroot : ∀ z ∈ K, ∀ j : ℕ, 1-z^2/(a (j+1):ℂ)^2 ≠ 0)
    {t : ℝ} (ht : 0 < t) :
    ∃ A : ℝ, ∀ N x z, z ∈ K → x^2/(4*t)-A ≤ denseSaddleRealPhase a N t x z := by
  obtain ⟨d,hd,hQ⟩ := exists_denseSaddlePairedPolynomial_compact_lower hs hK hroot
  obtain ⟨R,hR⟩ := hK.isBounded.subset_closedBall (0:ℂ)
  let M := max R 0
  refine ⟨M^2/(2*t)-Real.log d, fun N x z hz => ?_⟩
  have hb : ‖z‖ ≤ M := (by simpa only [Metric.mem_closedBall,dist_zero_right] using hR hz : ‖z‖ ≤ R).trans
    (le_max_left _ _)
  have hh := denseSaddleRealPhase_fixed_lower a ht (le_max_right R 0) hd N x z hb (hQ N z hz)
  linarith


/-- The genuine normalized finite phase has the source fixed-carrier gap,
uniformly in the finite index, once the checked sublinear displacement and
saddle-position comparisons are inserted. -/
theorem exists_denseSaddleRealPhase_fixed_carrier_gap
    {a : ℕ → ℝ} (hs : Summable (fun j : ℕ => (a (j+1))⁻¹^2))
    {K : Set ℂ} (hK : IsCompact K)
    (hroot : ∀ z ∈ K, ∀ j : ℕ, 1-z^2/(a (j+1):ℂ)^2 ≠ 0)
    {t q M : ℝ} (ht : 0 < t) (hq : q < 2) (hM : 0 < M) :
    ∃ R : ℝ, 0 < R ∧ ∀ N u v x z,
      R ≤ x → x/2 ≤ u → u ≤ 2*x → 0 ≤ v → v ≤ u →
      |x-u| ≤ M*u^(q-1)*Real.log (2+u) → z ∈ K →
      x^2/(16*t) ≤ denseSaddleRealPhase a N t x z-denseSaddleVerticalPhase a N t u x v := by
  obtain ⟨A,hA⟩ := exists_denseSaddleRealPhase_fixed_lower hs hK hroot ht
  obtain ⟨R₀,C,hR₀,hC,hS⟩ := exists_denseSaddleVerticalPhase_subquadratic_bound hs
    ht hq hM (show 0 < 1/(8*t) by positivity)
  let R := max (2*R₀) (max 1 (16*t*(|A|+C)+1))
  refine ⟨R,lt_of_lt_of_le (by positivity : 0 < 2*R₀) (le_max_left _ _),?_⟩
  intro N u v x z hx hlu hhu hv hvu hdisp hz
  have hxR₀ : 2*R₀ ≤ x := (le_max_left _ _).trans hx
  have hx1 : 1 ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hx)
  have hxA : 16*t*(|A|+C)+1 ≤ x := (le_max_right _ _).trans ((le_max_right _ _).trans hx)
  have hsl := hS N u v x (by linarith) hv hvu hhu hdisp
  have hfl := hA N x z hz
  have hg : 16*t*(A+C) ≤ x^2 := by
    have hp : 0 ≤ 16*t*(|A|-A) := mul_nonneg (by positivity) (sub_nonneg.mpr (le_abs_self A))
    nlinarith [sq_nonneg (x-1)]
  have ht16 : 0 < 16*t := by positivity
  have hgap : x^2/(16*t) ≤ x^2/(4*t)-A-(C+(1/(8*t))*x^2) := by
    have hh : A+C ≤ x^2/(16*t) := (le_div_iff₀ ht16).mpr (by nlinarith only [hg])
    have he : x^2/(4*t) = 4*(x^2/(16*t)) := by field_simp; ring
    have he2 : (1/(8*t))*x^2 = 2*(x^2/(16*t)) := by field_simp; ring
    rw [he,he2]
    linarith
  linarith

end
end InfiniteDyson
