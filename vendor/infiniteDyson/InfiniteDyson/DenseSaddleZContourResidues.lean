module

public import InfiniteDyson.DenseSaddleZContourAlgebra

/-! Exact finite rational Gaussian residue formula on the source saddle
tail. The Gaussian is covered by the arbitrary entire numerator. -/

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped Topology Interval BigOperators
namespace InfiniteDyson

/-- The finite rational factor appearing in the source `z` contour. -/
def denseSaddleFiniteRationalIntegrand {ι : Type*} [Fintype ι]
    (a : ι → ℝ) (F : ℂ → ℂ) (w z : ℂ) : ℂ :=
  F z * ((w - z)⁻¹ * ∏ i, (w - (a i : ℂ)) / (z - (a i : ℂ)))

private theorem graph_ne_real {H : ℝ → ℝ} {U R a : ℝ}
    (hPos : ∀ u ∈ Ico U R, 0 < H u) (hRa : R ≠ a)
    {sign u : ℝ} (hsign : sign ≠ 0) (hu : u ∈ Icc U R) :
    denseSaddleGraphPoint H sign u ≠ (a : ℂ) := by
  intro he
  by_cases huR : u < R
  · have hh := congrArg Complex.im he
    have hne := mul_ne_zero hsign (hPos u ⟨hu.1, huR⟩).ne'
    exact hne (by simpa [denseSaddleGraphPoint] using hh)
  · have huEq : u = R := le_antisymm hu.2 (le_of_not_gt huR)
    have hh := congrArg Complex.re he
    exact hRa (by simpa [denseSaddleGraphPoint, huEq] using hh)

private theorem chord_ne_real {H : ℝ → ℝ} {U a r : ℝ} (hUa : U ≠ a) :
    finiteContourSegment (denseSaddleGraphPoint H 1 U) (denseSaddleGraphPoint H (-1) U) r ≠ (a : ℂ) := by
  intro he
  exact hUa (by simpa [finiteContourSegment, denseSaddleGraphPoint, Complex.mul_re]
    using congrArg Complex.re he)

/-- Exact positive-tail Cauchy step. All real poles between `U` and `R`
contribute once, all real poles outside contribute zero, and the Cauchy
pole `w` contributes zero because it lies strictly to the right. -/
theorem denseSaddleZContourIntegral_finite_rational_outside {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) (ha : Function.Injective a) {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    {H H' : ℝ → ℝ} {U R : ℝ} {w : ℂ} (hUR : U < R) (hw : w.re < U ∨ R < w.re)
    (hUa : ∀ i, a i ≠ U) (hRa : ∀ i, a i ≠ R)
    (hH : ContinuousOn H (Icc U R)) (hPos : ∀ u ∈ Ico U R, 0 < H u)
    (hZero : H R = 0) (hdH : ∀ u ∈ Ioo U R, HasDerivAt H (H' u) u)
    (hiH : IntervalIntegrable H' volume U R) :
    denseSaddleZContourIntegral (denseSaddleFiniteRationalIntegrand a F w) H H' U R =
      (2 * (Real.pi : ℂ) * Complex.I) *
        ∑ i, if U < a i ∧ a i < R then
          finiteLagrangeWeight Finset.univ (fun i => (a i : ℂ)) i w * F (a i : ℂ) else 0 := by
  let C : ι → ℂ := fun i => finiteLagrangeWeight Finset.univ (fun i => (a i : ℂ)) i w
  let f : ι → ℂ → ℂ := fun i z => (C i * F z) / (z - (a i : ℂ))
  let g : ℂ → ℂ := fun z => F z / (z - w)
  have hsign (sign : ℝ) (hs : sign ∈ ({-1, 1} : Finset ℝ)) : sign ≠ 0 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl <;> norm_num
  have hGraphA (i : ι) (sign : ℝ) (hs : sign ∈ ({-1, 1} : Finset ℝ))
      (u : ℝ) (hu : u ∈ Icc U R) : denseSaddleGraphPoint H sign u ≠ (a i : ℂ) :=
    graph_ne_real hPos (hRa i).symm (hsign sign hs) hu
  have hChordA (i : ι) (r : ℝ) (_ : r ∈ Icc (0 : ℝ) 1) :
      finiteContourSegment (denseSaddleGraphPoint H 1 U) (denseSaddleGraphPoint H (-1) U) r ≠ (a i : ℂ) :=
    chord_ne_real (hUa i).symm
  have hGraphW (sign : ℝ) (_ : sign ∈ ({-1, 1} : Finset ℝ))
      (u : ℝ) (hu : u ∈ Icc U R) : denseSaddleGraphPoint H sign u ≠ w := by
    intro he
    have hh : u = w.re := by simpa [denseSaddleGraphPoint] using congrArg Complex.re he
    rcases hw with hLeft | hRight
    · exact (not_le_of_gt hLeft) (hh ▸ hu.1)
    · exact (not_le_of_gt hRight) (hh ▸ hu.2)
  have hChordW (r : ℝ) (_ : r ∈ Icc (0 : ℝ) 1) :
      finiteContourSegment (denseSaddleGraphPoint H 1 U) (denseSaddleGraphPoint H (-1) U) r ≠ w := by
    intro he
    have hh : U = w.re := by
      simpa [finiteContourSegment, denseSaddleGraphPoint, Complex.mul_re] using congrArg Complex.re he
    rcases hw with hLeft | hRight
    · exact hLeft.ne hh.symm
    · exact (not_le_of_gt (hUR.trans hRight)) hh.ge
  have hfi (i : ι) : DenseSaddleZContourIntegrable (f i) H H' U R :=
    denseSaddleZContourIntegrable_cauchy ((hF.const_mul (C i)).continuous) hUR.le hH hiH
      (hGraphA i) (hChordA i)
  have hgi : DenseSaddleZContourIntegrable g H H' U R :=
    denseSaddleZContourIntegrable_cauchy hF.continuous hUR.le hH hiH hGraphW hChordW
  have hPF (z : ℂ) (hz : ∀ i, z ≠ (a i : ℂ)) (hzw : z ≠ w) :
      denseSaddleFiniteRationalIntegrand a F w z = (∑ i, f i z) - g z := by
    have he := finite_cauchy_partial_fractions (fun i => (a i : ℂ))
      (fun i j hij => ha (Complex.ofReal_injective hij)) z w hz hzw
    unfold denseSaddleFiniteRationalIntegrand
    rw [he, mul_sub, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [f, C]
    ring
  have hCong := denseSaddleZContourIntegral_congr (H' := H') hUR.le
    (f := denseSaddleFiniteRationalIntegrand a F w) (g := fun z => (∑ i, f i z) - g z)
    (fun sign hs u hu => hPF _ (fun i => hGraphA i sign hs u hu) (hGraphW sign hs u hu))
    (fun r hr => hPF _ (fun i => hChordA i r hr) (hChordW r hr))
  rw [hCong, denseSaddleZContourIntegral_sum_sub hfi hgi]
  have hgZero : denseSaddleZContourIntegral g H H' U R = 0 := by
    rcases hw with hLeft | hRight
    · exact denseSaddleZContourIntegral_cauchy_left hF hUR.le hLeft hH hZero hdH hiH
    · exact denseSaddleZContourIntegral_cauchy_right hF hUR.le hRight hH hZero hdH hiH
  rw [hgZero, sub_zero, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : U < a i ∧ a i < R
  · rw [if_pos hi]
    exact denseSaddleZContourIntegral_cauchy_inside (hF.const_mul (C i)) hi.1 hi.2
      hH hPos hZero hdH hiH
  · rw [if_neg hi, mul_zero]
    have hOutside : a i < U ∨ R < a i := by
      by_cases h₁ : a i < U
      · exact Or.inl h₁
      · right
        have h₂ : U < a i := lt_of_le_of_ne (le_of_not_gt h₁) (hUa i).symm
        exact lt_of_le_of_ne (le_of_not_gt (fun h => hi ⟨h₂, h⟩)) (hRa i).symm
    rcases hOutside with hLeft | hRight
    · exact denseSaddleZContourIntegral_cauchy_left (hF.const_mul (C i)) hUR.le
        (by simpa using hLeft) hH hZero hdH hiH
    · exact denseSaddleZContourIntegral_cauchy_right (hF.const_mul (C i)) hUR.le
        (by simpa using hRight) hH hZero hdH hiH

/-- Exact positive-tail Cauchy step. All real poles between `U` and `R`
contribute once, all real poles outside contribute zero, and the Cauchy
pole `w` contributes zero because it lies strictly to the right. -/
theorem denseSaddleZContourIntegral_finite_rational {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) (ha : Function.Injective a) {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    {H H' : ℝ → ℝ} {U R : ℝ} {w : ℂ} (hUR : U < R) (hw : R < w.re)
    (hUa : ∀ i, a i ≠ U) (hRa : ∀ i, a i ≠ R)
    (hH : ContinuousOn H (Icc U R)) (hPos : ∀ u ∈ Ico U R, 0 < H u)
    (hZero : H R = 0) (hdH : ∀ u ∈ Ioo U R, HasDerivAt H (H' u) u)
    (hiH : IntervalIntegrable H' volume U R) :
    denseSaddleZContourIntegral (denseSaddleFiniteRationalIntegrand a F w) H H' U R =
      (2 * (Real.pi : ℂ) * Complex.I) *
        ∑ i, if U < a i ∧ a i < R then
          finiteLagrangeWeight Finset.univ (fun i => (a i : ℂ)) i w * F (a i : ℂ) else 0 := by
  exact denseSaddleZContourIntegral_finite_rational_outside a ha hF hUR (Or.inr hw)
    hUa hRa hH hPos hZero hdH hiH

end InfiniteDyson
