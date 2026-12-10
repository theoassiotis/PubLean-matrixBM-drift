module

public import InfiniteDyson.DenseSaddleCurve
public import Mathlib.Analysis.Calculus.ImplicitFunction.Bivariate

/-! The scalar implicit-function step in Assiotis–Li v1 Lemma 5.7.
Every locally positive solution of the finite saddle equation is
differentiable; differentiability is not an extra saddle hypothesis. -/

@[expose] public section
noncomputable section
open Set Filter
open scoped BigOperators Topology Classical
namespace InfiniteDyson

variable {ι : Type*}

theorem strictAntiOn_finiteDenseSaddleSum {S : Finset ι} (hS : S.Nonempty)
    (a : ι → ℝ) (u : ℝ) : StrictAntiOn (finiteDenseSaddleSum S a u) (Ioi 0) := by
  intro v hv w hw hvw
  change 0 < v at hv
  change 0 < w at hw
  apply Finset.sum_lt_sum_of_nonempty hS
  intro j _
  exact (inv_lt_inv₀ (finiteDenseSaddleDenom_pos a u hw j)
    (finiteDenseSaddleDenom_pos a u hv j)).mpr (by
      unfold finiteDenseSaddleDenom
      nlinarith [hv, hw])

theorem hasDerivAt_finiteDenseSaddleSum_height (S : Finset ι) (a : ι → ℝ)
    (u : ℝ) {v : ℝ} (hv : 0 < v) :
    HasDerivAt (finiteDenseSaddleSum S a u) (-2 * v * finiteDenseSaddleA S a u v) v := by
  have hterm (j : ι) : HasDerivAt (fun y : ℝ => (finiteDenseSaddleDenom a u y j)⁻¹)
      (-2 * v * (finiteDenseSaddleDenom a u v j)⁻¹ ^ 2) v := by
    have hd := ((hasDerivAt_const v ((u - a j) ^ 2)).add ((hasDerivAt_id v).pow 2)).inv
      (finiteDenseSaddleDenom_pos a u hv j).ne'
    convert hd using 1 <;> (try ext y) <;> simp [finiteDenseSaddleDenom] <;> ring
  have hh := HasDerivAt.sum (fun j (_ : j ∈ S) => hterm j)
  have hfun : (∑ j ∈ S, fun y : ℝ => (finiteDenseSaddleDenom a u y j)⁻¹) =
      finiteDenseSaddleSum S a u := by
    funext y
    exact Finset.sum_apply y S _
  rw [hfun] at hh
  convert hh using 1
  simp only [finiteDenseSaddleA, Finset.mul_sum]

private theorem continuousAt_finiteDenseSaddleA (S : Finset ι) (a : ι → ℝ)
    (u : ℝ) {v : ℝ} (hv : 0 < v) :
    ContinuousAt (fun p : ℝ × ℝ => finiteDenseSaddleA S a p.1 p.2) (u, v) := by
  unfold finiteDenseSaddleA
  apply tendsto_finsetSum
  intro j _
  apply ContinuousAt.pow
  apply ContinuousAt.inv₀
  · unfold finiteDenseSaddleDenom
    fun_prop
  · exact (finiteDenseSaddleDenom_pos a u hv j).ne'

private theorem continuousAt_finiteDenseSaddleB (S : Finset ι) (a : ι → ℝ)
    (u : ℝ) {v : ℝ} (hv : 0 < v) :
    ContinuousAt (fun p : ℝ × ℝ => finiteDenseSaddleB S a p.1 p.2) (u, v) := by
  unfold finiteDenseSaddleB
  apply tendsto_finsetSum
  intro j _
  apply ContinuousAt.mul
  · fun_prop
  · apply ContinuousAt.pow
    apply ContinuousAt.inv₀
    · unfold finiteDenseSaddleDenom
      fun_prop
    · exact (finiteDenseSaddleDenom_pos a u hv j).ne'

private theorem isInvertible_real_toSpanSingleton {r : ℝ} (hr : r ≠ 0) :
    (ContinuousLinearMap.toSpanSingleton ℝ r).IsInvertible := by
  apply ContinuousLinearMap.IsInvertible.of_inverse
    (g := ContinuousLinearMap.toSpanSingleton ℝ r⁻¹)
  · ext x
    simp [smul_eq_mul, hr]
  · ext x
    simp [smul_eq_mul, hr]

/-- Local existence of a differentiable, positive saddle height at any
positive solution of the finite saddle equation. -/
theorem exists_differentiable_finiteDenseSaddleCurve {S : Finset ι} (hS : S.Nonempty)
    (a : ι → ℝ) {u v t : ℝ} (hv : 0 < v)
    (hEq : t * finiteDenseSaddleSum S a u v = 1) :
    ∃ ψ : ℝ → ℝ, ψ u = v ∧ DifferentiableAt ℝ ψ u ∧
      (∀ᶠ x in 𝓝 u, 0 < ψ x ∧ t * finiteDenseSaddleSum S a x (ψ x) = 1) := by
  let f₁ := fun x y => ContinuousLinearMap.toSpanSingleton ℝ (-2 * finiteDenseSaddleB S a x y)
  let f₂ := fun x y => ContinuousLinearMap.toSpanSingleton ℝ (-2 * y * finiteDenseSaddleA S a x y)
  have hPos : ∀ᶠ p : ℝ × ℝ in 𝓝 (u, v), 0 < p.2 :=
    (continuous_snd.continuousAt.tendsto).eventually (Ioi_mem_nhds hv)
  have h₁ : ∀ᶠ p : ℝ × ℝ in 𝓝 (u, v),
      HasFDerivAt (fun x => finiteDenseSaddleSum S a x p.2) (f₁ p.1 p.2) p.1 := by
    filter_upwards [hPos] with p hp
    have hh := hasDerivAt_finiteDenseSaddleSum (S := S) a (hasDerivAt_const p.1 p.2) hp
    simp only [mul_zero, zero_mul, add_zero] at hh
    exact hh.hasFDerivAt
  have h₂ : ∀ᶠ p : ℝ × ℝ in 𝓝 (u, v),
      HasFDerivAt (finiteDenseSaddleSum S a p.1) (f₂ p.1 p.2) p.2 := by
    filter_upwards [hPos] with p hp
    exact (hasDerivAt_finiteDenseSaddleSum_height S a p.1 hp).hasFDerivAt
  have hf₁ : ContinuousAt (fun p : ℝ × ℝ => f₁ p.1 p.2) (u, v) := by
    have hB := (continuousAt_finiteDenseSaddleB S a u hv).const_mul (-2)
    have he (r : ℝ) : ContinuousLinearMap.toSpanSingleton ℝ r = r • ContinuousLinearMap.id ℝ ℝ := by
      ext x
      simp [smul_eq_mul, mul_comm]
    simp_rw [f₁, he]
    exact hB.smul continuousAt_const
  have hf₂ : ContinuousAt (fun p : ℝ × ℝ => f₂ p.1 p.2) (u, v) := by
    have hA := continuousAt_finiteDenseSaddleA S a u hv
    have hC : ContinuousAt (fun p : ℝ × ℝ => -2 * p.2 * finiteDenseSaddleA S a p.1 p.2) (u,v) :=
      ((continuous_snd.continuousAt.const_mul (-2)).mul hA)
    have he (r : ℝ) : ContinuousLinearMap.toSpanSingleton ℝ r = r • ContinuousLinearMap.id ℝ ℝ := by
      ext x
      simp [smul_eq_mul, mul_comm]
    simp_rw [f₂, he]
    exact hC.smul continuousAt_const
  have hInv : (f₂ u v).IsInvertible :=
    isInvertible_real_toSpanSingleton (by
      have hA := finiteDenseSaddleA_pos hS a u hv
      exact mul_ne_zero (mul_ne_zero (by norm_num) hv.ne') hA.ne')
  let ψ := implicitFunctionOfBivariate h₁ h₂ hf₁ hf₂ hInv
  have hψ := tendsto_implicitFunctionOfBivariate h₁ h₂ hf₁ hf₂ hInv
  have hdψ := (hasStrictFDerivAt_implicitFunctionOfBivariate h₁ h₂ hf₁ hf₂ hInv).hasFDerivAt.differentiableAt
  have hψu : ψ u = v := by
    exact tendsto_nhds_unique hdψ.continuousAt.tendsto hψ
  refine ⟨ψ, hψu, hdψ, ?_⟩
  filter_upwards [hψ.eventually (Ioi_mem_nhds hv),
    eventually_apply_implicitFunctionOfBivariate h₁ h₂ hf₁ hf₂ hInv] with x hx heq
  exact ⟨hx, by rw [heq]; exact hEq⟩

/-- Any locally positive solution is differentiable, by uniqueness of
the positive finite resolvent solution and the scalar implicit theorem. -/
theorem differentiableAt_finiteDenseSaddleCurve {S : Finset ι} (hS : S.Nonempty)
    (a : ι → ℝ) {v : ℝ → ℝ} {u t : ℝ} (ht : 0 < t)
    (hPos : ∀ᶠ x in 𝓝 u, 0 < v x)
    (hEq : ∀ᶠ x in 𝓝 u, t * finiteDenseSaddleSum S a x (v x) = 1) :
    DifferentiableAt ℝ v u := by
  obtain ⟨ψ, hψu, hdψ, hψ⟩ := exists_differentiable_finiteDenseSaddleCurve hS a
    hPos.self_of_nhds hEq.self_of_nhds
  apply hdψ.congr_of_eventuallyEq
  filter_upwards [hPos, hEq, hψ] with x hx heq hψx
  apply (strictAntiOn_finiteDenseSaddleSum hS a x).injOn (show v x ∈ Ioi 0 from hx) hψx.1
  exact mul_left_cancel₀ ht.ne' (heq.trans hψx.2.symm)


/-- The positive solution of the finite saddle equation when one exists,
and zero outside its positive-height domain. -/
def finiteDenseSaddleHeight (S : Finset ι) (a : ι → ℝ) (t u : ℝ) : ℝ :=
  if h : ∃ v : ℝ, 0 < v ∧ t * finiteDenseSaddleSum S a u v = 1 then
    Classical.choose h else 0

theorem finiteDenseSaddleHeight_spec_of_exists (S : Finset ι) (a : ι → ℝ) (t u : ℝ)
    (h : ∃ v : ℝ, 0 < v ∧ t * finiteDenseSaddleSum S a u v = 1) :
    0 < finiteDenseSaddleHeight S a t u ∧
      t * finiteDenseSaddleSum S a u (finiteDenseSaddleHeight S a t u) = 1 := by
  rw [finiteDenseSaddleHeight, dite_eq_left h]
  exact Classical.choose_spec h

theorem finiteDenseSaddleHeight_spec (S : Finset ι) (a : ι → ℝ) (t u : ℝ)
    (hv : 0 < finiteDenseSaddleHeight S a t u) :
    t * finiteDenseSaddleSum S a u (finiteDenseSaddleHeight S a t u) = 1 := by
  by_cases he : ∃ v : ℝ, 0 < v ∧ t * finiteDenseSaddleSum S a u v = 1
  · exact (finiteDenseSaddleHeight_spec_of_exists S a t u he).2
  · simp [finiteDenseSaddleHeight, he] at hv

theorem finiteDenseSaddleHeight_eq_of_positive_solution {S : Finset ι} (hS : S.Nonempty)
    (a : ι → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hEq : t * finiteDenseSaddleSum S a u v = 1) :
    finiteDenseSaddleHeight S a t u = v := by
  have hs := finiteDenseSaddleHeight_spec_of_exists S a t u ⟨v, hv, hEq⟩
  apply (strictAntiOn_finiteDenseSaddleSum hS a u).injOn hs.1 hv
  exact mul_left_cancel₀ ht.ne' (hs.2.trans hEq.symm)

/-- The scalar implicit theorem makes the positive-height domain open
for the canonical chosen height. -/
theorem eventually_finiteDenseSaddleHeight_pos_and_eq {S : Finset ι} (hS : S.Nonempty)
    (a : ι → ℝ) {t u : ℝ} (ht : 0 < t) (hv : 0 < finiteDenseSaddleHeight S a t u) :
    ∀ᶠ x in 𝓝 u, 0 < finiteDenseSaddleHeight S a t x ∧
      t * finiteDenseSaddleSum S a x (finiteDenseSaddleHeight S a t x) = 1 := by
  obtain ⟨ψ, _, _, hψ⟩ := exists_differentiable_finiteDenseSaddleCurve hS a hv
    (finiteDenseSaddleHeight_spec S a t u hv)
  filter_upwards [hψ] with x hx
  have heq := finiteDenseSaddleHeight_eq_of_positive_solution hS a ht hx.1 hx.2
  rw [heq]
  exact hx

/-- The actual chosen finite height is differentiable at every point
where its value is positive. -/
theorem differentiableAt_finiteDenseSaddleHeight {S : Finset ι} (hS : S.Nonempty)
    (a : ι → ℝ) {t u : ℝ} (ht : 0 < t) (hv : 0 < finiteDenseSaddleHeight S a t u) :
    DifferentiableAt ℝ (finiteDenseSaddleHeight S a t) u := by
  have he := eventually_finiteDenseSaddleHeight_pos_and_eq hS a ht hv
  exact differentiableAt_finiteDenseSaddleCurve hS a ht (he.mono fun _ hx => hx.1) (he.mono fun _ hx => hx.2)

/-- Both exact derivatives in (5.16) for the actual chosen height. -/
theorem finiteDenseSaddleHeight_derivatives {S : Finset ι} (hS : S.Nonempty)
    (a : ι → ℝ) {t u : ℝ} (ht : 0 < t) (hv : 0 < finiteDenseSaddleHeight S a t u) :
    let v := finiteDenseSaddleHeight S a t u
    HasDerivAt (finiteDenseSaddleHeight S a t)
      (-finiteDenseSaddleB S a u v / (v * finiteDenseSaddleA S a u v)) u ∧
    HasDerivAt (finiteDenseSaddleMap S a t (finiteDenseSaddleHeight S a t))
      (2 * t * (v ^ 2 * finiteDenseSaddleA S a u v +
        finiteDenseSaddleB S a u v ^ 2 / finiteDenseSaddleA S a u v)) u := by
  apply finiteDenseSaddleCurve_derivatives hS a ht
    (differentiableAt_finiteDenseSaddleHeight hS a ht hv) hv
  exact (eventually_finiteDenseSaddleHeight_pos_and_eq hS a ht hv).mono fun _ hx => hx.2

/-- Strict positivity and the upper bound two in (5.17), at every
positive point of the actual finite saddle curve. -/
theorem finiteDenseSaddleHeight_map_deriv_bounds {S : Finset ι} (hS : S.Nonempty)
    (a : ι → ℝ) {t u : ℝ} (ht : 0 < t) (hv : 0 < finiteDenseSaddleHeight S a t u) :
    0 < deriv (finiteDenseSaddleMap S a t (finiteDenseSaddleHeight S a t)) u ∧
      deriv (finiteDenseSaddleMap S a t (finiteDenseSaddleHeight S a t)) u ≤ 2 := by
  apply finiteDenseSaddleMap_deriv_bounds hS a ht
    (differentiableAt_finiteDenseSaddleHeight hS a ht hv) hv
  exact (eventually_finiteDenseSaddleHeight_pos_and_eq hS a ht hv).mono fun _ hx => hx.2


/-- The real saddle map is strictly increasing on every convex interval
of positive saddle heights, as required by Lemma 5.9. -/
theorem finiteDenseSaddleHeight_map_strictMonoOn {S : Finset ι} (hS : S.Nonempty)
    (a : ι → ℝ) {t : ℝ} (ht : 0 < t) {D : Set ℝ} (hD : Convex ℝ D)
    (hPos : ∀ u ∈ D, 0 < finiteDenseSaddleHeight S a t u) :
    StrictMonoOn (finiteDenseSaddleMap S a t (finiteDenseSaddleHeight S a t)) D := by
  apply strictMonoOn_of_deriv_pos hD
  · intro u hu
    exact (finiteDenseSaddleHeight_derivatives hS a ht (hPos u hu)).2.continuousAt.continuousWithinAt
  · intro u hu
    exact (finiteDenseSaddleHeight_map_deriv_bounds hS a ht (hPos u (interior_subset hu))).1

/-- The upper derivative bound gives the source's universal Lipschitz
constant two on any convex interval of positive saddle heights. -/
theorem finiteDenseSaddleHeight_map_lipschitzOnWith {S : Finset ι} (hS : S.Nonempty)
    (a : ι → ℝ) {t : ℝ} (ht : 0 < t) {D : Set ℝ} (hD : Convex ℝ D)
    (hPos : ∀ u ∈ D, 0 < finiteDenseSaddleHeight S a t u) :
    LipschitzOnWith 2 (finiteDenseSaddleMap S a t (finiteDenseSaddleHeight S a t)) D := by
  apply hD.lipschitzOnWith_of_nnnorm_hasDerivWithin_le
    (f' := fun u => deriv (finiteDenseSaddleMap S a t (finiteDenseSaddleHeight S a t)) u)
  · intro u hu
    exact (finiteDenseSaddleHeight_derivatives hS a ht (hPos u hu)).2.differentiableAt.hasDerivAt.hasDerivWithinAt
  · intro u hu
    have hb := finiteDenseSaddleHeight_map_deriv_bounds hS a ht (hPos u hu)
    change ‖deriv (finiteDenseSaddleMap S a t (finiteDenseSaddleHeight S a t)) u‖ ≤ (2 : ℝ)
    rw [Real.norm_eq_abs, abs_of_pos hb.1]
    exact hb.2

end InfiniteDyson
