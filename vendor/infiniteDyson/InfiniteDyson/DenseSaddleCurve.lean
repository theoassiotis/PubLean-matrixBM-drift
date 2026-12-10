module

public import InfiniteDyson.DenseSaddleTruncations
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Finite saddle-curve identities (5.16) and the upper bound (5.17),
Assiotis–Li, arXiv:2609.26386v1, Lemma 5.7. Roots are indexed by an
arbitrary finite set, so repeated roots and paired truncations are covered. -/

@[expose] public section
noncomputable section
open Set Filter
open scoped BigOperators Topology
namespace InfiniteDyson

variable {ι : Type*}

def finiteDenseSaddleDenom (a : ι → ℝ) (u v : ℝ) (j : ι) : ℝ :=
  (u - a j) ^ 2 + v ^ 2

def finiteDenseSaddleSum (S : Finset ι) (a : ι → ℝ) (u v : ℝ) : ℝ :=
  ∑ j ∈ S, (finiteDenseSaddleDenom a u v j)⁻¹

def finiteDenseSaddleA (S : Finset ι) (a : ι → ℝ) (u v : ℝ) : ℝ :=
  ∑ j ∈ S, (finiteDenseSaddleDenom a u v j)⁻¹ ^ 2

def finiteDenseSaddleB (S : Finset ι) (a : ι → ℝ) (u v : ℝ) : ℝ :=
  ∑ j ∈ S, (u - a j) * (finiteDenseSaddleDenom a u v j)⁻¹ ^ 2

def finiteDenseSaddleC (S : Finset ι) (a : ι → ℝ) (u v : ℝ) : ℝ :=
  ∑ j ∈ S, (u - a j) ^ 2 * (finiteDenseSaddleDenom a u v j)⁻¹ ^ 2

def finiteDenseSaddleMap (S : Finset ι) (a : ι → ℝ) (t : ℝ) (v : ℝ → ℝ) (u : ℝ) : ℝ :=
  u + t * ∑ j ∈ S, (u - a j) / finiteDenseSaddleDenom a u (v u) j

theorem finiteDenseSaddleDenom_pos (a : ι → ℝ) (u : ℝ) {v : ℝ} (hv : 0 < v) (j : ι) :
    0 < finiteDenseSaddleDenom a u v j :=
  add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hv)

theorem finiteDenseSaddleA_pos {S : Finset ι} (hS : S.Nonempty) (a : ι → ℝ)
    (u : ℝ) {v : ℝ} (hv : 0 < v) : 0 < finiteDenseSaddleA S a u v := by
  apply Finset.sum_pos
  · intro j _
    exact sq_pos_of_pos (inv_pos.mpr (finiteDenseSaddleDenom_pos a u hv j))
  · exact hS

/-- Weighted Cauchy–Schwarz with the literal saddle denominators. -/
theorem finiteDenseSaddleB_sq_le (S : Finset ι) (a : ι → ℝ) (u v : ℝ) :
    finiteDenseSaddleB S a u v ^ 2 ≤
      finiteDenseSaddleA S a u v * finiteDenseSaddleC S a u v := by
  have hh := Finset.sum_mul_sq_le_sq_mul_sq S
    (fun j => (finiteDenseSaddleDenom a u v j)⁻¹)
    (fun j => (u - a j) * (finiteDenseSaddleDenom a u v j)⁻¹)
  simpa only [finiteDenseSaddleB, finiteDenseSaddleA, finiteDenseSaddleC,
    mul_pow, mul_left_comm, mul_assoc, pow_two] using hh

/-- The Cauchy–Schwarz right side completes to the saddle sum. -/
theorem finiteDenseSaddleAC_eq_sum (S : Finset ι) (a : ι → ℝ) (u : ℝ) {v : ℝ}
    (hv : 0 < v) :
    v ^ 2 * finiteDenseSaddleA S a u v + finiteDenseSaddleC S a u v =
      finiteDenseSaddleSum S a u v := by
  simp only [finiteDenseSaddleA, finiteDenseSaddleC, finiteDenseSaddleSum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have hd := (finiteDenseSaddleDenom_pos a u hv j).ne'
  change v ^ 2 * (finiteDenseSaddleDenom a u v j)⁻¹ ^ 2 +
    (u - a j) ^ 2 * (finiteDenseSaddleDenom a u v j)⁻¹ ^ 2 = _
  rw [← add_mul, add_comm (v ^ 2), ← finiteDenseSaddleDenom]
  field_simp

/-- The source derivative expression is positive and at most two, from
only positivity of height and the exact finite saddle equation. -/
theorem finiteDenseSaddle_derivative_bounds {S : Finset ι} (hS : S.Nonempty)
    (a : ι → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hEq : t * finiteDenseSaddleSum S a u v = 1) :
    0 < 2 * t * (v ^ 2 * finiteDenseSaddleA S a u v +
      finiteDenseSaddleB S a u v ^ 2 / finiteDenseSaddleA S a u v) ∧
    2 * t * (v ^ 2 * finiteDenseSaddleA S a u v +
      finiteDenseSaddleB S a u v ^ 2 / finiteDenseSaddleA S a u v) ≤ 2 := by
  have hA := finiteDenseSaddleA_pos hS a u hv
  have hCS : finiteDenseSaddleB S a u v ^ 2 / finiteDenseSaddleA S a u v ≤
      finiteDenseSaddleC S a u v := (div_le_iff₀ hA).mpr (by
        simpa only [mul_comm] using finiteDenseSaddleB_sq_le S a u v)
  constructor
  · positivity
  · have hh := mul_le_mul_of_nonneg_left (add_le_add_left hCS (v ^ 2 * finiteDenseSaddleA S a u v))
      (show 0 ≤ 2 * t by positivity)
    rw [add_comm (finiteDenseSaddleC S a u v), finiteDenseSaddleAC_eq_sum S a u hv] at hh
    have he : 2 * t * finiteDenseSaddleSum S a u v = 2 := by nlinarith [hEq]
    rw [he] at hh
    simpa only [add_comm] using hh

/-- Finite differentiation of the saddle sum along an arbitrary
height curve. -/
theorem hasDerivAt_finiteDenseSaddleSum {S : Finset ι} (a : ι → ℝ) {v : ℝ → ℝ}
    {u v' : ℝ} (hvd : HasDerivAt v v' u) (hv : 0 < v u) :
    HasDerivAt (fun x => finiteDenseSaddleSum S a x (v x))
      (-2 * (finiteDenseSaddleB S a u (v u) +
        v u * v' * finiteDenseSaddleA S a u (v u))) u := by
  have hterm (j : ι) : HasDerivAt
      (fun x : ℝ => (finiteDenseSaddleDenom a x (v x) j)⁻¹)
      (-(2 * (u - a j) + 2 * v u * v') /
        (finiteDenseSaddleDenom a u (v u) j) ^ 2) u := by
    have hd := (((hasDerivAt_id u).sub_const (a j)).pow 2).add (hvd.pow 2)
    convert hd.inv (finiteDenseSaddleDenom_pos a u hv j).ne' using 1 <;>
      (try ext x) <;> simp [finiteDenseSaddleDenom]
  unfold finiteDenseSaddleSum
  have hh := HasDerivAt.sum (fun j (_ : j ∈ S) => hterm j)
  have hfun : (∑ j ∈ S, fun x : ℝ => (finiteDenseSaddleDenom a x (v x) j)⁻¹) =
      (fun x : ℝ => ∑ j ∈ S, (finiteDenseSaddleDenom a x (v x) j)⁻¹) := by
    funext x
    exact Finset.sum_apply x S _
  rw [hfun] at hh
  apply hh.congr_deriv
  simp only [finiteDenseSaddleA, finiteDenseSaddleB, mul_add,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Differentiating the implicit saddle equation gives the first exact
identity in (5.16). -/
theorem finiteDenseSaddle_height_derivative {S : Finset ι} (hS : S.Nonempty)
    (a : ι → ℝ) {v : ℝ → ℝ} {u v' t : ℝ}
    (hvd : HasDerivAt v v' u) (hv : 0 < v u)
    (hEq : ∀ᶠ x in 𝓝 u, finiteDenseSaddleSum S a x (v x) = t⁻¹) :
    v' = -finiteDenseSaddleB S a u (v u) /
      (v u * finiteDenseSaddleA S a u (v u)) := by
  have hd := hasDerivAt_finiteDenseSaddleSum (S := S) a hvd hv
  have hz : HasDerivAt (fun x => finiteDenseSaddleSum S a x (v x)) 0 u :=
    (hasDerivAt_const u t⁻¹).congr_of_eventuallyEq hEq
  have he := hd.unique hz
  have hA := finiteDenseSaddleA_pos hS a u hv
  apply (eq_div_iff (mul_ne_zero hv.ne' hA.ne')).mpr
  nlinarith


/-- Direct differentiation of the real saddle map along a height curve. -/
theorem hasDerivAt_finiteDenseSaddleMap_raw {S : Finset ι} (a : ι → ℝ) {v : ℝ → ℝ}
    {u v' t : ℝ} (hvd : HasDerivAt v v' u) (hv : 0 < v u) :
    HasDerivAt (finiteDenseSaddleMap S a t v)
      (1 + t * (2 * v u ^ 2 * finiteDenseSaddleA S a u (v u) -
        finiteDenseSaddleSum S a u (v u) -
        2 * v u * v' * finiteDenseSaddleB S a u (v u))) u := by
  have hterm (j : ι) : HasDerivAt
      (fun x : ℝ => (x - a j) / finiteDenseSaddleDenom a x (v x) j)
      (2 * v u ^ 2 * (finiteDenseSaddleDenom a u (v u) j)⁻¹ ^ 2 -
        (finiteDenseSaddleDenom a u (v u) j)⁻¹ -
        2 * v u * v' * ((u - a j) * (finiteDenseSaddleDenom a u (v u) j)⁻¹ ^ 2)) u := by
    have hnum := (hasDerivAt_id u).sub_const (a j)
    have hden := (hnum.pow 2).add (hvd.pow 2)
    have hh := hnum.div hden (finiteDenseSaddleDenom_pos a u hv j).ne'
    have hh' : HasDerivAt
        (fun x : ℝ => (x - a j) / finiteDenseSaddleDenom a x (v x) j)
        ((finiteDenseSaddleDenom a u (v u) j -
          (u - a j) * (2 * (u - a j) + 2 * v u * v')) /
          finiteDenseSaddleDenom a u (v u) j ^ 2) u := by
      convert hh using 1 <;> (try ext x) <;> simp [finiteDenseSaddleDenom]
    apply hh'.congr_deriv
    have hD := (finiteDenseSaddleDenom_pos a u hv j).ne'
    field_simp
    unfold finiteDenseSaddleDenom
    ring
  have hSum := HasDerivAt.sum (fun j (_ : j ∈ S) => hterm j)
  have hh := (hasDerivAt_id u).add (hSum.const_mul t)
  simp only [Finset.sum_apply, Pi.add_apply, Pi.mul_apply, Pi.div_apply] at hh
  unfold finiteDenseSaddleMap
  apply hh.congr_deriv
  simp only [finiteDenseSaddleA, finiteDenseSaddleB, finiteDenseSaddleSum,
    Finset.sum_sub_distrib, Finset.mul_sum]

/-- Both identities in source (5.16), for every differentiable positive
solution of the exact finite saddle equation on a neighbourhood. -/
theorem finiteDenseSaddleCurve_derivatives {S : Finset ι} (hS : S.Nonempty)
    (a : ι → ℝ) {v : ℝ → ℝ} {u t : ℝ} (ht : 0 < t)
    (hvd : DifferentiableAt ℝ v u) (hv : 0 < v u)
    (hEq : ∀ᶠ x in 𝓝 u, t * finiteDenseSaddleSum S a x (v x) = 1) :
    HasDerivAt v (-finiteDenseSaddleB S a u (v u) /
      (v u * finiteDenseSaddleA S a u (v u))) u ∧
    HasDerivAt (finiteDenseSaddleMap S a t v)
      (2 * t * (v u ^ 2 * finiteDenseSaddleA S a u (v u) +
        finiteDenseSaddleB S a u (v u) ^ 2 / finiteDenseSaddleA S a u (v u))) u := by
  have hEq' : ∀ᶠ x in 𝓝 u, finiteDenseSaddleSum S a x (v x) = t⁻¹ := by
    filter_upwards [hEq] with x hx
    apply (mul_left_cancel₀ ht.ne')
    rw [hx, mul_inv_cancel₀ ht.ne']
  have hv' := finiteDenseSaddle_height_derivative hS a hvd.hasDerivAt hv hEq'
  have hdv := hvd.hasDerivAt
  rw [hv'] at hdv
  refine ⟨hdv, ?_⟩
  have hRaw := hasDerivAt_finiteDenseSaddleMap_raw (S := S) a hdv hv (t := t)
  apply hRaw.congr_deriv
  have hA := finiteDenseSaddleA_pos hS a u hv
  have he := hEq.self_of_nhds
  field_simp
  nlinarith [he]

/-- The source upper derivative bound and strict positivity, without
any counting hypotheses beyond existence of a positive saddle height. -/
theorem finiteDenseSaddleMap_deriv_bounds {S : Finset ι} (hS : S.Nonempty)
    (a : ι → ℝ) {v : ℝ → ℝ} {u t : ℝ} (ht : 0 < t)
    (hvd : DifferentiableAt ℝ v u) (hv : 0 < v u)
    (hEq : ∀ᶠ x in 𝓝 u, t * finiteDenseSaddleSum S a x (v x) = 1) :
    0 < deriv (finiteDenseSaddleMap S a t v) u ∧ deriv (finiteDenseSaddleMap S a t v) u ≤ 2 := by
  rw [(finiteDenseSaddleCurve_derivatives hS a ht hvd hv hEq).2.deriv]
  exact finiteDenseSaddle_derivative_bounds hS a ht hv hEq.self_of_nhds


/-- The same Cauchy–Schwarz estimate controls the height slope once
a positive lower bound for `v² A` has been supplied by local counts. -/
theorem finiteDenseSaddle_height_slope_sq_le {S : Finset ι} (hS : S.Nonempty)
    (a : ι → ℝ) {t u v κ : ℝ} (ht : 0 < t) (hv : 0 < v) (hκ : 0 < κ)
    (hEq : t * finiteDenseSaddleSum S a u v = 1)
    (hLower : κ ≤ v ^ 2 * finiteDenseSaddleA S a u v) :
    (-finiteDenseSaddleB S a u v / (v * finiteDenseSaddleA S a u v)) ^ 2 ≤ 1 / (t * κ) := by
  have hA := finiteDenseSaddleA_pos hS a u hv
  have hAC := finiteDenseSaddleAC_eq_sum S a u hv
  have hC : finiteDenseSaddleC S a u v ≤ finiteDenseSaddleSum S a u v := by nlinarith [hAC, mul_nonneg (sq_nonneg v) hA.le]
  have hCS := (finiteDenseSaddleB_sq_le S a u v).trans
    (mul_le_mul_of_nonneg_left hC hA.le)
  have hB : t * finiteDenseSaddleB S a u v ^ 2 ≤ finiteDenseSaddleA S a u v := by
    have hh := mul_le_mul_of_nonneg_left hCS ht.le
    have he : t * (finiteDenseSaddleA S a u v * finiteDenseSaddleSum S a u v) =
        finiteDenseSaddleA S a u v := by
      calc
        _ = finiteDenseSaddleA S a u v * (t * finiteDenseSaddleSum S a u v) := by ring
        _ = _ := by rw [hEq, mul_one]
    exact hh.trans_eq he
  let d := -finiteDenseSaddleB S a u v / (v * finiteDenseSaddleA S a u v)
  have hd : v ^ 2 * finiteDenseSaddleA S a u v * d ^ 2 =
      finiteDenseSaddleB S a u v ^ 2 / finiteDenseSaddleA S a u v := by
    dsimp only [d]
    field_simp
  have hratio : t * (finiteDenseSaddleB S a u v ^ 2 / finiteDenseSaddleA S a u v) ≤ 1 := by
    rw [← mul_div_assoc]
    exact (div_le_one hA).mpr hB
  have hmul : (t * κ) * d ^ 2 ≤ 1 := by
    calc
      _ ≤ t * (v ^ 2 * finiteDenseSaddleA S a u v) * d ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLower ht.le) (sq_nonneg d)
      _ = t * (finiteDenseSaddleB S a u v ^ 2 / finiteDenseSaddleA S a u v) := by rw [mul_assoc, hd]
      _ ≤ 1 := hratio
  exact (le_div_iff₀ (mul_pos ht hκ)).mpr (by nlinarith [hmul])

end InfiniteDyson
