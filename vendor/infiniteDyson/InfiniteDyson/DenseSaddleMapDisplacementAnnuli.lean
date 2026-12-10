module

public import InfiniteDyson.DenseSaddleMapDisplacement

/-! The finite dyadic annular estimate behind source (5.20). -/

@[expose] public section

open Set Filter MeasureTheory
open scoped BigOperators ENNReal Topology

namespace InfiniteDyson

private theorem exists_denseMap_dyadic_shell {v r : ℝ} (hv : 0 < v) (hr : v ≤ r) :
    ∃ j : ℕ, (2 : ℝ) ^ j * v ≤ r ∧ r < (2 : ℝ) ^ (j + 1) * v := by
  have ht : Tendsto (fun j : ℕ => (2 : ℝ) ^ j * v) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).atTop_mul_const hv
  have he : ∃ j : ℕ, r < (2 : ℝ) ^ j * v := (ht.eventually_gt_atTop r).exists
  have hpos : Nat.find he ≠ 0 := by
    intro hz
    have hh := Nat.find_spec he
    rw [hz, pow_zero, one_mul] at hh
    exact (not_lt_of_ge hr) hh
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hpos
  refine ⟨j, le_of_not_gt (Nat.find_min he (by rw [hj]; omega)), ?_⟩
  simpa only [hj] using Nat.find_spec he

private theorem radialRealKernel_le_inv_height {r v : ℝ} (_hr : 0 ≤ r) (hv : 0 < v) :
    r / (r ^ 2 + v ^ 2) ≤ v⁻¹ := by
  apply (div_le_iff₀ (by positivity : 0 < r ^ 2 + v ^ 2)).mpr
  apply (le_inv_mul_iff₀ hv).mpr
  nlinarith [sq_nonneg (r - v)]

private theorem radialRealKernel_le_inv_radius {r s v : ℝ} (hs : 0 < s) (hsr : s ≤ r) :
    r / (r ^ 2 + v ^ 2) ≤ s⁻¹ := by
  have hr : 0 < r := hs.trans_le hsr
  apply (div_le_iff₀ (by positivity : 0 < r ^ 2 + v ^ 2)).mpr
  apply (le_inv_mul_iff₀ hs).mpr
  nlinarith [sq_nonneg v]

/-- The annular estimate with the number of shells kept explicit. This
is the source's near-root argument before choosing the logarithmic cutoff. -/
theorem sum_radialRealKernel_near_le_dyadic {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (f : ι → ℝ) {q C p v R : ℝ} (hq : 1 < q)
    (hC : 0 < C) (_hp : 0 ≤ p) (hv : 0 < v) (hf : ∀ i ∈ S, 0 ≤ f i)
    (hcount : ∀ r > 0, ((S.filter (fun i => f i ≤ r)).card : ℝ) ≤ C * (1 + r * p + r ^ q))
    (J : ℕ) (hR : R ≤ (2 : ℝ) ^ J * v) :
    (∑ i ∈ S.filter (fun i => f i ≤ R), f i / (f i ^ 2 + v ^ 2)) ≤
      C * ((J : ℝ) + 1) * (v⁻¹ + 2 * p + (2 : ℝ) ^ q *
        ((2 : ℝ) ^ J * v) ^ (q - 1)) := by
  classical
  let r (j : ℕ) := (2 : ℝ) ^ j * v
  let g (j : ℕ) (i : ι) := if f i ≤ r (j + 1) then (r j)⁻¹ else 0
  have hr (j : ℕ) : 0 < r j := by dsimp [r]; positivity
  have hdom (i : ι) (hi : i ∈ S.filter (fun i => f i ≤ R)) :
      f i / (f i ^ 2 + v ^ 2) ≤ ∑ j ∈ Finset.range (J + 1), g j i := by
    obtain ⟨hiS, hiR⟩ := Finset.mem_filter.mp hi
    by_cases hiv : f i ≤ v
    · have hmem : f i ≤ r 1 := by dsimp [r]; nlinarith
      calc
        _ ≤ v⁻¹ := radialRealKernel_le_inv_height (hf i hiS) hv
        _ = g 0 i := by
          dsimp only [g]
          rw [ite_eq_left hmem]
          simp only [r, pow_zero, one_mul]
        _ ≤ _ := Finset.single_le_sum (f := fun j : ℕ => g j i) (fun j hj => by dsimp [g]; split_ifs <;> positivity)
          (Finset.mem_range.mpr (Nat.succ_pos J))
    · obtain ⟨j, hj, hj'⟩ := exists_denseMap_dyadic_shell hv (le_of_not_ge hiv)
      have hjJ : j ≤ J := by
        by_contra hn
        have hpow : (2 : ℝ) ^ J < (2 : ℝ) ^ j :=
          pow_lt_pow_right₀ (by norm_num) (lt_of_not_ge hn)
        have hh := mul_lt_mul_of_pos_right hpow hv
        exact (not_lt_of_ge (hj.trans (hiR.trans hR))) hh
      calc
        _ ≤ (r j)⁻¹ := radialRealKernel_le_inv_radius (hr j) hj
        _ = g j i := by
          dsimp only [g]
          rw [ite_eq_left (show f i ≤ r (j + 1) from hj'.le)]
        _ ≤ _ := Finset.single_le_sum (f := fun k : ℕ => g k i) (fun k hk => by dsimp [g]; split_ifs <;> positivity)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hjJ))
  let M := C * (v⁻¹ + 2 * p + (2 : ℝ) ^ q * (r J) ^ (q - 1))
  have hterm (j : ℕ) (hj : j ∈ Finset.range (J + 1)) :
      (∑ i ∈ S, g j i) ≤ M := by
    have hjJ : j ≤ J := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hrv : v ≤ r j := by
      dsimp [r]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) hv.le
    have hrJ : r j ≤ r J := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) hjJ) hv.le
    have hSuc : r (j + 1) = 2 * r j := by dsimp [r]; rw [pow_succ']; ring
    have hpow : (r j) ^ q * (r j)⁻¹ = (r j) ^ (q - 1) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add (hr j)]
      congr 1
    have he : C * (1 + r (j + 1) * p + r (j + 1) ^ q) * (r j)⁻¹ =
        C * ((r j)⁻¹ + 2 * p + (2 : ℝ) ^ q * (r j) ^ (q - 1)) := by
      rw [hSuc, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (hr j).le]
      calc
        _ = C * ((r j)⁻¹ + 2 * p * (r j * (r j)⁻¹) +
            (2 : ℝ) ^ q * ((r j) ^ q * (r j)⁻¹)) := by ring
        _ = _ := by rw [hpow, mul_inv_cancel₀ (hr j).ne']; ring
    calc
      _ = ((S.filter (fun i => f i ≤ r (j + 1))).card : ℝ) * (r j)⁻¹ := by
        simp only [g, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ C * (1 + r (j + 1) * p + r (j + 1) ^ q) * (r j)⁻¹ :=
        mul_le_mul_of_nonneg_right (hcount _ (hr _)) (inv_nonneg.mpr (hr j).le)
      _ = _ := he
      _ ≤ M := by
        dsimp only [M]
        apply mul_le_mul_of_nonneg_left ?_ hC.le
        have hi := (inv_le_inv₀ (hr j) hv).mpr hrv
        have hh := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (hr j).le hrJ (sub_pos.mpr hq).le)
          (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) q)
        linarith
  calc
    _ ≤ ∑ i ∈ S.filter (fun i => f i ≤ R), ∑ j ∈ Finset.range (J + 1), g j i :=
      Finset.sum_le_sum hdom
    _ = ∑ j ∈ Finset.range (J + 1), ∑ i ∈ S.filter (fun i => f i ≤ R), g j i :=
      Finset.sum_comm
    _ ≤ ∑ j ∈ Finset.range (J + 1), ∑ i ∈ S, g j i := by
      apply Finset.sum_le_sum
      intro j hj
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun i hi _ => by dsimp [g]; split_ifs <;> positivity)
    _ ≤ ∑ _j ∈ Finset.range (J + 1), M := Finset.sum_le_sum hterm
    _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add,
      Nat.cast_one, M, r]; ring

private theorem exists_denseMap_shell_log_bound {l : ℝ} (hl : 0 < l) :
    ∃ K : ℝ, 0 < K ∧ ∀ (u v : ℝ) (J : ℕ), 1 ≤ u → l ≤ v →
      (2 : ℝ) ^ J * v ≤ 6 * u → ((J : ℝ) + 1) ≤ K * Real.log (2 + u) := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  let D := |Real.log 6 - Real.log l| + Real.log 2
  have hD : 0 < D := by dsimp [D]; positivity
  let K := (D / Real.log 3 + 1) / Real.log 2
  refine ⟨K, by dsimp [K]; positivity, ?_⟩
  intro u v J hu hlv hmax
  have hu0 : 0 < u := zero_lt_one.trans_le hu
  have hv : 0 < v := hl.trans_le hlv
  have hlog := Real.log_le_log (mul_pos (pow_pos (by norm_num : (0 : ℝ) < 2) _) hv) hmax
  rw [Real.log_mul (by positivity : (2 : ℝ) ^ J ≠ 0) hv.ne', Real.log_pow,
    Real.log_mul (by norm_num : (6 : ℝ) ≠ 0) hu0.ne'] at hlog
  have hlv' := Real.log_le_log hl hlv
  have hlu := Real.log_le_log hu0 (show u ≤ 2 + u by linarith)
  have hlu3 := Real.log_le_log (by norm_num : (0 : ℝ) < 3) (show 3 ≤ 2 + u by linarith)
  have hJ : ((J : ℝ) + 1) * Real.log 2 ≤ D + Real.log (2 + u) := by
    have ha := le_abs_self (Real.log 6 - Real.log l)
    dsimp [D]
    nlinarith
  have hcomp := mul_le_mul_of_nonneg_left hlu3 (show 0 ≤ D / Real.log 3 by positivity)
  rw [div_mul_cancel₀ D h3.ne'] at hcomp
  have he : K * Real.log (2 + u) * Real.log 2 =
      (D / Real.log 3 + 1) * Real.log (2 + u) := by
    dsimp [K]
    field_simp
  apply (mul_le_mul_iff_left₀ h2).mp
  rw [he]
  nlinarith

/-- The near-root bound (5.20) from (UC) and the exact lower height order.
The condition `v ≤ u` is the eventual upper-height consequence used in the source. -/
theorem exists_denseMap_near_bound {ι : Type*} [DecidableEq ι] {q C l : ℝ}
    (hq : 1 < q) (hC : 0 < C) (hl : 0 < l) :
    ∃ K : ℝ, 0 < K ∧ ∀ (S : Finset ι) (f : ι → ℝ) (u v : ℝ),
      1 ≤ u → 0 < v → v ≤ u → l * u ^ (q - 1) ≤ v →
      (∀ i ∈ S, 0 ≤ f i) →
      (∀ r > 0, ((S.filter (fun i => f i ≤ r)).card : ℝ) ≤
        C * (1 + r * (1 + u) ^ (q - 1) + r ^ q)) →
      (∑ i ∈ S.filter (fun i => f i ≤ 3 * u), f i / (f i ^ 2 + v ^ 2)) ≤
        K * u ^ (q - 1) * Real.log (2 + u) := by
  obtain ⟨K₀, hK₀, hlog⟩ := exists_denseMap_shell_log_bound hl
  let B := l⁻¹ + 2 * (2 : ℝ) ^ (q - 1) + (2 : ℝ) ^ q * (6 : ℝ) ^ (q - 1)
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨C * K₀ * B, by positivity, ?_⟩
  intro S f u v hu hv hvu hlv hf hcount
  have hu0 : 0 < u := zero_lt_one.trans_le hu
  have hθ : 0 < q - 1 := sub_pos.mpr hq
  have huPow : 1 ≤ u ^ (q - 1) := Real.one_le_rpow hu hθ.le
  have hlv' : l ≤ v := (le_mul_of_one_le_right hl.le huPow).trans hlv
  obtain ⟨j, hj, hj'⟩ := exists_denseMap_dyadic_shell hv (show v ≤ 3 * u by linarith)
  let J := j + 1
  have hmax : (2 : ℝ) ^ J * v ≤ 6 * u := by
    dsimp [J]
    rw [pow_succ']
    nlinarith [hj]
  have hlarge : 3 * u ≤ (2 : ℝ) ^ J * v := hj'.le
  have hsum := sum_radialRealKernel_near_le_dyadic S f hq hC
    (Real.rpow_nonneg (by linarith : 0 ≤ 1 + u) _) hv hf hcount J hlarge
  have hi : v⁻¹ ≤ l⁻¹ * u ^ (q - 1) :=
    ((inv_le_inv₀ hv hl).mpr hlv').trans (le_mul_of_one_le_right (inv_nonneg.mpr hl.le) huPow)
  have hp : (1 + u) ^ (q - 1) ≤ (2 : ℝ) ^ (q - 1) * u ^ (q - 1) := by
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hu0.le]
    exact Real.rpow_le_rpow (by linarith) (by linarith) hθ.le
  have hrp : ((2 : ℝ) ^ J * v) ^ (q - 1) ≤ (6 : ℝ) ^ (q - 1) * u ^ (q - 1) := by
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 6) hu0.le]
    exact Real.rpow_le_rpow (by positivity) hmax hθ.le
  have hbracket : v⁻¹ + 2 * (1 + u) ^ (q - 1) + (2 : ℝ) ^ q *
      ((2 : ℝ) ^ J * v) ^ (q - 1) ≤ B * u ^ (q - 1) := by
    have hh := mul_le_mul_of_nonneg_left hrp (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) q)
    dsimp [B]
    nlinarith
  have hlogJ := hlog u v J hu hlv' hmax
  calc
    _ ≤ C * ((J : ℝ) + 1) * (B * u ^ (q - 1)) :=
      hsum.trans (mul_le_mul_of_nonneg_left hbracket (by positivity))
    _ ≤ C * (K₀ * Real.log (2 + u)) * (B * u ^ (q - 1)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlogJ hC.le) (by positivity)
    _ = _ := by ring

end InfiniteDyson
