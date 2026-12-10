module

public import InfiniteDyson.RelaxationEmpiricalMeasure
public import InfiniteDyson.RestartSymmetricData

/-! The upper-count estimate for finite saddle resolvent sums in
Assiotis–Li v1, Lemma 5.3. The three dyadic series correspond to the
constant, local linear, and global power terms of (UC). -/

@[expose] public section

open Filter Set MeasureTheory
open scoped BigOperators ENNReal Topology

namespace InfiniteDyson

private theorem exists_dense_dyadic_shell {R u : ℝ} (hR : 0 < R) (hu : R ≤ u) :
    ∃ j : ℕ, (2 : ℝ) ^ j * R ≤ u ∧ u < (2 : ℝ) ^ (j + 1) * R := by
  have ht : Tendsto (fun j : ℕ => (2 : ℝ) ^ j * R) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).atTop_mul_const hR
  have he : ∃ j : ℕ, u < (2 : ℝ) ^ j * R := (ht.eventually_gt_atTop u).exists
  have hpos : Nat.find he ≠ 0 := by
    intro hzero
    have hh := Nat.find_spec he
    rw [hzero, pow_zero, one_mul] at hh
    exact (not_lt_of_ge hu) hh
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hpos
  refine ⟨j, le_of_not_gt (Nat.find_min he (by rw [hj]; omega)), ?_⟩
  have hh := Nat.find_spec he
  rw [hj] at hh
  exact hh

/-- A resolvent power with a positive height, expressed on absolute
distances to the center. -/
noncomputable def denseRadialResolvent (k v r : ℝ) : ℝ := (r ^ 2 + v ^ 2) ^ (-k / 2)

private theorem denseRadialResolvent_le_rpow {k v r w : ℝ}
    (hk : 0 < k) (hw : 0 < w) (hle : w ^ 2 ≤ r ^ 2 + v ^ 2) :
    denseRadialResolvent k v r ≤ w ^ (-k) := by
  have he : (w ^ 2) ^ (-k / 2) = w ^ (-k) := by
    rw [← Real.rpow_two w, ← Real.rpow_mul hw.le]
    congr 1
    ring
  rw [denseRadialResolvent, ← he]
  exact Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hw) hle (by linarith)

/-- The three terms of the dyadic resolvent estimate sum uniformly over
all measures with the indicated upper count on centered intervals. -/
theorem exists_dense_radialResolvent_bound {q k C : ℝ} (hq : 1 < q) (hk : q < k) (hC : 0 < C) :
    ∃ K : ℝ, 0 < K ∧ ∀ (μ : Measure ℝ) (p v : ℝ), 0 ≤ p → 0 < v →
      (∀ r > 0, μ (Icc 0 r) ≤ ENNReal.ofReal (C * (1 + r * p + r ^ q))) →
      (∫⁻ r in Ici 0, ENNReal.ofReal (denseRadialResolvent k v r) ∂μ) ≤
        ENNReal.ofReal (K * (v ^ (-k) + p * v ^ (1 - k) + v ^ (q - k))) := by
  have hk₁ : 1 < k := hq.trans hk
  have hk₀ : 0 < k := zero_lt_one.trans hk₁
  let s₀ := (2 : ℝ) ^ (-k)
  let s₁ := (2 : ℝ) ^ (1 - k)
  let sq := (2 : ℝ) ^ (q - k)
  have hs₀ : 0 ≤ s₀ := Real.rpow_nonneg (by norm_num) _
  have hs₁ : 0 ≤ s₁ := Real.rpow_nonneg (by norm_num) _
  have hsq : 0 ≤ sq := Real.rpow_nonneg (by norm_num) _
  have hs₀' : s₀ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hk₀)
  have hs₁' : s₁ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr hk₁)
  have hsq' : sq < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr hk)
  let K₀ := C / (1 - s₀)
  let K₁ := 2 * C / (1 - s₁)
  let Kq := C * (2 : ℝ) ^ q / (1 - sq)
  have hK₀ : 0 < K₀ := div_pos hC (sub_pos.mpr hs₀')
  have hK₁ : 0 < K₁ := div_pos (by positivity) (sub_pos.mpr hs₁')
  have hKq : 0 < Kq := div_pos (mul_pos hC (Real.rpow_pos_of_pos (by norm_num) _)) (sub_pos.mpr hsq')
  let K := K₀ + K₁ + Kq
  refine ⟨K, add_pos (add_pos hK₀ hK₁) hKq, ?_⟩
  intro μ p v hp hv hCount
  let r (j : ℕ) := (2 : ℝ) ^ j * v
  let B (j : ℕ) := Icc (0 : ℝ) (r (j + 1))
  let g (j : ℕ) := (B j).indicator (fun _ => ENNReal.ofReal ((r j) ^ (-k)))
  have hr (j : ℕ) : 0 < r j := by dsimp [r]; positivity
  have hDom (u : ℝ) : (Ici 0).indicator (fun u => ENNReal.ofReal (denseRadialResolvent k v u)) u ≤
      ∑' j, g j u := by
    by_cases hu : 0 ≤ u
    · rw [Set.indicator_of_mem (show u ∈ Ici 0 from hu)]
      by_cases huv : u ≤ v
      · have hmem : u ∈ B 0 := ⟨hu, by dsimp [r]; linarith⟩
        refine le_trans ?_ (ENNReal.le_tsum (f := fun j => g j u) 0)
        rw [show g 0 u = ENNReal.ofReal (v ^ (-k)) by simp [g, r, Set.indicator_of_mem hmem]]
        exact ENNReal.ofReal_le_ofReal (denseRadialResolvent_le_rpow hk₀ hv (le_add_of_nonneg_left (sq_nonneg u)))
      · obtain ⟨j, hj, hju⟩ := exists_dense_dyadic_shell hv (le_of_not_ge huv)
        have hmem : u ∈ B j := ⟨hu, hju.le⟩
        refine le_trans ?_ (ENNReal.le_tsum (f := fun j => g j u) j)
        rw [show g j u = ENNReal.ofReal ((r j) ^ (-k)) by simp only [g, Set.indicator_of_mem hmem]]
        apply ENNReal.ofReal_le_ofReal
        apply denseRadialResolvent_le_rpow hk₀ (hr j)
        exact (pow_le_pow_left₀ (hr j).le hj 2).trans (le_add_of_nonneg_right (sq_nonneg v))
    · rw [Set.indicator_of_notMem (show u ∉ Ici 0 from hu)]
      exact bot_le
  let A₀ := C * v ^ (-k)
  let A₁ := 2 * C * p * v ^ (1 - k)
  let Aq := C * (2 : ℝ) ^ q * v ^ (q - k)
  have hMeas (j : ℕ) : AEMeasurable (g j) μ := (measurable_const.indicator measurableSet_Icc).aemeasurable
  have hTerm (j : ℕ) : (∫⁻ u, g j u ∂μ) ≤ ENNReal.ofReal (A₀ * s₀ ^ j + A₁ * s₁ ^ j + Aq * sq ^ j) := by
    dsimp only [g]
    rw [lintegral_indicator_const measurableSet_Icc]
    have hh := mul_le_mul' (le_rfl (a := ENNReal.ofReal ((r j) ^ (-k))))
      (hCount (r (j + 1)) (hr (j + 1)))
    refine hh.trans_eq ?_
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (hr j).le _)]
    congr 1
    have hSuc : r (j + 1) = 2 * r j := by dsimp [r]; rw [pow_succ']; ring
    have hScale (e : ℝ) : r j ^ e = ((2 : ℝ) ^ e) ^ j * v ^ e := by
      dsimp [r]
      rw [Real.mul_rpow (by positivity) hv.le, ← Real.rpow_natCast_mul (by norm_num),
        mul_comm (j : ℝ), Real.rpow_mul_natCast (by norm_num)]
    have hP₁ : (r j) ^ (-k) * r j = (r j) ^ (1 - k) := by
      calc
        _ = (r j) ^ (-k) * (r j) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add (hr j)]; congr 1; ring
    have hPq : (r j) ^ (-k) * (r j) ^ q = (r j) ^ (q - k) := by
      rw [← Real.rpow_add (hr j)]
      congr 1 <;> ring
    rw [hSuc, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (hr j).le]
    calc
      _ = C * ((r j) ^ (-k)) + 2 * C * p * ((r j) ^ (-k) * r j) +
          C * (2 : ℝ) ^ q * ((r j) ^ (-k) * (r j) ^ q) := by ring
      _ = _ := by rw [hP₁, hPq, hScale (-k), hScale (1-k), hScale (q-k)]; dsimp [A₀,A₁,Aq,s₀,s₁,sq]; ring
  have hs := (((hasSum_geometric_of_lt_one hs₀ hs₀').mul_left A₀).add
      ((hasSum_geometric_of_lt_one hs₁ hs₁').mul_left A₁)).add
        ((hasSum_geometric_of_lt_one hsq hsq').mul_left Aq)
  have hterm_pos (j : ℕ) : 0 ≤ A₀ * s₀ ^ j + A₁ * s₁ ^ j + Aq * sq ^ j := by
    have hA₀ : 0 ≤ A₀ := mul_nonneg hC.le (Real.rpow_nonneg hv.le _)
    have hA₁ : 0 ≤ A₁ := by dsimp [A₁]; positivity
    have hAq : 0 ≤ Aq := by dsimp [Aq]; positivity
    positivity
  rw [← lintegral_indicator measurableSet_Ici]
  refine (lintegral_mono hDom).trans ?_
  rw [lintegral_tsum hMeas]
  refine (ENNReal.tsum_le_tsum hTerm).trans ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg hterm_pos hs.summable, hs.tsum_eq]
  apply ENNReal.ofReal_le_ofReal
  have hSumEq : A₀ * (1 - s₀)⁻¹ + A₁ * (1 - s₁)⁻¹ + Aq * (1 - sq)⁻¹ =
      K₀ * v ^ (-k) + K₁ * (p * v ^ (1 - k)) + Kq * v ^ (q - k) := by
    dsimp [A₀, A₁, Aq, K₀, K₁, Kq]
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
    ring
  rw [hSumEq, mul_add, mul_add, ← mul_assoc]
  have h₀ : K₀ ≤ K := by dsimp [K]; linarith only [hK₁, hKq]
  have h₁ : K₁ ≤ K := by dsimp [K]; linarith only [hK₀, hKq]
  have hqK : Kq ≤ K := by dsimp [K]; linarith only [hK₀, hK₁]
  have h₀' := mul_le_mul_of_nonneg_right h₀ (Real.rpow_nonneg hv.le (-k))
  have h₁' := mul_le_mul_of_nonneg_right h₁ (mul_nonneg hp (Real.rpow_nonneg hv.le (1-k)))
  have hq' := mul_le_mul_of_nonneg_right hqK (Real.rpow_nonneg hv.le (q-k))
  nlinarith only [h₀', h₁', hq']

end InfiniteDyson
