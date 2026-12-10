module

public import InfiniteDyson.Particles
public import InfiniteDyson.Wiener.BrownianContinuousDyadic
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Quantitative dyadic modulus bounds from a uniform fourth increment moment.
The deterministic grid approximation and jump estimates are reused from the
checked Laguerre/Wiener port. Continuity belongs to the original paths. -/

@[expose] public section
open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal BigOperators Topology
open LaguerreGeneral.Internal

namespace InfiniteDyson
noncomputable section

/-- The adjacent dyadic increments whose size exceeds the summable chaining
threshold at a specified scale. -/
def fourthMomentDyadicBad {Ω : Type*} (X : Time → Ω → ℝ) (N k : ℕ) : Set Ω :=
  ⋃ j ∈ Finset.range (N * 2 ^ k), {ω | (7 / 8 : ℝ) ^ k ≤
    ‖X (brownianDyadicGrid k (j + 1)) ω - X (brownianDyadicGrid k j) ω‖}

def fourthMomentDyadicTailBad {Ω : Type*} (X : Time → Ω → ℝ) (N k : ℕ) : Set Ω :=
  ⋃ l : ℕ, fourthMomentDyadicBad X N (k + l)

/-- A dyadic step differs from its original continuous path by at most the
explicit geometric tail. -/
theorem dist_dyadicStep_le_geometric_tail (x : Time → ℝ) (hx : Continuous x)
    (N k : ℕ) (t : Time) (ht : t < (N : Time))
    (hb : ∀ l ≥ k, ∀ j, j < N * 2 ^ l →
      ‖x (brownianDyadicGrid l (j + 1)) - x (brownianDyadicGrid l j)‖ ≤ (7 / 8 : ℝ) ^ l) :
    dist (brownianDyadicStep x k t) (x t) ≤ 7 * (7 / 8 : ℝ) ^ k := by
  let d : ℕ → ℝ := fun l => (7 / 8 : ℝ) ^ (k + l + 1)
  have hd : Summable d := by
    have h := (summable_geometric_of_norm_lt_one
      (by norm_num : ‖(7 / 8 : ℝ)‖ < 1)).mul_left ((7 / 8 : ℝ) ^ (k + 1))
    simpa only [d, show ∀ l, k + l + 1 = (k + 1) + l by omega, pow_add] using h
  have hf (l : ℕ) : dist (brownianDyadicStep x (k + l) t)
      (brownianDyadicStep x (k + l + 1) t) ≤ d l := by
    rw [dist_comm, dist_eq_norm]
    exact brownianDyadicStep_succ_bound x (k + l) N t ht _ (by positivity)
      (hb (k + l + 1) (by omega))
  have htend : Tendsto (fun l => brownianDyadicStep x (k + l) t) atTop (𝓝 (x t)) := by
    have h := (hx.continuousAt.tendsto.comp (brownianDyadicLeft_tendsto t)).comp
      (tendsto_add_atTop_nat k)
    simpa only [brownianDyadicStep, Nat.add_comm, Function.comp_def] using h
  have h := dist_le_tsum_of_dist_le_of_tendsto₀ d hf hd htend
  have hsum : ∑' l, d l = 7 * (7 / 8 : ℝ) ^ k := by
    simp only [d, show ∀ l, k + l + 1 = (k + 1) + l by omega, pow_add]
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num), pow_succ]
    ring
  simpa only [Nat.add_zero, hsum] using h

/-- Original continuous paths have a quantitative modulus on the complement
of the dyadic bad-tail event. -/
theorem fourthMoment_good_tail_modulus (x : Time → ℝ) (hx : Continuous x)
    (N k : ℕ) (s t : Time) (hs : s < (N : Time)) (ht : t < (N : Time))
    (hb : ∀ l ≥ k, ∀ j, j < N * 2 ^ l →
      ‖x (brownianDyadicGrid l (j + 1)) - x (brownianDyadicGrid l j)‖ ≤ (7 / 8 : ℝ) ^ l)
    (hst : dist s t < (1 / 2 : ℝ) ^ k) :
    dist (x s) (x t) ≤ 15 * (7 / 8 : ℝ) ^ k := by
  have hs' := dist_dyadicStep_le_geometric_tail x hx N k s hs hb
  have ht' := dist_dyadicStep_le_geometric_tail x hx N k t ht hb
  have hj := brownianDyadicStep_jump_bound x k N s t hs ht _ (by positivity) (hb k le_rfl) hst
  have hh := dist_triangle4 (x s) (brownianDyadicStep x k s)
    (brownianDyadicStep x k t) (x t)
  have hs'' : dist (x s) (brownianDyadicStep x k s) ≤ 7 * (7 / 8 : ℝ) ^ k := by
    simpa only [dist_comm] using hs'
  linarith

/-- Quantitative form of the finite-grid fourth-moment estimate in the checked
BrownianDyadicProbability port. -/
theorem fourthMoment_dyadic_bad_probability {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (X : Time → Ω → ℝ) (N : ℕ)
    (C : ℝ) (_hC : 0 ≤ C)
    (hi : ∀ k j, j < N * 2 ^ k → Integrable (fun ω =>
      (X (brownianDyadicGrid k (j + 1)) ω - X (brownianDyadicGrid k j) ω) ^ 4) P)
    (hb : ∀ k j, j < N * 2 ^ k → (∫ ω,
      (X (brownianDyadicGrid k (j + 1)) ω - X (brownianDyadicGrid k j) ω) ^ 4 ∂P) ≤ C * (1 / 4 : ℝ) ^ k)
    (k : ℕ) :
    P.real (fourthMomentDyadicBad X N k) ≤ (N : ℝ) * C * (2048 / 2401 : ℝ) ^ k := by
  let A := fun j => {ω | (7 / 8 : ℝ) ^ k ≤
    ‖X (brownianDyadicGrid k (j + 1)) ω - X (brownianDyadicGrid k j) ω‖}
  have hsingle (j : ℕ) (hj : j < N * 2 ^ k) :
      ((7 / 8 : ℝ) ^ k) ^ 4 * P.real (A j) ≤ C * (1 / 4 : ℝ) ^ k := by
    have hsub : A j ⊆ {ω | ((7 / 8 : ℝ) ^ k) ^ 4 ≤
        (X (brownianDyadicGrid k (j + 1)) ω - X (brownianDyadicGrid k j) ω) ^ 4} := by
      intro ω hω
      have h := pow_le_pow_left₀ (by positivity : 0 ≤ (7 / 8 : ℝ) ^ k) hω 4
      simpa only [Set.mem_ofPred_eq, Real.norm_eq_abs, Even.pow_abs (by decide : Even 4)] using h
    exact (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (by positivity)).trans
      ((mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun ω => by positivity)
        (hi k j hj) _).trans (hb k j hj))
  have hE : ((7 / 8 : ℝ) ^ k) ^ 4 * P.real (fourthMomentDyadicBad X N k) ≤
      (N : ℝ) * C * (1 / 2 : ℝ) ^ k := by
    calc
      _ ≤ ((7 / 8 : ℝ) ^ k) ^ 4 * ∑ j ∈ Finset.range (N * 2 ^ k), P.real (A j) :=
        mul_le_mul_of_nonneg_left (measureReal_biUnion_finset_le _ _) (by positivity)
      _ = ∑ j ∈ Finset.range (N * 2 ^ k), ((7 / 8 : ℝ) ^ k) ^ 4 * P.real (A j) := by rw [Finset.mul_sum]
      _ ≤ ∑ j ∈ Finset.range (N * 2 ^ k), C * (1 / 4 : ℝ) ^ k :=
        Finset.sum_le_sum fun j hj => hsingle j (Finset.mem_range.mp hj)
      _ = (N : ℝ) * C * (1 / 2 : ℝ) ^ k := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        calc
          _ = (N : ℝ) * C * ((2 : ℝ) ^ k * (1 / 4 : ℝ) ^ k) := by ring
          _ = _ := by rw [← mul_pow]; norm_num
  apply (mul_le_mul_iff_left₀ (by positivity : 0 < ((7 / 8 : ℝ) ^ k) ^ 4)).mp
  have heq : ((N : ℝ) * C * (2048 / 2401 : ℝ) ^ k) * ((7 / 8 : ℝ) ^ k) ^ 4 =
      (N : ℝ) * C * (1 / 2 : ℝ) ^ k := by
    rw [← pow_mul, Nat.mul_comm k 4, pow_mul, mul_assoc, ← mul_pow]
    norm_num
  rw [heq]
  simpa only [mul_comm (P.real _)] using hE


/-- Summing all fine-scale bad events gives an explicit geometric probability
bound. The constant is `1/(1-2048/2401)=2401/353`. -/
theorem fourthMoment_dyadic_tail_probability {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (X : Time → Ω → ℝ) (N : ℕ)
    (C : ℝ) (hC : 0 ≤ C)
    (hi : ∀ k j, j < N * 2 ^ k → Integrable (fun ω =>
      (X (brownianDyadicGrid k (j + 1)) ω - X (brownianDyadicGrid k j) ω) ^ 4) P)
    (hb : ∀ k j, j < N * 2 ^ k → (∫ ω,
      (X (brownianDyadicGrid k (j + 1)) ω - X (brownianDyadicGrid k j) ω) ^ 4 ∂P) ≤ C * (1 / 4 : ℝ) ^ k)
    (k : ℕ) :
    P (fourthMomentDyadicTailBad X N k) ≤
      ENNReal.ofReal ((N : ℝ) * C * (2401 / 353 : ℝ) * (2048 / 2401 : ℝ) ^ k) := by
  have hlevel (l : ℕ) : P (fourthMomentDyadicBad X N l) ≤
      ENNReal.ofReal ((N : ℝ) * C * (2048 / 2401 : ℝ) ^ l) := by
    have h := fourthMoment_dyadic_bad_probability P X N C hC hi hb l
    calc
      _ = ENNReal.ofReal (P.real (fourthMomentDyadicBad X N l)) :=
        (ENNReal.ofReal_toReal (measure_ne_top P _)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal h
  have hs : Summable (fun l : ℕ => (N : ℝ) * C * (2048 / 2401 : ℝ) ^ (k + l)) := by
    have h := (summable_geometric_of_norm_lt_one
      (by norm_num : ‖(2048 / 2401 : ℝ)‖ < 1)).mul_left
        ((N : ℝ) * C * (2048 / 2401 : ℝ) ^ k)
    convert h using 1
    ext l
    rw [pow_add]
    ring
  calc
    _ ≤ ∑' l : ℕ, P (fourthMomentDyadicBad X N (k + l)) := measure_iUnion_le _
    _ ≤ ∑' l : ℕ, ENNReal.ofReal ((N : ℝ) * C * (2048 / 2401 : ℝ) ^ (k + l)) :=
      ENNReal.tsum_le_tsum fun l => hlevel (k + l)
    _ = _ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun l => by positivity) hs]
      congr 1
      simp only [pow_add, ← mul_assoc]
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      ring

/-- The ordinary modulus bad event for the original real paths on `[0,T]`.
Its measure is meaningful as an outer measure even before a path-space
measurability theorem is supplied. -/
def pathModulusBad {Ω : Type*} (X : Time → Ω → ℝ) (T : Time) (δ ε : ℝ) : Set Ω :=
  {ω | ∃ s : Time, s ≤ T ∧ ∃ t : Time, t ≤ T ∧ dist s t < δ ∧
    ε < dist (X s ω) (X t ω)}

/-- Quantitative modulus-in-probability estimate for an already continuous
process, first stated with its adjacent-grid fourth moment bounds. -/
theorem fourthMoment_modulus_probability_of_dyadic {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (X : Time → Ω → ℝ)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω)) (T : Time) (N : ℕ) (hTN : T < (N : Time))
    (C : ℝ) (hC : 0 ≤ C)
    (hi : ∀ k j, j < N * 2 ^ k → Integrable (fun ω =>
      (X (brownianDyadicGrid k (j + 1)) ω - X (brownianDyadicGrid k j) ω) ^ 4) P)
    (hb : ∀ k j, j < N * 2 ^ k → (∫ ω,
      (X (brownianDyadicGrid k (j + 1)) ω - X (brownianDyadicGrid k j) ω) ^ 4 ∂P) ≤ C * (1 / 4 : ℝ) ^ k)
    (k : ℕ) :
    P (pathModulusBad X T ((1 / 2 : ℝ) ^ k) (15 * (7 / 8 : ℝ) ^ k)) ≤
      ENNReal.ofReal ((N : ℝ) * C * (2401 / 353 : ℝ) * (2048 / 2401 : ℝ) ^ k) := by
  apply le_trans (measure_mono_ae (hc.mono fun ω hcont hbad => ?_))
    (fourthMoment_dyadic_tail_probability P X N C hC hi hb k)
  by_contra hnot
  obtain ⟨s, hs, t, ht, hst, hinc⟩ := hbad
  have hgood (l : ℕ) (hl : k ≤ l) (j : ℕ) (hj : j < N * 2 ^ l) :
      ‖X (brownianDyadicGrid l (j + 1)) ω - X (brownianDyadicGrid l j) ω‖ ≤ (7 / 8 : ℝ) ^ l := by
    apply le_of_lt
    apply lt_of_not_ge
    intro hlarge
    apply hnot
    change ω ∈ ⋃ a : ℕ, fourthMomentDyadicBad X N (k + a)
    apply mem_iUnion.mpr
    refine ⟨l - k, ?_⟩
    rw [Nat.add_sub_of_le hl]
    exact mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨Finset.mem_range.mpr hj, hlarge⟩⟩
  exact not_lt_of_ge (fourthMoment_good_tail_modulus (fun t => X t ω) hcont N k s t
    (hs.trans_lt hTN) (ht.trans_lt hTN) hgood hst) hinc


/-- Exact adjacent dyadic time distance. -/
theorem fourthMoment_dyadic_grid_dist (k j : ℕ) :
    dist (brownianDyadicGrid k (j + 1)) (brownianDyadicGrid k j) = (1 / 2 : ℝ) ^ k := by
  rw [NNReal.dist_eq, brownianDyadicGrid_coe, brownianDyadicGrid_coe]
  push_cast
  rw [show ((j : ℝ) + 1) / 2 ^ k - (j : ℝ) / 2 ^ k = 1 / 2 ^ k by ring]
  rw [abs_of_nonneg (by positivity), one_div_pow]

/-- Full fourth increment moments imply the dyadic modulus estimate. -/
theorem fourthMoment_modulus_probability_global {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (X : Time → Ω → ℝ)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω)) (T : Time) (N : ℕ) (hTN : T < (N : Time))
    (C : ℝ) (hC : 0 ≤ C)
    (hi : ∀ s t : Time, Integrable (fun ω => (X t ω - X s ω) ^ 4) P)
    (hb : ∀ s t : Time, (∫ ω, (X t ω - X s ω) ^ 4 ∂P) ≤ C * dist s t ^ 2)
    (k : ℕ) :
    P (pathModulusBad X T ((1 / 2 : ℝ) ^ k) (15 * (7 / 8 : ℝ) ^ k)) ≤
      ENNReal.ofReal ((N : ℝ) * C * (2401 / 353 : ℝ) * (2048 / 2401 : ℝ) ^ k) := by
  apply fourthMoment_modulus_probability_of_dyadic P X hc T N hTN C hC
  · intro l j hj
    exact hi _ _
  · intro l j hj
    have h := hb (brownianDyadicGrid l j) (brownianDyadicGrid l (j + 1))
    rw [dist_comm, fourthMoment_dyadic_grid_dist] at h
    have hp : ((1 / 2 : ℝ) ^ l) ^ 2 = (1 / 4 : ℝ) ^ l := by
      rw [← pow_mul, Nat.mul_comm l 2, pow_mul]
      norm_num
    simpa only [hp] using h

/-- Clipping nonnegative time at a fixed horizon contracts distance. -/
theorem fourthMoment_dist_min_le (T s t : Time) :
    dist (min s T) (min t T) ≤ dist s t := by
  have h := (LipschitzWith.id.min_const (T : ℝ)).dist_le_mul (s : ℝ) (t : ℝ)
  simpa only [NNReal.dist_eq, NNReal.coe_min, Real.dist_eq, NNReal.coe_one, one_mul, id_eq] using h

/-- A deterministic change outside the time prefix does not change its
ordinary modulus bad event. -/
theorem pathModulusBad_congr_on {Ω : Type*} (X Y : Time → Ω → ℝ) (T : Time) (δ ε : ℝ)
    (hXY : ∀ t ≤ T, ∀ ω, X t ω = Y t ω) :
    pathModulusBad X T δ ε = pathModulusBad Y T δ ε := by
  ext ω
  constructor
  · rintro ⟨s, hs, t, ht, hst, hinc⟩
    refine ⟨s, hs, t, ht, hst, ?_⟩
    simpa only [hXY s hs ω, hXY t ht ω] using hinc
  · rintro ⟨s, hs, t, ht, hst, hinc⟩
    refine ⟨s, hs, t, ht, hst, ?_⟩
    simpa only [hXY s hs ω, hXY t ht ω] using hinc

/-- Quantitative modulus bound on `[0,T]` for the original, already a.e.
continuous paths. Only fourth increment moments on this prefix are required.
Clipping is used internally and leaves every original prefix value intact. -/
theorem fourthMoment_path_modulus_probability {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (Y : Time → Ω → ℝ) (T : Time)
    (hc : ∀ᵐ ω ∂P, ContinuousOn (fun t => Y t ω) (Icc 0 T))
    (N : ℕ) (hTN : T < (N : Time)) (C : ℝ) (hC : 0 ≤ C)
    (hi : ∀ s ≤ T, ∀ t ≤ T, Integrable (fun ω => (Y t ω - Y s ω) ^ 4) P)
    (hb : ∀ s ≤ T, ∀ t ≤ T, (∫ ω, (Y t ω - Y s ω) ^ 4 ∂P) ≤ C * dist s t ^ 2)
    (k : ℕ) :
    P (pathModulusBad Y T ((1 / 2 : ℝ) ^ k) (15 * (7 / 8 : ℝ) ^ k)) ≤
      ENNReal.ofReal ((N : ℝ) * C * (2401 / 353 : ℝ) * (2048 / 2401 : ℝ) ^ k) := by
  let X : Time → Ω → ℝ := fun t ω => Y (min t T) ω
  have hcX : ∀ᵐ ω ∂P, Continuous (fun t => X t ω) := hc.mono fun ω hω => by
    exact hω.comp_continuous (continuous_id.min continuous_const)
      (fun t => ⟨bot_le, min_le_right _ _⟩)
  have hiX (s t : Time) : Integrable (fun ω => (X t ω - X s ω) ^ 4) P :=
    hi _ (min_le_right _ _) _ (min_le_right _ _)
  have hbX (s t : Time) : (∫ ω, (X t ω - X s ω) ^ 4 ∂P) ≤ C * dist s t ^ 2 := by
    exact (hb _ (min_le_right _ _) _ (min_le_right _ _)).trans
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ dist_nonneg (fourthMoment_dist_min_le T s t) 2) hC)
  have h := fourthMoment_modulus_probability_global P X hcX T N hTN C hC hiX hbX k
  have he : pathModulusBad X T ((1 / 2 : ℝ) ^ k) (15 * (7 / 8 : ℝ) ^ k) =
      pathModulusBad Y T ((1 / 2 : ℝ) ^ k) (15 * (7 / 8 : ℝ) ^ k) :=
    pathModulusBad_congr_on X Y T _ _ (fun t ht ω => by dsimp only [X]; rw [min_eq_left ht])
  rwa [he] at h

/-- The uniform modulus-in-probability consequence of a common fourth-moment
bound. Both the index family and its finite measures may vary. This is the
analytic path-tightness ingredient; no Dyson increment estimate is assumed. -/
theorem uniform_path_modulus_in_probability_of_fourthMoment
    {ι Ω : Type*} [MeasurableSpace Ω] (P : ι → Measure Ω) [∀ i, IsFiniteMeasure (P i)]
    (Y : ι → Time → Ω → ℝ) (T : Time) (C : ℝ) (hC : 0 ≤ C)
    (hc : ∀ i, ∀ᵐ ω ∂P i, ContinuousOn (fun t => Y i t ω) (Icc 0 T))
    (hi : ∀ i, ∀ s ≤ T, ∀ t ≤ T, Integrable (fun ω => (Y i t ω - Y i s ω) ^ 4) (P i))
    (hb : ∀ i, ∀ s ≤ T, ∀ t ≤ T,
      (∫ ω, (Y i t ω - Y i s ω) ^ 4 ∂P i) ≤ C * dist s t ^ 2)
    (ε η : ℝ) (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ > 0, ∀ i, P i (pathModulusBad (Y i) T δ ε) < ENNReal.ofReal η := by
  obtain ⟨N, hN⟩ := exists_nat_gt (T : ℝ)
  have hTN : T < (N : Time) := hN
  have hsmall : ∀ᶠ k : ℕ in atTop, 15 * (7 / 8 : ℝ) ^ k < ε := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (7 / 8 : ℝ))
      (by norm_num)).const_mul (15 : ℝ)
    have h' : Tendsto (fun k : ℕ => 15 * (7 / 8 : ℝ) ^ k) atTop (𝓝 0) := by simpa only [mul_zero] using h
    exact h'.eventually (gt_mem_nhds hε)
  have hprob : ∀ᶠ k : ℕ in atTop,
      (N : ℝ) * C * (2401 / 353 : ℝ) * (2048 / 2401 : ℝ) ^ k < η := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (2048 / 2401 : ℝ))
      (by norm_num)).const_mul ((N : ℝ) * C * (2401 / 353 : ℝ))
    have h' : Tendsto (fun k : ℕ => (N : ℝ) * C * (2401 / 353 : ℝ) * (2048 / 2401 : ℝ) ^ k)
        atTop (𝓝 0) := by simpa only [mul_zero] using h
    exact h'.eventually (gt_mem_nhds hη)
  obtain ⟨k, hk, hkprob⟩ := (hsmall.and hprob).exists
  refine ⟨(1 / 2 : ℝ) ^ k, by positivity, fun i => ?_⟩
  have hincl : pathModulusBad (Y i) T ((1 / 2 : ℝ) ^ k) ε ⊆
      pathModulusBad (Y i) T ((1 / 2 : ℝ) ^ k) (15 * (7 / 8 : ℝ) ^ k) := by
    rintro ω ⟨s, hs, t, ht, hst, hinc⟩
    exact ⟨s, hs, t, ht, hst, hk.trans hinc⟩
  exact lt_of_le_of_lt ((measure_mono hincl).trans
    (fourthMoment_path_modulus_probability (P i) (Y i) T (hc i) N hTN C hC (hi i) (hb i) k))
    ((ENNReal.ofReal_lt_ofReal_iff hη).mpr hkprob)


/-- Uniform modulus control persists at every smaller time scale. -/
theorem uniform_path_modulus_in_probability_downward_of_fourthMoment
    {ι Ω : Type*} [MeasurableSpace Ω] (P : ι → Measure Ω) [∀ i, IsFiniteMeasure (P i)]
    (Y : ι → Time → Ω → ℝ) (T : Time) (C : ℝ) (hC : 0 ≤ C)
    (hc : ∀ i, ∀ᵐ ω ∂P i, ContinuousOn (fun t => Y i t ω) (Icc 0 T))
    (hi : ∀ i, ∀ s ≤ T, ∀ t ≤ T, Integrable (fun ω => (Y i t ω - Y i s ω) ^ 4) (P i))
    (hb : ∀ i, ∀ s ≤ T, ∀ t ≤ T,
      (∫ ω, (Y i t ω - Y i s ω) ^ 4 ∂P i) ≤ C * dist s t ^ 2)
    (ε η : ℝ) (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ > 0, ∀ r ≤ δ, ∀ i, P i (pathModulusBad (Y i) T r ε) < ENNReal.ofReal η := by
  obtain ⟨δ, hδ, hprob⟩ := uniform_path_modulus_in_probability_of_fourthMoment P Y T C hC hc hi hb ε η hε hη
  refine ⟨δ, hδ, fun r hr i => lt_of_le_of_lt (measure_mono ?_) (hprob i)⟩
  rintro ω ⟨s, hs, t, ht, hst, hinc⟩
  exact ⟨s, hs, t, ht, hst.trans_le hr, hinc⟩

/-- Real-valued probability form of the uniform modulus consequence. -/
theorem uniform_path_modulus_real_probability_of_fourthMoment
    {ι Ω : Type*} [MeasurableSpace Ω] (P : ι → Measure Ω) [∀ i, IsFiniteMeasure (P i)]
    (Y : ι → Time → Ω → ℝ) (T : Time) (C : ℝ) (hC : 0 ≤ C)
    (hc : ∀ i, ∀ᵐ ω ∂P i, ContinuousOn (fun t => Y i t ω) (Icc 0 T))
    (hi : ∀ i, ∀ s ≤ T, ∀ t ≤ T, Integrable (fun ω => (Y i t ω - Y i s ω) ^ 4) (P i))
    (hb : ∀ i, ∀ s ≤ T, ∀ t ≤ T,
      (∫ ω, (Y i t ω - Y i s ω) ^ 4 ∂P i) ≤ C * dist s t ^ 2)
    (ε η : ℝ) (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ > 0, ∀ r ≤ δ, ∀ i, (P i).real (pathModulusBad (Y i) T r ε) < η := by
  obtain ⟨δ, hδ, hprob⟩ := uniform_path_modulus_in_probability_downward_of_fourthMoment
    P Y T C hC hc hi hb ε η hε hη
  refine ⟨δ, hδ, fun r hr i => ?_⟩
  have h := (ENNReal.toReal_lt_toReal (measure_ne_top (P i) _) ENNReal.ofReal_ne_top).mpr (hprob r hr i)
  simpa only [measureReal_def, ENNReal.toReal_ofReal hη.le] using h

end
end InfiniteDyson
