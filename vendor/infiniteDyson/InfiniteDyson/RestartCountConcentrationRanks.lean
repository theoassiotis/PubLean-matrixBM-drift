module

public import InfiniteDyson.RestartCountConcentrationPacking

/-! Ordered rank spacing and crossing in Assiotis–Li,
arXiv:2609.26386v1, Lemma 6.11, (6.8)–(6.9). -/

@[expose] public section
open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology
namespace InfiniteDyson
noncomputable section

def FiniteMeanPacking {n : ℕ} (m : Fin n → ℝ) (α D : ℝ) : Prop :=
  ∀ x d : ℝ, 0 ≤ d → (finiteMeanIntervalCount m (x-d) (x+d) : ℝ) ≤
    D*(1+|x|^α)*(d+1)^(1+α)

/-- The r-th mean above a threshold must be separated by the packing
scale in (6.8). No strict separation between different means is needed. -/
theorem mean_rank_right_spacing {n : ℕ} {m : Fin n → ℝ} {α D : ℝ}
    (hm : Monotone m) (hpack : FiniteMeanPacking m α D) (hα : 0 ≤ α) (hD : 0 < D)
    (x : ℝ) (j : Fin n) (hj : finiteCumulativeCount m x ≤ j.val) :
    (((j.val+1-finiteCumulativeCount m x : ℕ) : ℝ)/(D*(1+|x|^α)))^((1+α)⁻¹) ≤ m j-x+1 := by
  classical
  let S := Finset.univ.filter (fun i => m i ≤ x)
  let A := Finset.Iic j \ S
  have hx : x < m j := lt_coordinate_of_finiteCumulativeCount_le hm j hj
  have hsub : A ⊆ Finset.univ.filter (fun i => m i ∈ Icc (x-(m j-x)) (x+(m j-x))) := by
    intro i hi
    obtain ⟨hij, hiS⟩ := Finset.mem_sdiff.mp hi
    have hmi : x < m i := lt_of_not_ge (fun h => hiS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    have hmi' := hm (Finset.mem_Iic.mp hij)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨by linarith, by linarith⟩⟩
  have hcard : j.val+1-finiteCumulativeCount m x ≤ A.card := by
    have hc := Finset.card_le_card (Finset.inter_subset_right (s₁ := Finset.Iic j) (s₂ := S))
    have he := Finset.card_sdiff_add_card_inter (Finset.Iic j) S
    have hjcard : (Finset.Iic j).card = j.val+1 := Fin.card_Iic j
    change j.val+1-S.card ≤ A.card
    dsimp [A]
    omega
  have hp := hpack x (m j-x) (by linarith)
  have hc' : ((j.val+1-finiteCumulativeCount m x : ℕ) : ℝ) ≤
      D*(1+|x|^α)*(m j-x+1)^(1+α) :=
    le_trans (by exact_mod_cast hcard.trans (Finset.card_le_card hsub)) hp
  apply (Real.rpow_inv_le_iff_of_pos (by positivity) (by linarith) (by linarith : 0 < 1+α)).mpr
  exact (div_le_iff₀ (mul_pos hD (by positivity))).mpr (by nlinarith [hc'])

theorem mean_rank_left_spacing {n : ℕ} {m : Fin n → ℝ} {α D : ℝ}
    (hm : Monotone m) (hpack : FiniteMeanPacking m α D) (hα : 0 ≤ α) (hD : 0 < D)
    (x : ℝ) (j : Fin n) (hj : j.val < finiteCumulativeCount m x) :
    (((finiteCumulativeCount m x-j.val : ℕ) : ℝ)/(D*(1+|x|^α)))^((1+α)⁻¹) ≤ x-m j+1 := by
  classical
  let S := Finset.univ.filter (fun i => m i ≤ x)
  let A := S \ Finset.Iio j
  have hx : m j ≤ x := coordinate_le_of_lt_finiteCumulativeCount hm j hj
  have hsub : A ⊆ Finset.univ.filter (fun i => m i ∈ Icc (x-(x-m j)) (x+(x-m j))) := by
    intro i hi
    obtain ⟨hiS, hij⟩ := Finset.mem_sdiff.mp hi
    have hmi := (Finset.mem_filter.mp hiS).2
    have hji : j ≤ i := le_of_not_gt (fun h => hij (Finset.mem_Iio.mpr h))
    have hmi' := hm hji
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨by linarith, by linarith⟩⟩
  have hcard : finiteCumulativeCount m x-j.val ≤ A.card := by
    have hc := Finset.card_le_card (Finset.inter_subset_right (s₁ := S) (s₂ := Finset.Iio j))
    have he := Finset.card_sdiff_add_card_inter S (Finset.Iio j)
    have hjcard : (Finset.Iio j).card = j.val := Fin.card_Iio j
    change S.card-j.val ≤ A.card
    dsimp [A]
    omega
  have hp := hpack x (x-m j) (by linarith)
  have hc' : ((finiteCumulativeCount m x-j.val : ℕ) : ℝ) ≤
      D*(1+|x|^α)*(x-m j+1)^(1+α) :=
    le_trans (by exact_mod_cast hcard.trans (Finset.card_le_card hsub)) hp
  apply (Real.rpow_inv_le_iff_of_pos (by positivity) (by linarith) (by linarith : 0 < 1+α)).mpr
  exact (div_le_iff₀ (mul_pos hD (by positivity))).mpr (by nlinarith [hc'])

/-- The elementary adjustment of the small-distance regime in (6.9). -/
theorem gaussian_tail_le_stretched_rank {a u d : ℝ}
    (ha : 0 < a) (hu : 0 ≤ u) (hd : 0 ≤ d) (hspace : u ≤ d+1) :
    2*Real.exp (-(d^2)/a) ≤ (2*Real.exp (1/a))*Real.exp (-(u^2)/(2*a)) := by
  have hs : u^2 ≤ 2*d^2+2 := by nlinarith [sq_nonneg (d-1)]
  have he : -(d^2)/a ≤ 1/a-(u^2)/(2*a) := by
    apply (mul_le_mul_iff_left₀ (show 0 < 2*a by positivity)).mp
    field_simp
    nlinarith
  calc
    _ ≤ 2*Real.exp (1/a-(u^2)/(2*a)) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (by norm_num)
    _ = _ := by rw [Real.exp_sub, neg_div, Real.exp_neg]; ring

theorem finiteCumulativeCount_le_dimension {n : ℕ} (x : Fin n → ℝ) (z : ℝ) :
    finiteCumulativeCount x z ≤ n := by
  classical
  exact (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (by simp)

/-- The ordered mean coordinates retain the coordinatewise order. -/
theorem finite_coordinate_means_monotone
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ} {X : Fin n → Ω → ℝ}
    (hi : ∀ j, Integrable (X j) μ) (ho : ∀ᵐ ω ∂μ, Monotone (fun j => X j ω)) :
    Monotone (fun j => ∫ ω, X j ω ∂μ) := by
  intro i j hij
  exact integral_mono_ae (hi i) (hi j) (ho.mono (fun _ h => h hij))

/-- Upper count-rank tail from exactly the source coordinate estimate. -/
theorem finite_cumulative_upper_rank_tail
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ} {X : Fin n → Ω → ℝ}
    {a α D : ℝ} (ha : 0 < a) (hα : 0 ≤ α) (hD : 0 < D)
    (hsg : FiniteCoordinateSubGaussian μ X a)
    (hi : ∀ j, Integrable (X j) μ) (ho : ∀ᵐ ω ∂μ, Monotone (fun j => X j ω))
    (hpack : FiniteMeanPacking (fun j => ∫ ω, X j ω ∂μ) α D)
    (x : ℝ) (k : ℕ) (hk : 1 ≤ k) :
    μ {ω | finiteCumulativeCount (fun j => ∫ ω, X j ω ∂μ) x+k ≤
      finiteCumulativeCount (fun j => X j ω) x} ≤
      ENNReal.ofReal ((2*Real.exp (1/a))*Real.exp
        (-((((k:ℝ)/(D*(1+|x|^α)))^((1+α)⁻¹))^2)/(2*a))) := by
  let m := fun j => ∫ ω, X j ω ∂μ
  let J := finiteCumulativeCount m x
  have hm : Monotone m := finite_coordinate_means_monotone hi ho
  by_cases hkn : J+k ≤ n
  · let j : Fin n := ⟨J+k-1, by omega⟩
    have hj : J ≤ j.val := by dsimp [j]; omega
    have hx : x < m j := lt_coordinate_of_finiteCumulativeCount_le hm j hj
    have hspace := mean_rank_right_spacing hm hpack hα hD x j hj
    have he : j.val+1-J = k := by dsimp [j]; omega
    rw [he] at hspace
    have hsub : μ {ω | J+k ≤ finiteCumulativeCount (fun j => X j ω) x} ≤
        μ {ω | m j-x ≤ |X j ω-m j|} := by
      apply measure_mono_ae
      filter_upwards [ho] with ω hω hcount
      have hjF : j.val < finiteCumulativeCount (fun j => X j ω) x := by dsimp [j]; omega
      have hXx := coordinate_le_of_lt_finiteCumulativeCount hω j hjF
      have hh := neg_le_abs (X j ω-m j)
      change m j-x ≤ |X j ω-m j|
      linarith
    exact hsub.trans ((hsg j (m j-x) (by linarith)).trans (ENNReal.ofReal_le_ofReal
      (gaussian_tail_le_stretched_rank ha (by positivity) (by linarith) hspace)))
  · have he : {ω | J+k ≤ finiteCumulativeCount (fun j => X j ω) x} = ∅ := by
      ext ω
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      exact fun h => hkn (h.trans (finiteCumulativeCount_le_dimension _ _))
    change μ {ω | J+k ≤ finiteCumulativeCount (fun j => X j ω) x} ≤ _
    rw [he, measure_empty]
    exact bot_le

/-- Lower count-rank tail, retaining the opposite endpoint convention. -/
theorem finite_cumulative_lower_rank_tail
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ} {X : Fin n → Ω → ℝ}
    {a α D : ℝ} (ha : 0 < a) (hα : 0 ≤ α) (hD : 0 < D)
    (hsg : FiniteCoordinateSubGaussian μ X a)
    (hi : ∀ j, Integrable (X j) μ) (ho : ∀ᵐ ω ∂μ, Monotone (fun j => X j ω))
    (hpack : FiniteMeanPacking (fun j => ∫ ω, X j ω ∂μ) α D)
    (x : ℝ) (k : ℕ) (hk : 1 ≤ k) :
    μ {ω | finiteCumulativeCount (fun j => X j ω) x+k ≤
      finiteCumulativeCount (fun j => ∫ ω, X j ω ∂μ) x} ≤
      ENNReal.ofReal ((2*Real.exp (1/a))*Real.exp
        (-((((k:ℝ)/(D*(1+|x|^α)))^((1+α)⁻¹))^2)/(2*a))) := by
  let m := fun j => ∫ ω, X j ω ∂μ
  let J := finiteCumulativeCount m x
  have hm : Monotone m := finite_coordinate_means_monotone hi ho
  by_cases hkJ : k ≤ J
  · have hJn : J ≤ n := finiteCumulativeCount_le_dimension m x
    let j : Fin n := ⟨J-k, by omega⟩
    have hj : j.val < J := by dsimp [j]; omega
    have hx : m j ≤ x := coordinate_le_of_lt_finiteCumulativeCount hm j hj
    have hspace := mean_rank_left_spacing hm hpack hα hD x j hj
    have he : J-j.val = k := by dsimp [j]; omega
    rw [he] at hspace
    have hsub : μ {ω | finiteCumulativeCount (fun j => X j ω) x+k ≤ J} ≤
        μ {ω | x-m j ≤ |X j ω-m j|} := by
      apply measure_mono_ae
      filter_upwards [ho] with ω hω hcount
      have hjF : finiteCumulativeCount (fun j => X j ω) x ≤ j.val := by dsimp [j]; omega
      have hXx := lt_coordinate_of_finiteCumulativeCount_le hω j hjF
      have hh := le_abs_self (X j ω-m j)
      change x-m j ≤ |X j ω-m j|
      linarith
    exact hsub.trans ((hsg j (x-m j) (by linarith)).trans (ENNReal.ofReal_le_ofReal
      (gaussian_tail_le_stretched_rank ha (by positivity) (by linarith) hspace)))
  · have he : {ω | finiteCumulativeCount (fun j => X j ω) x+k ≤ J} = ∅ := by
      ext ω
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      omega
    change μ {ω | finiteCumulativeCount (fun j => X j ω) x+k ≤ J} ≤ _
    rw [he, measure_empty]
    exact bot_le

/-- The actual two-sided cumulative-count tail (6.9), at every real
threshold. The exponent is left as the square of the rank scale to make
the normalization and the treatment of small thresholds explicit. -/
theorem finite_cumulative_count_stretched_tail
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} {X : Fin n → Ω → ℝ} {a α D : ℝ}
    (ha : 0 < a) (hα : 0 ≤ α) (hD : 0 < D)
    (hsg : FiniteCoordinateSubGaussian μ X a)
    (hi : ∀ j, Integrable (X j) μ) (ho : ∀ᵐ ω ∂μ, Monotone (fun j => X j ω))
    (hpack : FiniteMeanPacking (fun j => ∫ ω, X j ω ∂μ) α D)
    (x r : ℝ) (hr : 0 ≤ r) :
    μ {ω | r ≤ |(finiteCumulativeCount (fun j => X j ω) x : ℝ)-
      (finiteCumulativeCount (fun j => ∫ ω, X j ω ∂μ) x : ℝ)|} ≤
      ENNReal.ofReal ((4*Real.exp (1/a))*Real.exp
        (-(((r/(D*(1+|x|^α)))^((1+α)⁻¹))^2)/(2*a))) := by
  let J := finiteCumulativeCount (fun j => ∫ ω, X j ω ∂μ) x
  let F := fun ω => finiteCumulativeCount (fun j => X j ω) x
  have hA : 0 < D*(1+|x|^α) := mul_pos hD (by positivity)
  have he : 1 ≤ Real.exp (1/a) := Real.one_le_exp (by positivity)
  by_cases hr0 : r = 0
  · subst r
    simpa only [zero_div, Real.zero_rpow (by positivity : (1+α)⁻¹ ≠ 0), ne_eq,
      zero_pow (by decide : (2:ℕ) ≠ 0), neg_zero, Real.exp_zero, mul_one] using
      (prob_le_one : μ _ ≤ 1).trans (show (1:ℝ≥0∞) ≤ ENNReal.ofReal (4*Real.exp (1/a)) from
        ENNReal.one_le_ofReal.mpr (by linarith))
  have hrpos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
  let k := ⌈r⌉₊
  have hk : 1 ≤ k := Nat.one_le_ceil_iff.mpr hrpos
  have hsub : {ω | r ≤ |(F ω:ℝ)-(J:ℝ)|} ⊆
      {ω | J+k ≤ F ω} ∪ {ω | F ω+k ≤ J} := by
    intro ω hω
    change r ≤ |(F ω:ℝ)-(J:ℝ)| at hω
    by_cases hF : J ≤ F ω
    · have hh : (F ω:ℝ)-(J:ℝ) = ((F ω-J : ℕ):ℝ) := by rw [Nat.cast_sub hF]
      rw [hh, abs_of_nonneg (Nat.cast_nonneg _)] at hω
      have hc : k ≤ F ω-J := Nat.ceil_le.mpr hω
      apply Or.inl
      change J+k ≤ F ω
      omega
    · have hF' : F ω ≤ J := le_of_not_ge hF
      have hh : (F ω:ℝ)-(J:ℝ) = -((J-F ω : ℕ):ℝ) := by rw [Nat.cast_sub hF']; ring
      rw [hh, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)] at hω
      have hc : k ≤ J-F ω := Nat.ceil_le.mpr hω
      apply Or.inr
      change F ω+k ≤ J
      omega
  have hu := finite_cumulative_upper_rank_tail ha hα hD hsg hi ho hpack x k hk
  have hl := finite_cumulative_lower_rank_tail ha hα hD hsg hi ho hpack x k hk
  let U := (((k:ℝ)/(D*(1+|x|^α)))^((1+α)⁻¹))
  let V := ((r/(D*(1+|x|^α)))^((1+α)⁻¹))
  have hVU : V ≤ U := Real.rpow_le_rpow (by positivity)
    (div_le_div_of_nonneg_right (Nat.le_ceil r) hA.le) (by positivity)
  have hexp : Real.exp (-(U^2)/(2*a)) ≤ Real.exp (-(V^2)/(2*a)) := by
    apply Real.exp_le_exp.mpr
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith [Real.rpow_nonneg (show 0 ≤ r/(D*(1+|x|^α)) by positivity) ((1+α)⁻¹)]
  calc
    _ ≤ μ ({ω | J+k ≤ F ω} ∪ {ω | F ω+k ≤ J}) := measure_mono hsub
    _ ≤ μ {ω | J+k ≤ F ω} + μ {ω | F ω+k ≤ J} := measure_union_le _ _
    _ ≤ ENNReal.ofReal ((2*Real.exp (1/a))*Real.exp (-(U^2)/(2*a))) +
        ENNReal.ofReal ((2*Real.exp (1/a))*Real.exp (-(U^2)/(2*a))) := add_le_add hu hl
    _ = ENNReal.ofReal ((4*Real.exp (1/a))*Real.exp (-(U^2)/(2*a))) := by
      rw [← ENNReal.ofReal_add (mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le)
        (Real.exp_pos _).le) (mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le)
        (Real.exp_pos _).le)]
      congr 1
      ring
    _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hexp (by positivity))

end
end InfiniteDyson
