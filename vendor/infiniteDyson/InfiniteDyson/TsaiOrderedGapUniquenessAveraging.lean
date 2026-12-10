module

public import InfiniteDyson.TsaiOrderedGapUniquenessFlux
public import InfiniteDyson.TsaiOrderedGapUniquenessAnchors
public import Mathlib.NumberTheory.Harmonic.Bounds

/-! Averaged short-range flux for Tsai arXiv:1405.6692v3, Lemma 4.1(b).
Each gap contributes to at most `n` intervals of length `n`, so summing
before selecting an endpoint costs only the harmonic factor. -/

@[expose] public section
open Filter Finset Set MeasureTheory
open scoped BigOperators NNReal Topology

namespace InfiniteDyson

noncomputable section

private theorem intervalGapMass_eq_range (f : ℤ → ℝ) (i : ℤ) (n : ℕ) :
    intervalGapMass f i (i + (n : ℤ)) = ∑ k ∈ Finset.range n, f (i + (k : ℤ)) := by
  unfold intervalGapMass
  symm
  apply Finset.sum_bij (fun (k : ℕ) _ => i + (k : ℤ))
  · intro k hk
    simp only [Finset.mem_range, Finset.mem_Ico] at *
    omega
  · intro k _ l _ hkl
    omega
  · intro j hj
    simp only [Finset.mem_Ico] at hj
    refine ⟨(j - i).toNat, ?_, ?_⟩
    · simp only [Finset.mem_range]
      omega
    · omega
  · intro _ _
    rfl

/-- At a fixed separation `n`, a positive gap contributes at most `n` times
when summing over every allowed starting label in the ambient interval. -/
theorem sum_intervalGapMass_le_card_mul_total {f : ℤ → ℝ} (hf : ∀ i, 0 ≤ f i)
    (G : Finset ℤ) {a b : ℤ} (n : ℕ)
    (hG : ∀ i ∈ G, a ≤ i ∧ i + (n : ℤ) ≤ b) :
    (∑ i ∈ G, intervalGapMass f i (i + (n : ℤ))) ≤ (n : ℝ) * intervalGapMass f a b := by
  simp_rw [intervalGapMass_eq_range]
  rw [Finset.sum_comm]
  have hterm (k : ℕ) (hk : k ∈ Finset.range n) :
      (∑ i ∈ G, f (i + (k : ℤ))) ≤ intervalGapMass f a b := by
    let e : ℤ ↪ ℤ := ⟨fun i => i + (k : ℤ), fun i j hij => by
      change i + (k : ℤ) = j + (k : ℤ) at hij
      omega⟩
    have hSub : G.map e ⊆ Finset.Ico a b := by
      intro j hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
      obtain ⟨hai, hib⟩ := hG i hi
      change i + (k : ℤ) ∈ Finset.Ico a b
      simp only [Finset.mem_Ico, Finset.mem_range] at *
      omega
    unfold intervalGapMass
    rw [show (∑ i ∈ G, f (i + (k : ℤ))) = ∑ j ∈ G.map e, f j from (Finset.sum_map G e f).symm]
    exact Finset.sum_le_sum_of_subset_of_nonneg hSub (fun j _ _ => hf j)
  exact (Finset.sum_le_sum hterm).trans_eq (by simp [nsmul_eq_mul])

private theorem tsaiOrdered_short_flux_eq_offsets (x y : ℤ → ℝ)
    {i : ℤ} (hi : 0 ≤ i) (R : ℕ) :
    (∑ j ∈ Finset.Ioc i (R : ℤ), tsaiOrderedFluxTerm x y i j) =
      ∑ n ∈ Finset.Icc 1 R, if i + (n : ℤ) ≤ R then tsaiOrderedFluxTerm x y i (i + n) else 0 := by
  rw [← Finset.sum_filter]
  symm
  apply Finset.sum_bij (fun (n : ℕ) _ => i + (n : ℤ))
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at *
    omega
  · intro n _ n' _ heq
    omega
  · intro j hj
    simp only [Finset.mem_Ioc] at hj
    refine ⟨(j - i).toNat, ?_, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  · intro _ _
    rfl

private theorem tsaiOrdered_flux_term_le_of_lower_mass {l u : ℤ → ℝ}
    (hl : ∀ k, 0 < l k) (hle : ∀ k, l k ≤ u k)
    {i : ℤ} {n : ℕ} (hn : 0 < n) {c : ℝ} (hc : 0 < c)
    (hlo : c * (n : ℝ) ≤ intervalGapMass l i (i + (n : ℤ))) :
    tsaiOrderedFluxTerm (gapPrimitive l) (gapPrimitive u) i (i + (n : ℤ)) ≤
      ((c⁻¹)^2 * ((n : ℝ)⁻¹)^2) * tsaiOrderedGapExcess l u i (i + (n : ℤ)) := by
  have hi : i ≤ i + (n : ℤ) := by omega
  rw [tsaiOrderedFluxTerm_eq_mass (fun k => (hl k).le) (fun k => (hl k).le.trans (hle k)) hi,
    tsaiOrderedGapExcess_eq_sub]
  let a := intervalGapMass l i (i + (n : ℤ))
  let b := intervalGapMass u i (i + (n : ℤ))
  have hpos : 0 < c * (n : ℝ) := mul_pos hc (Nat.cast_pos.mpr hn)
  have ha : 0 < a := hpos.trans_le hlo
  have hab : a ≤ b := Finset.sum_le_sum fun k _ => hle k
  have hb : 0 < b := ha.trans_le hab
  have hden : (c * (n : ℝ)) ^ 2 ≤ a * b := by
    rw [pow_two]
    exact mul_le_mul hlo (hlo.trans hab) hpos.le ha.le
  change a⁻¹ - b⁻¹ ≤ ((c⁻¹)^2 * ((n : ℝ)⁻¹)^2) * (b - a)
  calc
    _ = (b - a) / (a * b) := by field_simp
    _ ≤ (b - a) / (c * (n : ℝ)) ^ 2 := div_le_div_of_nonneg_left (sub_nonneg.mpr hab)
      (by positivity) hden
    _ = _ := by rw [div_eq_mul_inv, mul_pow, mul_inv_rev, inv_pow, inv_pow]; ring

/-- Averaging the short interactions before choosing the anchor gives the
harmonic bound in terms of just the entire gap excess of the interval. -/
theorem sum_tsaiOrdered_short_flux_le {l u : ℤ → ℝ} (hl : ∀ k, 0 < l k)
    (hle : ∀ k, l k ≤ u k) (G : Finset ℤ) {R : ℕ} (hG : ∀ i ∈ G, 0 ≤ i)
    {c : ℝ} (hc : 0 < c)
    (hlo : ∀ i ∈ G, ∀ j ∈ Finset.Ioc i (R : ℤ),
      c * ((j - i : ℤ) : ℝ) ≤ intervalGapMass l i j) :
    (∑ i ∈ G, ∑ j ∈ Finset.Ioc i (R : ℤ), tsaiOrderedFluxTerm (gapPrimitive l) (gapPrimitive u) i j) ≤
      (c⁻¹)^2 * (harmonic R : ℝ) * tsaiOrderedGapExcess l u 0 R := by
  let E := tsaiOrderedGapExcess l u
  let v : ℕ → ℝ := fun n => (c⁻¹)^2 * ((n : ℝ)⁻¹)^2
  let f : ℤ → ℝ := fun i => u i - l i
  have hf (i : ℤ) : 0 ≤ f i := sub_nonneg.mpr (hle i)
  calc
    _ = ∑ i ∈ G, ∑ n ∈ Finset.Icc 1 R, if i + (n : ℤ) ≤ R then
        tsaiOrderedFluxTerm (gapPrimitive l) (gapPrimitive u) i (i + n) else 0 := by
      exact Finset.sum_congr rfl fun i hi => tsaiOrdered_short_flux_eq_offsets _ _ (hG i hi) R
    _ ≤ ∑ i ∈ G, ∑ n ∈ Finset.Icc 1 R, if i + (n : ℤ) ≤ R then
        v n * E i (i + n) else 0 := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro n hn
      split_ifs with h
      · have hn₀ : 0 < n := (Finset.mem_Icc.mp hn).1
        have hmem : i + (n : ℤ) ∈ Finset.Ioc i (R : ℤ) := by
          simp only [Finset.mem_Ioc]
          omega
        have hh := hlo i hi _ hmem
        simp only [add_sub_cancel_left, Int.cast_natCast] at hh
        exact tsaiOrdered_flux_term_le_of_lower_mass hl hle hn₀ hc hh
      · exact le_rfl
    _ = ∑ n ∈ Finset.Icc 1 R, v n * (∑ i ∈ G.filter (fun i => i + (n : ℤ) ≤ R), E i (i + n)) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro n _
      rw [← Finset.sum_filter, Finset.mul_sum]
    _ ≤ ∑ n ∈ Finset.Icc 1 R, v n * ((n : ℝ) * E 0 R) := by
      apply Finset.sum_le_sum
      intro n _
      apply mul_le_mul_of_nonneg_left _ (by dsimp [v]; positivity)
      exact sum_intervalGapMass_le_card_mul_total hf _ n (fun i hi =>
        ⟨hG i (Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2⟩)
    _ = _ := by
      rw [harmonic_eq_sum_Icc, Rat.cast_sum, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro n hn
      have hn₀ : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (Finset.mem_Icc.mp hn).1
      push_cast
      dsimp only [v, E]
      field_simp


/-- A right boundary flux is bounded by its finite short piece and the
power-series majorant for its far tail. -/
theorem tsaiOrderedRightFlux_le_short_add_tail {x y : ℤ → ℝ} {κ ρ D C : ℝ}
    (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hρ : 0 < ρ) (hD : 0 ≤ D) (hC : 0 ≤ C)
    (hX : ∀ k, |x k - x 0 - ρ * (k : ℝ)| ≤ D * |(k : ℝ)| ^ (1 - κ))
    (hY : ∀ k, |y k - y 0 - ρ * (k : ℝ)| ≤ D * |(k : ℝ)| ^ (1 - κ))
    {i : ℤ} (K : ℕ) (hi : i ≤ K)
    (hFar : ∀ j > (K : ℤ), |tsaiOrderedFluxTerm x y i j| ≤ C * |(j : ℝ)| ^ (-1 - κ)) :
    tsaiOrderedRightFlux x y i ≤
      (∑ j ∈ Finset.Ioc i (K : ℤ), tsaiOrderedFluxTerm x y i j) + C * driftTailMajorant κ K := by
  let S := Finset.Ioc i (K : ℤ)
  let near : ℤ → ℝ := fun j => if j ∈ S then tsaiOrderedFluxTerm x y i j else 0
  let far : ℤ → ℝ := fun j => if (K : ℤ) < j then tsaiOrderedFluxTerm x y i j else 0
  have hnearZero (j : ℤ) (hj : j ∉ S) : near j = 0 := ite_eq_right hj
  have hnear : Summable near := summable_of_ne_finset_zero hnearZero
  have hfar : Summable far := summable_tsaiOrdered_flux_mask hκ hκ₁ hρ hD hX hY i ((K : ℤ) < ·)
  have heq : (fun j : ℤ => if i < j then tsaiOrderedFluxTerm x y i j else 0) = fun j => near j + far j := by
    funext j
    dsimp [near, far, S]
    by_cases h : (K : ℤ) < j
    · have h1 : j ∉ Finset.Ioc i (K : ℤ) := fun hj => h.not_ge (Finset.mem_Ioc.mp hj).2
      rw [ite_eq_left (hi.trans_lt h), ite_eq_left h, ite_eq_right h1, zero_add]
    · by_cases h1 : i < j
      · have h2 : j ∈ Finset.Ioc i (K : ℤ) := Finset.mem_Ioc.mpr ⟨h1, le_of_not_gt h⟩
        rw [ite_eq_left h1, ite_eq_left h2, ite_eq_right h, add_zero]
      · have h2 : j ∉ Finset.Ioc i (K : ℤ) := fun hj => h1 (Finset.mem_Ioc.mp hj).1
        rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h, zero_add]
  unfold tsaiOrderedRightFlux
  rw [heq, hnear.tsum_add hfar, tsum_eq_sum hnearZero]
  have hEq : (∑ j ∈ S, near j) = ∑ j ∈ S, tsaiOrderedFluxTerm x y i j :=
    Finset.sum_congr rfl fun j hj => ite_eq_left hj
  rw [hEq]
  apply add_le_add le_rfl
  rw [driftTailMajorant, ← tsum_mul_left]
  apply Summable.tsum_le_tsum _ hfar ((summable_driftTailMajorant_terms hκ K).mul_left C)
  intro j
  by_cases hj : (K : ℤ) < j
  · have hj' : j ∉ labelBlock K := by
      intro h
      exact hj.not_ge (Finset.mem_Icc.mp h).2
    simp only [far, ite_eq_left hj, ite_eq_left hj']
    exact (le_abs_self _).trans (hFar j hj)
  · rw [show far j = 0 from ite_eq_right hj]
    split_ifs <;> positivity

private theorem harmonic_mul_nat_rpow_neg_tendsto {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun n : ℕ => (harmonic (3 * n) : ℝ) * (n : ℝ) ^ (-κ)) atTop (𝓝 0) := by
  have hPower := (tendsto_rpow_neg_atTop hκ).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hLog : Tendsto (fun n : ℕ => Real.log (n : ℝ) * (n : ℝ) ^ (-κ)) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_atTop hκ).tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    apply h.congr'
    exact Eventually.of_forall fun n => by
      change Real.log (n : ℝ) / (n : ℝ) ^ κ = Real.log (n : ℝ) * (n : ℝ) ^ (-κ)
      rw [Real.rpow_neg (Nat.cast_nonneg _) κ, div_eq_mul_inv]
  have h := (hPower.const_mul (1 + Real.log 3)).add hLog
  simp only [mul_zero, add_zero] at h
  refine squeeze_zero' (Eventually.of_forall (fun n => mul_nonneg ?_ (by positivity))) ?_ h
  · have hnn : (0 : ℚ) ≤ harmonic (3 * n) := by
      rw [harmonic_eq_sum_Icc]
      exact Finset.sum_nonneg fun i _ => inv_nonneg.mpr (Nat.cast_nonneg i)
    exact_mod_cast hnn
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hbound := harmonic_le_one_add_log (3 * n)
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) hn'.ne'] at hbound
    calc
      _ ≤ (1 + (Real.log 3 + Real.log (n : ℝ))) * (n : ℝ) ^ (-κ) :=
        mul_le_mul_of_nonneg_right hbound (by positivity)
      _ = _ := by
        change _ = (1 + Real.log 3) * (n : ℝ) ^ (-κ) + Real.log (n : ℝ) * (n : ℝ) ^ (-κ)
        ring


/-- On a short window with the checked annulus displacement bound, the
integrated right flux is arbitrarily small at arbitrarily distant labels.
Integrating the averaged bound combines both parts of Tsai's Lemma 4.1. -/
theorem exists_tsaiOrdered_negligible_right_flux
    {L U : Time → ℤ → ℝ} {κ ρ p : ℝ}
    (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hρ : 0 < ρ) (hp : 1 < p)
    (hL : RegularGapPath κ ρ p (fun t => gapPrimitive (L t)))
    (hU : RegularGapPath κ ρ p (fun t => gapPrimitive (U t)))
    (hle : ∀ t i, L t i ≤ U t i) {s T : Time} (hsT : s ≤ T)
    (hDisp : ∀ᶠ n : ℕ in atTop,
      (∑ i ∈ Finset.Ico (n : ℤ) (3 * n),
        (L T i - gapPrefixInf (fun v => L v i) s T)) ≤ (ρ / 8) * (n : ℝ))
    (k : ℤ) {ε : ℝ} (hε : 0 < ε) :
    ∃ i : ℤ, k ≤ i ∧ (∫ r in (s : ℝ)..(T : ℝ),
      tsaiOrderedRightFlux (gapPrimitive (L r.toNNReal)) (gapPrimitive (U r.toNNReal)) i) < ε := by
  let x : Time → ℤ → ℝ := fun t => gapPrimitive (L t)
  let y : Time → ℤ → ℝ := fun t => gapPrimitive (U t)
  let c := ρ / 4
  have hc : 0 < c := by dsimp [c]; positivity
  obtain ⟨R, hR, hAn⟩ := exists_eventually_tsaiOrdered_annulus_anchors hκ hκ₁ hρ hp hL hsT hDisp
  obtain ⟨D, hD, hX, hY⟩ := exists_tsaiOrdered_primitives_deviation hL hU T
  let A := 2 * D * (3 : ℝ) ^ (1 - κ)
  let C := 8 * D / (ρ / 6) ^ 2
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  obtain ⟨M, hFar⟩ := exists_tsaiOrdered_flux_tail_bound (S := Set.Iic T) hκ hκ₁ hρ hD hX hY
  let b : ℕ → ℝ := fun n => (R / c) * ((c⁻¹)^2 * A) *
    ((harmonic (3 * n) : ℝ) * (n : ℝ) ^ (-κ)) + C * driftTailMajorant κ (3 * n)
  have hblim : Tendsto b atTop (𝓝 0) := by
    have hN : Tendsto (fun n : ℕ => 3 * n) atTop atTop := by
      apply tendsto_atTop.mpr
      intro a
      filter_upwards [eventually_ge_atTop a] with n hn
      omega
    have htail := (driftTailMajorant_tendsto_zero hκ).comp hN
    have hh := ((harmonic_mul_nat_rpow_neg_tendsto hκ).const_mul (R / c * ((c⁻¹)^2 * A))).add
      (htail.const_mul C)
    simpa only [b, Function.comp_apply, mul_zero, add_zero] using hh
  let Δ := (T : ℝ) - (s : ℝ)
  have hΔlim : Tendsto (fun n => Δ * b n) atTop (𝓝 0) := by
    simpa only [mul_zero] using hblim.const_mul Δ
  have hev : ∀ᶠ n : ℕ in atTop,
      (∃ G : Finset ℤ,
        G ⊆ Finset.Ico (n : ℤ) (2 * n) ∧ c * (n : ℝ) ≤ R * (G.card : ℝ) ∧
        ∀ i ∈ G, ∀ j ∈ Finset.Icc i (3 * (n : ℤ)), ∀ v ∈ Set.Icc s T,
          c * ((j - i : ℤ) : ℝ) ≤ intervalGapMass (L v) i j) ∧
      0 < n ∧ M ≤ n ∧ k.toNat ≤ n ∧ Δ * b n < ε := by
    filter_upwards [hAn, eventually_gt_atTop (0 : ℕ), eventually_ge_atTop M,
      eventually_ge_atTop k.toNat, hΔlim.eventually_lt_const hε] with n hn h0 hM hk hclose
    exact ⟨hn, h0, hM, hk, hclose⟩
  obtain ⟨n, ⟨G, hG, hCard, hGood⟩, hn, hnM, hnk, hclose⟩ := hev.exists
  let K := 3 * n
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hKcast : (K : ℤ) = 3 * (n : ℤ) := by simp [K]
  have hcardPos : 0 < (G.card : ℝ) := by
    by_contra! h
    have h' := mul_nonpos_of_nonneg_of_nonpos hR.le h
    linarith [mul_pos hc hn']
  have hcardScale : (n : ℝ) ≤ (G.card : ℝ) * (R / c) := by
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hc).mpr
    simpa only [mul_comm] using hCard
  have hpow : (n : ℝ) ^ (1 - κ) = n * (n : ℝ) ^ (-κ) := by
    conv_rhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_add hn']
    congr 1
  have hH : (0 : ℝ) ≤ (harmonic K : ℝ) := by
    have h : (0 : ℚ) ≤ harmonic K := by
      rw [harmonic_eq_sum_Icc]
      exact Finset.sum_nonneg fun i _ => inv_nonneg.mpr (Nat.cast_nonneg i)
    exact_mod_cast h
  have hIc (i : ℤ) (hi : i ∈ G) := Finset.mem_Ico.mp (hG hi)
  let flux : ℤ → ℝ → ℝ := fun i r => tsaiOrderedRightFlux (x r.toNNReal) (y r.toNNReal) i
  have hI (i : ℤ) : IntervalIntegrable (flux i) volume (s : ℝ) (T : ℝ) :=
    intervalIntegrable_tsaiOrdered_flux_mask hL hU hκ hκ₁ hρ
      (continuous_tsaiOrdered_gapPrimitive (fun j => by simpa using hL.2.1 j))
      (continuous_tsaiOrdered_gapPrimitive (fun j => by simpa using hU.2.1 j)) s T i (i < ·)
  have hpoint (r : ℝ) (hr : r ∈ Set.Icc (s : ℝ) (T : ℝ)) :
      (∑ i ∈ G, flux i r) ≤ (G.card : ℝ) * b n := by
    have hv₁ : s ≤ r.toNNReal := by
      exact_mod_cast (show (s : ℝ) ≤ (r.toNNReal : ℝ) by
        rw [Real.coe_toNNReal r (s.coe_nonneg.trans hr.1)]; exact hr.1)
    have hv₂ : r.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hr.2
    have hNear := sum_tsaiOrdered_short_flux_le (l := L r.toNNReal) (u := U r.toNNReal)
      (fun i => by simpa using hL.1 r.toNNReal i) (hle r.toNNReal) G (R := K)
      (fun i hi => by have := (hIc i hi).1; omega) hc
      (fun i hi j hj => by
        have hj' : j ∈ Finset.Icc i (3 * (n : ℤ)) := by
          rw [← hKcast]
          exact Finset.mem_Icc.mpr ⟨(Finset.mem_Ioc.mp hj).1.le, (Finset.mem_Ioc.mp hj).2⟩
        exact hGood i hi j hj' r.toNNReal ⟨hv₁, hv₂⟩)
    have hMass : tsaiOrderedGapExcess (L r.toNNReal) (U r.toNNReal) 0 K ≤
        A * (n : ℝ) ^ (1 - κ) := by
      have hK₀ : (0 : ℤ) ≤ K := by positivity
      rw [tsaiOrderedGapExcess_eq_sub, intervalGapMass_eq_primitive_sub _ hK₀,
        intervalGapMass_eq_primitive_sub _ hK₀, gapPrimitive_zero, gapPrimitive_zero, sub_zero, sub_zero]
      have hxl := (abs_le.mp (hX _ hv₂ (K : ℤ))).1
      have hyu := (abs_le.mp (hY _ hv₂ (K : ℤ))).2
      simp only [gapPrimitive_zero, sub_zero, Int.cast_natCast] at hxl hyu
      rw [abs_of_nonneg (show 0 ≤ (K : ℝ) by positivity),
        show (K : ℝ) = (3 : ℝ) * n by simp [K],
        Real.mul_rpow (by norm_num : 0 ≤ (3 : ℝ)) hn'.le] at hxl hyu
      dsimp only [A]
      linarith
    have hSplit (i : ℤ) (hi : i ∈ G) : flux i r ≤
        (∑ j ∈ Finset.Ioc i (K : ℤ), tsaiOrderedFluxTerm (x r.toNNReal) (y r.toNNReal) i j) +
          C * driftTailMajorant κ K := by
      have hIK : i ≤ (K : ℤ) := by rw [hKcast]; have := (hIc i hi).2; omega
      apply tsaiOrderedRightFlux_le_short_add_tail hκ hκ₁ hρ hD hC (hX _ hv₂) (hY _ hv₂) K hIK
      intro j hj
      have hjM : j ∉ labelBlock M := by
        intro h
        have hh := (Finset.mem_Icc.mp h).2
        rw [hKcast] at hj
        omega
      have hip : (0 : ℤ) ≤ i := by have := (hIc i hi).1; omega
      have hjp : (0 : ℤ) ≤ j := by omega
      have hsep : 3 * |(i : ℝ)| ≤ 2 * |(j : ℝ)| := by
        rw [abs_of_nonneg (show (0 : ℝ) ≤ (i : ℝ) by exact_mod_cast hip),
          abs_of_nonneg (show (0 : ℝ) ≤ (j : ℝ) by exact_mod_cast hjp)]
        rw [hKcast] at hj
        exact_mod_cast (show (3 : ℤ) * i ≤ 2 * j by have := (hIc i hi).2; omega)
      exact hFar _ hv₂ i j hjM hsep
    have htot := Finset.sum_le_sum hSplit
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at htot
    refine htot.trans ?_
    rw [show (G.card : ℝ) * b n =
      (G.card : ℝ) * ((R / c) * ((c⁻¹)^2 * A) * ((harmonic K : ℝ) * (n : ℝ) ^ (-κ))) +
        (G.card : ℝ) * (C * driftTailMajorant κ K) by dsimp [b, K]; ring]
    apply add_le_add (hNear.trans ?_) le_rfl
    have hCoeff : 0 ≤ (c⁻¹)^2 * (harmonic K : ℝ) := mul_nonneg (sq_nonneg _) hH
    calc
      _ ≤ ((c⁻¹)^2 * (harmonic K : ℝ)) * (A * (n : ℝ) ^ (1 - κ)) :=
        mul_le_mul_of_nonneg_left hMass hCoeff
      _ = (n : ℝ) * ((c⁻¹)^2 * (harmonic K : ℝ) * (A * (n : ℝ) ^ (-κ))) := by
        rw [hpow]
        ring
      _ ≤ ((G.card : ℝ) * (R / c)) * ((c⁻¹)^2 * (harmonic K : ℝ) * (A * (n : ℝ) ^ (-κ))) :=
        mul_le_mul_of_nonneg_right hcardScale (by positivity)
      _ = _ := by ring
  have hSumInt : IntervalIntegrable (fun r : ℝ => ∑ i ∈ G, flux i r) volume (s : ℝ) (T : ℝ) := by
    have he : (∑ i ∈ G, flux i) = fun r => ∑ i ∈ G, flux i r := by
      funext r
      exact Finset.sum_apply _ _ _
    rw [← he]
    exact IntervalIntegrable.sum G (fun i _ => hI i)
  have htime := intervalIntegral.integral_mono_on (by exact_mod_cast hsT) hSumInt
    (intervalIntegrable_const (c := (G.card : ℝ) * b n)) hpoint
  rw [intervalIntegral.integral_finsetSum (fun i _ => hI i), intervalIntegral.integral_const] at htime
  simp only [smul_eq_mul] at htime
  by_contra! hb
  have hlow : (G.card : ℝ) * ε ≤ ∑ i ∈ G, ∫ r in (s : ℝ)..(T : ℝ), flux i r := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro i hi
    apply hb i
    have hir := (hIc i hi).1
    omega
  have hlt := mul_lt_mul_of_pos_left hclose hcardPos
  change _ < (G.card : ℝ) * ε at hlt
  nlinarith only [hlow, htime, hlt]

end
end InfiniteDyson
