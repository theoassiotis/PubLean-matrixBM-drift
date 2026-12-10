module

public import InfiniteDyson.TsaiVanishingPaddingDensitySizes
public import InfiniteDyson.TsaiVanishingPaddingDensityStop

/-! The lower buffered mass estimate at a candidate first-contact time,
Tsai arXiv:1405.6692v3, Proposition 6.2, (6.13)–(6.19). -/

@[expose] public section

open Set Filter MeasureTheory
open scoped BigOperators NNReal Topology

namespace InfiniteDyson
noncomputable section

/-- The lower buffered evolution inequality retains the actual exterior
integral over the whole interval and subtracts only the upper increments
of the omitted individual gaps. -/
theorem buffered_summedGap_evolution_lower
    {Y : Time → ℤ → ℝ} {f : Time → ℝ} {β η noise O : ℝ}
    {u₀ u₁ u : Time} (hu : u ∈ Icc u₀ u₁) (hβ : 0 ≤ β) (hη : 0 ≤ η)
    {r s : ℤ} (J : Finset ℤ) (hJ : J ⊆ Finset.Ico r s)
    (hf : IntervalIntegrable (fun w : ℝ => f w.toNNReal) volume (u₀ : ℝ) (u : ℝ))
    (hforce : ∀ t ∈ Icc u₀ u₁, -2*η ≤ f t)
    (hEq : intervalGapMass (Y u) r s - intervalGapMass (Y u₀) r s =
      noise + β/2 * ∫ w in (u₀ : ℝ)..(u : ℝ), f w.toNNReal)
    (hnoise : |noise| ≤ O) (Q : ℤ → ℝ)
    (hinc : ∀ i ∈ Finset.Ico r s \ J, Y u i - Y u₀ i ≤ Q i) :
    (∑ i ∈ J, Y u₀ i) - (∑ i ∈ J, Y u i) ≤
      β*((u₁ : ℝ)-u₀)*η + O + ∑ i ∈ Finset.Ico r s \ J, Q i := by
  let Δ := (u₁ : ℝ)-u₀
  let I := ∫ w in (u₀ : ℝ)..(u : ℝ), f w.toNNReal
  have hi := intervalIntegral_le_window_width (f := fun t => -f t) hu
    (by positivity : 0 ≤ 2*η) (by exact hf.neg) (fun t ht => by linarith [hforce t ht])
  rw [intervalIntegral.integral_neg] at hi
  change -I ≤ Δ*(2*η) at hi
  have hi' : -(β*Δ*η) ≤ β/2*I := by
    calc
      _ = -(β/2*(Δ*(2*η))) := by ring
      _ ≤ -(β/2*(-I)) := neg_le_neg (mul_le_mul_of_nonneg_left hi (by positivity))
      _ = _ := by ring
  have hO := (abs_le.mp hnoise).1
  have hbuf : (∑ i ∈ Finset.Ico r s \ J, Y u i) - (∑ i ∈ Finset.Ico r s \ J, Y u₀ i) ≤
      ∑ i ∈ Finset.Ico r s \ J, Q i := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum hinc
  have hmass (t : Time) : intervalGapMass (Y t) r s =
      (∑ i ∈ J, Y t i) + (∑ i ∈ Finset.Ico r s \ J, Y t i) := by
    unfold intervalGapMass
    rw [add_comm, Finset.sum_sdiff hJ]
  rw [hmass u, hmass u₀] at hEq
  change _ = noise + β/2*I at hEq
  change _ ≤ β*Δ*η + O + _
  linarith only [hEq, hi', hO, hbuf]

/-- A buffer up to two blocks away on each side is contained in the
four complete neighboring blocks. -/
theorem tsaiBlock_bufferset_subset {θ : ℝ} {k : ℕ}
    {b r s : ℤ}
    (hr : r ∈ Icc (tsaiBlockBoundary θ k (b-2)) (tsaiBlockBoundary θ k b))
    (hs : s ∈ Icc (tsaiBlockBoundary θ k (b+1)) (tsaiBlockBoundary θ k (b+3))) :
    Finset.Ico r s \ tsaiGapBlock θ k b ⊆
      tsaiGapBlock θ k (b-2) ∪ tsaiGapBlock θ k (b-1) ∪
      tsaiGapBlock θ k (b+1) ∪ tsaiGapBlock θ k (b+2) := by
  let m := tsaiBlockBoundary θ k
  intro i hi
  obtain ⟨hri, his⟩ := Finset.mem_Ico.mp (Finset.mem_sdiff.mp hi).1
  have hb := (Finset.mem_sdiff.mp hi).2
  change ¬ i ∈ Finset.Ico (m b) (m (b+1)) at hb
  simp only [Finset.mem_Ico, not_and_or, not_le, not_lt] at hb
  simp only [Finset.mem_union]
  rcases hb with hil | hir
  · by_cases hlt : i < m (b-1)
    · left; left; left
      refine Finset.mem_Ico.mpr ⟨hr.1.trans hri, ?_⟩
      simpa only [show b-2+1 = b-1 by omega] using hlt
    · left; left; right
      refine Finset.mem_Ico.mpr ⟨le_of_not_gt hlt, ?_⟩
      simpa only [show b-1+1 = b by omega] using hil
  · by_cases hlt : i < m (b+2)
    · left; right
      exact Finset.mem_Ico.mpr ⟨hir, by simpa only [show b+1+1 = b+2 by omega] using hlt⟩
    · right
      exact Finset.mem_Ico.mpr ⟨le_of_not_gt hlt, by
        simpa only [show b+2+1 = b+3 by omega] using his.trans_le hs.2⟩

/-- A per-block cap controls the entire increment buffer of (6.17). -/
theorem tsaiBlock_buffer_sum_le {θ : ℝ} {k : ℕ} (hθ : 1 < θ) (hk : 2 ≤ k)
    {q : ℤ → ℝ} (hq : ∀ i, 0 ≤ q i) {C : ℝ} (hC : 0 ≤ C)
    (hcap : ∀ b : ℤ, (∑ i ∈ tsaiGapBlock θ k b, q i) ≤ C*(tsaiGapBlock θ k b).card)
    {b r s : ℤ}
    (hr : r ∈ Icc (tsaiBlockBoundary θ k (b-2)) (tsaiBlockBoundary θ k b))
    (hs : s ∈ Icc (tsaiBlockBoundary θ k (b+1)) (tsaiBlockBoundary θ k (b+3))) :
    (∑ i ∈ Finset.Ico r s \ tsaiGapBlock θ k b, q i) ≤
      (4 * C * ((2 : ℝ)^(θ+2))^2)*(tsaiGapBlock θ k b).card := by
  let n := ((tsaiGapBlock θ k b).card : ℝ)
  let R := (2 : ℝ)^(θ+2)
  have hsub := tsaiBlock_bufferset_subset hr hs
  have h₁ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hq i)
  have hunion (A B : Finset ℤ) : (∑ i ∈ A ∪ B, q i) ≤ (∑ i ∈ A, q i)+(∑ i ∈ B, q i) := by
    have hs := Finset.sum_sdiff (show A ⊆ A ∪ B from Finset.subset_union_left) (f := q)
    have hd : (A ∪ B) \ A ⊆ B := by
      intro i hi
      obtain ⟨h, hnot⟩ := Finset.mem_sdiff.mp hi
      exact (Finset.mem_union.mp h).resolve_left hnot
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hd (fun i _ _ => hq i)
    linarith only [hs, hle]
  let A := tsaiGapBlock θ k (b-2)
  let B := tsaiGapBlock θ k (b-1)
  let D := tsaiGapBlock θ k (b+1)
  let E := tsaiGapBlock θ k (b+2)
  have htwo (j : ℤ) (hj : j ∈ Icc (b-2) (b+2)) :
      (∑ i ∈ tsaiGapBlock θ k j, q i) ≤ C*(R^2*n) :=
    (hcap j).trans (mul_le_mul_of_nonneg_left (tsaiGapBlock_card_two_neighbor_le hθ hk hj) hC)
  have hA := htwo (b-2) ⟨le_rfl, by omega⟩
  have hB := htwo (b-1) ⟨by omega, by omega⟩
  have hD := htwo (b+1) ⟨by omega, by omega⟩
  have hE := htwo (b+2) ⟨by omega, le_rfl⟩
  have hp : (∑ i ∈ A ∪ B ∪ D ∪ E, q i) ≤ (∑ i ∈ A, q i)+(∑ i ∈ B, q i)+
      (∑ i ∈ D, q i)+(∑ i ∈ E, q i) := by
    calc
      _ ≤ (∑ i ∈ A ∪ B ∪ D, q i)+(∑ i ∈ E, q i) := hunion _ _
      _ ≤ (∑ i ∈ A ∪ B, q i)+(∑ i ∈ D, q i)+(∑ i ∈ E, q i) :=
        add_le_add (hunion _ _) le_rfl
      _ ≤ _ := add_le_add (add_le_add (hunion _ _) le_rfl) le_rfl
  have hh := h₁.trans hp
  change _ ≤ (4*C*R^2)*n
  linarith only [hh, hA, hB, hD, hE]

/-- The exterior interval's current mass is controlled by the five
complete blocks spanning it. -/
theorem tsaiBlock_buffered_span_le {θ : ℝ} {k : ℕ} (hθ : 1 < θ) (hk : 2 ≤ k)
    {q : ℤ → ℝ} (hq : ∀ i, 0 ≤ q i) {C : ℝ} (hC : 0 ≤ C)
    (hcap : ∀ b : ℤ, (∑ i ∈ tsaiGapBlock θ k b, q i) ≤ C*(tsaiGapBlock θ k b).card)
    {b r s : ℤ}
    (hr : r ∈ Icc (tsaiBlockBoundary θ k (b-2)) (tsaiBlockBoundary θ k b))
    (hs : s ∈ Icc (tsaiBlockBoundary θ k (b+1)) (tsaiBlockBoundary θ k (b+3))) :
    intervalGapMass q r s ≤ (5*C*((2 : ℝ)^(θ+2))^2)*(tsaiGapBlock θ k b).card := by
  let m := tsaiBlockBoundary θ k
  let R := (2 : ℝ)^(θ+2)
  let n := ((tsaiGapBlock θ k b).card : ℝ)
  have hm := tsaiBlockBoundary_strictMono hθ hk
  have hs₁ : intervalGapMass q r s ≤ intervalGapMass q (m (b-2)) (m (b+3)) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico hr.1 hs.2) (fun i _ _ => hq i)
  have hs₂ := complete_blocks_mass_upper hm hcap (show b-2 ≤ b+3 by omega)
  have hcard (j : ℤ) : ((tsaiGapBlock θ k j).card : ℝ) = (m (j+1) : ℝ)-m j := by
    rw [tsaiGapBlock_card_real hθ hk, Int.cast_sub]
  have hlen {j : ℤ} (hj : j ∈ Icc (b-2) (b+2)) : ((m (j+1) : ℝ)-m j) ≤ R^2*n := by
    rw [← hcard]
    exact tsaiGapBlock_card_two_neighbor_le hθ hk hj
  have hA := hlen (j := b-2) ⟨le_rfl, by omega⟩
  have hB := hlen (j := b-1) ⟨by omega, by omega⟩
  have hC₀ := hlen (j := b) ⟨by omega, by omega⟩
  have hD := hlen (j := b+1) ⟨by omega, by omega⟩
  have hE := hlen (j := b+2) ⟨by omega, le_rfl⟩
  rw [show b-2+1 = b-1 by omega] at hA
  rw [show b-1+1 = b by omega] at hB
  rw [show b+1+1 = b+2 by omega] at hD
  rw [show b+2+1 = b+3 by omega] at hE
  have hwidth : ((m (b+3) : ℝ)-m (b-2)) ≤ 5*(R^2*n) := by
    linarith only [hA,hB,hC₀,hD,hE]
  calc
    _ ≤ intervalGapMass q (m (b-2)) (m (b+3)) := hs₁
    _ ≤ C*((m (b+3) : ℝ)-m (b-2)) := hs₂
    _ ≤ C*(5*(R^2*n)) := mul_le_mul_of_nonneg_left hwidth hC
    _ = _ := by change C*(5*(R^2*n)) = (5*C*R^2)*n; ring

/-- The two Brownian buffer vertices contribute order square-root
block size uniformly over every truncation. -/
theorem tsaiBlock_buffer_noise_le {θ : ℝ} {k : ℕ} (hθ : 1 < θ) (hk : 2 ≤ k)
    {b r s : ℤ}
    (hr : r ∈ Icc (tsaiBlockBoundary θ k (b-2)) (tsaiBlockBoundary θ k b))
    (hs : s ∈ Icc (tsaiBlockBoundary θ k (b+1)) (tsaiBlockBoundary θ k (b+3)))
    {B : ℤ → Time → ℝ} {C : ℝ} (hC : 0 ≤ C) {T u v : Time} (hu : u ≤ T) (hv : v ≤ T)
    (hB : ∀ b i, i ∈ Finset.Icc (tsaiBlockBoundary θ k b) (tsaiBlockBoundary θ k (b+1)) →
      ∀ t ≤ T, |B i t| ≤ C*Real.sqrt ((tsaiGapBlock θ k b).card : ℝ)) :
    |(B s v-B s u)-(B r v-B r u)| ≤
      (4*C*(2 : ℝ)^(θ+2))*Real.sqrt ((tsaiGapBlock θ k b).card : ℝ) := by
  let m := tsaiBlockBoundary θ k
  let R := (2 : ℝ)^(θ+2)
  let N := ((tsaiGapBlock θ k b).card : ℝ)
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hl (i j : ℤ) (hj : j ∈ Icc (b-2) (b+2)) (hi : i ∈ Finset.Icc (m j) (m (j+1)))
      (t : Time) (ht : t ≤ T) :
      |B i t| ≤ (C*R)*Real.sqrt N := by
    have hsize := Real.sqrt_le_sqrt (tsaiGapBlock_card_two_neighbor_le hθ hk hj)
    change Real.sqrt ((tsaiGapBlock θ k j).card : ℝ) ≤ Real.sqrt (R^2*N) at hsize
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hR] at hsize
    exact (hB j i hi t ht).trans
      ((mul_le_mul_of_nonneg_left hsize hC).trans_eq (by ring))
  have hleft (t : Time) (ht : t ≤ T) : |B r t| ≤ (C*R)*Real.sqrt N := by
    by_cases hr' : r ≤ m (b-1)
    · exact hl r (b-2) ⟨le_rfl, by omega⟩
        (Finset.mem_Icc.mpr ⟨hr.1, by simpa only [show b-2+1 = b-1 by omega] using hr'⟩) t ht
    · exact hl r (b-1) ⟨by omega, by omega⟩
        (Finset.mem_Icc.mpr ⟨le_of_not_ge hr', by simpa only [show b-1+1 = b by omega] using hr.2⟩) t ht
  have hright (t : Time) (ht : t ≤ T) : |B s t| ≤ (C*R)*Real.sqrt N := by
    by_cases hs' : s ≤ m (b+2)
    · exact hl s (b+1) ⟨by omega, by omega⟩
        (Finset.mem_Icc.mpr ⟨hs.1, by simpa only [show b+1+1 = b+2 by omega] using hs'⟩) t ht
    · exact hl s (b+2) ⟨by omega, le_rfl⟩
        (Finset.mem_Icc.mpr ⟨le_of_not_ge hs', by
          simpa only [show b+2+1 = b+3 by omega] using hs.2⟩) t ht
  have hnoise := (abs_sub (B s v-B s u) (B r v-B r u)).trans
    (add_le_add (abs_sub (B s v) (B s u)) (abs_sub (B r v) (B r u)))
  change _ ≤ (4*C*R)*Real.sqrt N
  linarith only [hnoise, hleft u hu, hleft v hv, hright u hu, hright v hv]

end
end InfiniteDyson
