module

public import InfiniteDyson.TsaiOrderedGapUniquenessAveraging
public import InfiniteDyson.TsaiOrderedGapUniquenessBessel
public import InfiniteDyson.TsaiDensityPropagationReflection

/-! Ordered regular gap uniqueness, Tsai arXiv:1405.6692v3,
Propositions 2.4 and 2.7.  The interval-mass difference can only enter at the
resolved boundary fluxes, which vanish along suitable distant endpoints. -/

@[expose] public section
open Filter Finset MeasureTheory Set
open scoped BigOperators NNReal Topology

namespace InfiniteDyson

noncomputable section

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Reflection interchanges the two positive directional fluxes. -/
theorem tsaiOrderedRightFlux_rowReflection (x y : ℤ → ℝ) (i : ℤ) :
    tsaiOrderedRightFlux (rowReflection x) (rowReflection y) i = tsaiOrderedLeftFlux x y (-i) := by
  unfold tsaiOrderedRightFlux tsaiOrderedLeftFlux
  rw [← (Equiv.neg ℤ).tsum_eq (fun j => if j < -i then tsaiOrderedFluxTerm x y (-i) j else 0)]
  apply tsum_congr
  intro j
  change (if i < j then tsaiOrderedFluxTerm (rowReflection x) (rowReflection y) i j else 0) =
    (if -j < -i then tsaiOrderedFluxTerm x y (-i) (-j) else 0)
  simp only [neg_lt_neg_iff, tsaiOrderedFluxTerm, rowReflection_apply, neg_sub_neg,
    abs_sub_comm]

/-- On each sufficiently short deterministic window, the right integrated
boundary flux is arbitrarily small at arbitrarily large labels. -/
theorem LowerDensityGapSolution.ae_tsaiOrdered_negligible_right_flux
    {F : Filtration Time m} {B L U : Particles Ω} {β ρ₀ κ ρ p : ℝ} {w : ℤ → ℝ}
    (hL : LowerDensityGapSolution P F B L β ρ₀ w) (hB : BrownianFamily P F B)
    (hβ : 1 ≤ β) (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hρ : 0 < ρ) (hp : 1 < p)
    (hLo : ∀ᵐ ω ∂P, RegularGapPath κ ρ p (fun t => gapPrimitive (fun i => L i t ω)))
    (hUp : ∀ᵐ ω ∂P, RegularGapPath κ ρ p (fun t => gapPrimitive (fun i => U i t ω)))
    (hOrd : ∀ᵐ ω ∂P, ∀ i t, L i t ω ≤ U i t ω)
    {s T : Time} (hsT : s ≤ T)
    (hsmall : 4 * brownianPrefixMeanConstant * Real.sqrt ((T - s : Time) : ℝ) +
      Real.sqrt (2 * β * ((T - s : Time) : ℝ)) < ρ / 16) :
    ∀ᵐ ω ∂P, ∀ (k : ℤ) (ε : ℝ), 0 < ε → ∃ i : ℤ, k ≤ i ∧
      (∫ r in (s : ℝ)..(T : ℝ), tsaiOrderedRightFlux
        (gapPrimitive (fun j => L j r.toNNReal ω)) (gapPrimitive (fun j => U j r.toNNReal ω)) i) < ε := by
  filter_upwards [hL.ae_tsaiOrdered_annulus_displacement hB hβ hsT le_rfl hsmall, hLo, hUp, hOrd]
    with ω hDisp hx hy hOrder
  obtain ⟨K, hK⟩ := hDisp
  have hDisp' : ∀ᶠ n : ℕ in atTop,
      (∑ i ∈ Finset.Ico (n : ℤ) (3 * n), (L i T ω - gapPrefixInf (fun v => L i v ω) s T)) ≤
        (ρ / 8) * (n : ℝ) := by
    filter_upwards [eventually_ge_atTop K] with n hn
    exact (hK n hn).trans_eq (by ring)
  intro k ε hε
  exact exists_tsaiOrdered_negligible_right_flux hκ hκ₁ hρ hp hx hy (fun t i => hOrder i t)
    hsT hDisp' k hε

/-- The reflected equation gives the corresponding small left flux. -/
theorem LowerDensityGapSolution.ae_tsaiOrdered_negligible_left_flux
    {F : Filtration Time m} {B L U : Particles Ω} {β ρ₀ κ ρ p : ℝ} {w : ℤ → ℝ}
    (hL : LowerDensityGapSolution P F B L β ρ₀ w) (hB : BrownianFamily P F B)
    (hβ : 1 ≤ β) (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hρ : 0 < ρ) (hp : 1 < p)
    (hLo : ∀ᵐ ω ∂P, RegularGapPath κ ρ p (fun t => gapPrimitive (fun i => L i t ω)))
    (hUp : ∀ᵐ ω ∂P, RegularGapPath κ ρ p (fun t => gapPrimitive (fun i => U i t ω)))
    (hOrd : ∀ᵐ ω ∂P, ∀ i t, L i t ω ≤ U i t ω)
    {s T : Time} (hsT : s ≤ T)
    (hsmall : 4 * brownianPrefixMeanConstant * Real.sqrt ((T - s : Time) : ℝ) +
      Real.sqrt (2 * β * ((T - s : Time) : ℝ)) < ρ / 16) :
    ∀ᵐ ω ∂P, ∀ (k : ℤ) (ε : ℝ), 0 < ε → ∃ i : ℤ, i ≤ k ∧
      (∫ r in (s : ℝ)..(T : ℝ), tsaiOrderedLeftFlux
        (gapPrimitive (fun j => L j r.toNNReal ω)) (gapPrimitive (fun j => U j r.toNNReal ω)) i) < ε := by
  have hRef (Y : Particles Ω) (ω : Ω) :
      (fun t : Time => gapPrimitive (fun i => gapFieldReflection Y i t ω)) =
        fun t => rowReflection (gapPrimitive (fun i => Y i t ω)) := by
    funext t
    change gapPrimitive (gapReflection (fun i => Y i t ω)) = _
    exact gapPrimitive_gapReflection _
  have hLo' := hLo.mono (fun ω h => (hRef L ω).symm ▸ h.reflection)
  have hUp' := hUp.mono (fun ω h => (hRef U ω).symm ▸ h.reflection)
  have hOrd' : ∀ᵐ ω ∂P, ∀ i t, gapFieldReflection L i t ω ≤ gapFieldReflection U i t ω :=
    hOrd.mono fun ω h i t => h (-i-1) t
  filter_upwards [hL.reflection.ae_tsaiOrdered_negligible_right_flux hB.reflection hβ hκ hκ₁ hρ hp
    hLo' hUp' hOrd' hsT hsmall] with ω h
  intro k ε hε
  obtain ⟨i, hi, hInt⟩ := h (-k) ε hε
  refine ⟨-i, by omega, ?_⟩
  have he (r : ℝ) : tsaiOrderedRightFlux
      (gapPrimitive (fun j => gapFieldReflection L j r.toNNReal ω))
      (gapPrimitive (fun j => gapFieldReflection U j r.toNNReal ω)) i =
      tsaiOrderedLeftFlux (gapPrimitive (fun j => L j r.toNNReal ω))
        (gapPrimitive (fun j => U j r.toNNReal ω)) (-i) := by
    rw [congrFun (hRef L ω) r.toNNReal, congrFun (hRef U ω) r.toNNReal]
    exact tsaiOrderedRightFlux_rowReflection _ _ _
  simpa only [he] using hInt

/-- Ordered gap solutions equal at the start of a short window agree on
the whole window. This is the interval argument in Tsai (4.21). -/
theorem LowerDensityGapSolution.ae_eq_of_tsaiOrdered_shortTime
    {F : Filtration Time m} {B L U : Particles Ω} {β ρ₀ κ ρ p : ℝ} {w : ℤ → ℝ}
    (hL : LowerDensityGapSolution P F B L β ρ₀ w)
    (hU : LowerDensityGapSolution P F B U β ρ₀ w) (hB : BrownianFamily P F B)
    (hβ : 1 ≤ β) (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hρ : 0 < ρ) (hp : 1 < p)
    (hLo : ∀ᵐ ω ∂P, RegularGapPath κ ρ p (fun t => gapPrimitive (fun i => L i t ω)))
    (hUp : ∀ᵐ ω ∂P, RegularGapPath κ ρ p (fun t => gapPrimitive (fun i => U i t ω)))
    (hOrd : ∀ᵐ ω ∂P, ∀ i t, L i t ω ≤ U i t ω)
    {s T : Time} (hsT : s ≤ T)
    (hsmall : 4 * brownianPrefixMeanConstant * Real.sqrt ((T - s : Time) : ℝ) +
      Real.sqrt (2 * β * ((T - s : Time) : ℝ)) < ρ / 16) :
    ∀ᵐ ω ∂P, (∀ i, L i s ω = U i s ω) → ∀ t ∈ Set.Icc s T, ∀ i, L i t ω = U i t ω := by
  filter_upwards [hL.ae_tsaiOrdered_negligible_right_flux hB hβ hκ hκ₁ hρ hp hLo hUp hOrd hsT hsmall,
    hL.ae_tsaiOrdered_negligible_left_flux hB hβ hκ hκ₁ hρ hp hLo hUp hOrd hsT hsmall,
    hL.ae_tsaiOrdered_gap_evolution hU hκ hκ₁ hρ hLo hUp, hOrd, hLo]
    with ω hRight hLeft hEv ho hReg
  intro hStart t ht i
  apply le_antisymm (ho i t)
  by_contra! hlt
  let d := U i t ω - L i t ω
  have hd : 0 < d := sub_pos.mpr hlt
  have hβ₀ : 0 < β := by linarith
  let ε := d / (2 * β)
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨a, ha, haε⟩ := hLeft i ε hε
  obtain ⟨b, hb, hbε⟩ := hRight (i+1) ε hε
  have hab : a ≤ b := by omega
  let x : Time → ℤ → ℝ := fun v => gapPrimitive (fun j => L j v ω)
  let y : Time → ℤ → ℝ := fun v => gapPrimitive (fun j => U j v ω)
  let R : ℤ → ℝ → ℝ := fun j v => tsaiOrderedRightFlux (x v.toNNReal) (y v.toNNReal) j
  let Lf : ℤ → ℝ → ℝ := fun j v => tsaiOrderedLeftFlux (x v.toNNReal) (y v.toNNReal) j
  let D : ℝ → ℝ := fun v => (R b v - Lf b v) - (R a v - Lf a v)
  let M : ℝ → ℝ := fun v => R b v + Lf a v
  have hIR (j : ℤ) (u v : Time) : IntervalIntegrable (R j) volume (u : ℝ) (v : ℝ) := (hEv.1 j u v).1
  have hIL (j : ℤ) (u v : Time) : IntervalIntegrable (Lf j) volume (u : ℝ) (v : ℝ) := (hEv.1 j u v).2
  have hIM (u v : Time) : IntervalIntegrable M volume (u : ℝ) (v : ℝ) := (hIR b u v).add (hIL a u v)
  have hID : IntervalIntegrable D volume (s : ℝ) (t : ℝ) :=
    ((hIR b s t).sub (hIL b s t)).sub ((hIR a s t).sub (hIL a s t))
  have hPos (j : ℤ) (r : ℝ) : 0 ≤ R j r ∧ 0 ≤ Lf j r := by
    have hmono : StrictMono (x r.toNNReal) := (hReg.regularGaps_at r.toNNReal).strictMono
    have hle (k : ℤ) : realGaps (x r.toNNReal) k ≤ realGaps (y r.toNNReal) k := by
      dsimp only [x,y]
      simpa only [realGaps_gapPrimitive] using ho k r.toNNReal
    exact ⟨tsaiOrderedRightFlux_nonneg hmono hle j, tsaiOrderedLeftFlux_nonneg hmono hle j⟩
  have hdM : (∫ v in (s : ℝ)..(t : ℝ), D v) ≤ ∫ v in (s : ℝ)..(t : ℝ), M v := by
    apply intervalIntegral.integral_mono_on (by exact_mod_cast ht.1) hID (hIM s t)
    intro v _
    dsimp only [D, M]
    linarith [(hPos b v).2, (hPos a v).1]
  have hMplus : 0 ≤ ∫ v in (t : ℝ)..(T : ℝ), M v := by
    apply intervalIntegral.integral_nonneg (by exact_mod_cast ht.2)
    intro v _
    exact add_nonneg (hPos b v).1 (hPos a v).2
  have hMmono : (∫ v in (s : ℝ)..(t : ℝ), M v) ≤ ∫ v in (s : ℝ)..(T : ℝ), M v := by
    linarith [intervalIntegral.integral_add_adjacent_intervals (hIM s t) (hIM t T)]
  have hMε : (∫ v in (s : ℝ)..(T : ℝ), M v) < ε + ε := by
    change (∫ v in (s : ℝ)..(T : ℝ), R b v + Lf a v) < _
    rw [intervalIntegral.integral_add (hIR b s T) (hIL a s T)]
    exact add_lt_add hbε haε
  have hStartMass : tsaiOrderedGapExcess (fun j => L j s ω) (fun j => U j s ω) a b = 0 := by
    simp [tsaiOrderedGapExcess, intervalGapMass, hStart]
  have hMass := hEv.2 a b hab s t
  change tsaiOrderedGapExcess (fun j => L j t ω) (fun j => U j t ω) a b -
    tsaiOrderedGapExcess (fun j => L j s ω) (fun j => U j s ω) a b =
      β / 2 * ∫ v in (s : ℝ)..(t : ℝ), D v at hMass
  rw [hStartMass, sub_zero] at hMass
  have hAt : d ≤ tsaiOrderedGapExcess (fun j => L j t ω) (fun j => U j t ω) a b :=
    Finset.single_le_sum (f := fun j => U j t ω - L j t ω)
      (fun j _ => sub_nonneg.mpr (ho j t)) (Finset.mem_Ico.mpr ⟨ha, by omega⟩)
  rw [hMass] at hAt
  have hCap := mul_lt_mul_of_pos_left (lt_of_le_of_lt (hdM.trans hMmono) hMε)
    (show 0 < β / 2 by positivity)
  have he : β / 2 * (ε + ε) = d / 2 := by
    dsimp only [ε]
    field_simp
    ring
  rw [he] at hCap
  linarith

/-- Ordered regular gap uniqueness on a common Brownian family. The lower
and upper solutions may share any lower density parameter. The boundary
estimates use their actual regular density `ρ`. -/
theorem LowerDensityGapSolution.ae_eq_of_tsaiOrdered
    {F : Filtration Time m} {B L U : Particles Ω} {β ρ₀ κ ρ p : ℝ} {w : ℤ → ℝ}
    (hL : LowerDensityGapSolution P F B L β ρ₀ w)
    (hU : LowerDensityGapSolution P F B U β ρ₀ w) (hB : BrownianFamily P F B)
    (hβ : 1 ≤ β) (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hρ : 0 < ρ) (hp : 1 < p)
    (hLo : ∀ᵐ ω ∂P, RegularGapPath κ ρ p (fun t => gapPrimitive (fun i => L i t ω)))
    (hUp : ∀ᵐ ω ∂P, RegularGapPath κ ρ p (fun t => gapPrimitive (fun i => U i t ω)))
    (hOrd : ∀ᵐ ω ∂P, ∀ i t, L i t ω ≤ U i t ω) :
    ∀ᵐ ω ∂P, ∀ i t, L i t ω = U i t ω := by
  have hFix (T : Time) (hT : 0 < T) : ∀ᵐ ω ∂P, ∀ t ≤ T, ∀ i, L i t ω = U i t ω := by
    obtain ⟨δ, hδ, hSmall⟩ := exists_small_bessel_prefix_horizon β (show 0 < ρ / 16 by positivity)
    obtain ⟨n, hn, hnδ⟩ := exists_tsai_time_grid_fine T hδ
    let grid : Fin (n+1) → Time := tsaiTimeGrid T n
    have hGridMono : StrictMono grid := tsaiTimeGrid_strictMono hT hn
    have hStep (j : Fin n) : ∀ᵐ ω ∂P,
        (∀ i, L i (grid j.castSucc) ω = U i (grid j.castSucc) ω) →
          ∀ t ∈ Set.Icc (grid j.castSucc) (grid j.succ), ∀ i, L i t ω = U i t ω := by
      apply hL.ae_eq_of_tsaiOrdered_shortTime hU hB hβ hκ hκ₁ hρ hp hLo hUp hOrd
        (hGridMono (Fin.castSucc_lt_succ)).le
      simpa only [grid, tsaiTimeGrid_elapsed T hn j] using hSmall (T / (n : Time)) hnδ
    filter_upwards [ae_all_iff.mpr hStep, hL.2, hU.2] with ω hPath hInitialL hInitialU
    have hInitial (i : ℤ) : L i 0 ω = U i 0 ω :=
      (hInitialL.2.2.1 i).trans (hInitialU.2.2.1 i).symm
    have hEq : ∀ j : Fin (n+1), ∀ i, L i (grid j) ω = U i (grid j) ω := by
      intro j
      induction j using Fin.induction with
      | zero => simpa only [grid, tsaiTimeGrid_zero] using hInitial
      | succ j ih => exact hPath j ih _ ⟨(hGridMono Fin.castSucc_lt_succ).le, le_rfl⟩
    intro t ht
    obtain ⟨j, hj⟩ := exists_tsai_time_grid_interval T hn ht
    exact hPath j (hEq j.castSucc) t hj
  have h : ∀ n : ℕ, ∀ᵐ ω ∂P, ∀ t ≤ ((n+1 : ℕ) : Time), ∀ i, L i t ω = U i t ω :=
    fun n => hFix _ (by positivity)
  filter_upwards [ae_all_iff.mpr h] with ω hh i t
  obtain ⟨n, hn⟩ := exists_nat_gt t
  exact hh n t (hn.le.trans (by exact_mod_cast Nat.le_succ n)) i

end
end InfiniteDyson
