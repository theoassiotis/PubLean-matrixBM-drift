module

public import MatrixBMDrift.Section5BesqArrayOriginPushContactMeasure
public import MatrixBMDrift.Section5BesqArrayOriginPushCases
public import MatrixBMDrift.Section5BesqArrayOriginPushJoint

/-! The literal neighboring curvature cost reduces to a contact within
one pair, between two pairs, or with a fixed top coordinate. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 400000

open Set MeasureTheory ProbabilityTheory Filter
open InterlacingDiffusions LaguerreGeneral.Internal
open InterlacingDiffusions.Stochastic
open scoped NNReal ENNReal BigOperators Topology

namespace MatrixBMDrift.AppendixB

theorem besqGapHalfCurvatureCost_comm (ε x y : ℝ) :
    besqGapHalfCurvatureCost ε x y = besqGapHalfCurvatureCost ε y x := by
  unfold besqGapHalfCurvatureCost softAbsoluteCurvature
  rw [show (x-y)^2 = (y-x)^2 by ring]
  ring

private def besqOriginNeighborCost (j : ℕ) (ε : ℝ) (i k : Particle (j+1))
    (yz : Row (j+1) × (BesqOriginPairSlot j → ℝ × ℝ)) : ℝ≥0∞ :=
  let x := (besqOriginArrayPairEquiv j).symm yz
  ENNReal.ofReal (besqGapHalfCurvatureCost ε (x i.1 i.2) (x k.1 k.2))

private theorem measurable_besqOriginNeighborCost (j : ℕ) (ε : ℝ) (hε : 0 < ε)
    (i k : Particle (j+1)) : Measurable (besqOriginNeighborCost j ε i k) := by
  let e := besqOriginArrayPairEquiv j
  let U (x : HalfArray (j+1)) := (x i.1 i.2,x k.1 k.2)
  have h1 : Measurable (fun x : HalfArray (j+1) => x i.1 i.2) :=
    (measurable_pi_apply i.2).comp (measurable_pi_apply i.1)
  have h2 : Measurable (fun x : HalfArray (j+1) => x k.1 k.2) :=
    (measurable_pi_apply k.2).comp (measurable_pi_apply k.1)
  have hU : Measurable U := h1.prodMk h2
  change Measurable (fun yz => (fun p : ℝ × ℝ => ENNReal.ofReal (besqGapHalfCurvatureCost ε p.1 p.2))
    (U (e.symm yz)))
  exact (measurable_besqGapHalfCurvatureCost ε hε).comp (hU.comp e.symm.measurable)

private theorem besqOriginNeighborCost_comm (j : ℕ) (ε : ℝ) (i k : Particle (j+1)) :
    besqOriginNeighborCost j ε i k = besqOriginNeighborCost j ε k i := by
  funext yz
  exact congrArg ENNReal.ofReal (besqGapHalfCurvatureCost_comm ε _ _)

private theorem besqOriginNeighborCost_pair_pair (j : ℕ) (ε : ℝ) (p q : BesqOriginPairSlot j)
    (yz : Row (j+1) × (BesqOriginPairSlot j → ℝ × ℝ)) :
    besqOriginNeighborCost j ε (besqOriginPairParticle p 1) (besqOriginPairParticle q 0) yz =
      ENNReal.ofReal (besqGapHalfCurvatureCost ε (yz.2 p).2 (yz.2 q).1) := by
  let e := besqOriginArrayPairEquiv j
  let x := e.symm yz
  change ENNReal.ofReal (besqGapHalfCurvatureCost ε
    (x (besqOriginPairParticle p 1).1 (besqOriginPairParticle p 1).2)
    (x (besqOriginPairParticle q 0).1 (besqOriginPairParticle q 0).2)) = _
  rw [← besqOriginArrayPairEquiv_snd j x p,← besqOriginArrayPairEquiv_fst j x q,
    show e x = yz from e.apply_symm_apply yz]

private theorem besqOriginNeighborCost_pair_top (j : ℕ) (ε : ℝ) (p : BesqOriginPairSlot j)
    (k : Fin (j+1)) (yz : Row (j+1) × (BesqOriginPairSlot j → ℝ × ℝ)) :
    besqOriginNeighborCost j ε (besqOriginPairParticle p 1) (besqOriginPairParticleEquiv j (Sum.inl k)) yz =
      ENNReal.ofReal (besqGapHalfCurvatureCost ε (yz.2 p).2 (yz.1 k)) := by
  let e := besqOriginArrayPairEquiv j
  let x := e.symm yz
  change ENNReal.ofReal (besqGapHalfCurvatureCost ε
    (x (besqOriginPairParticle p 1).1 (besqOriginPairParticle p 1).2) (topRow (Nat.succ_pos j) x k)) = _
  rw [← besqOriginArrayPairEquiv_snd j x p,← besqOriginArrayPairEquiv_top j x,
    show e x = yz from e.apply_symm_apply yz]

/-- The three possible lower-pair costs have the same polynomial upper
bound in the top maximum. This theorem receives only the generic finite
pair-box Tonelli inequality for distinct pair labels. -/
private theorem lintegral_besqOriginNeighbor_pair_section_le
    (j : ℕ) {ν ε : ℝ} (hν : 0 ≤ ν) (hε : 0 < ε) (i k : Particle (j+1))
    (hNeighbor : lowerNeighbor i = some (k.1.val,k.2.val) ∨
      upperNeighbor i = some (k.1.val,k.2.val))
    (hCross : ∀ (R : ℝ), 0 < R → ∀ p q : BesqOriginPairSlot j, p ≠ q →
      (∫⁻ z : BesqOriginPairSlot j → ℝ × ℝ,
        ENNReal.ofReal (besqGapHalfCurvatureCost ε (z p).2 (z q).1) *
          ∏ r, besqGibbsPairBoxWeight ν 0 0 R (z r)) ≤
        (4*ENNReal.ofReal R)^Fintype.card (BesqOriginPairSlot j))
    (y : Row (j+1)) (hy : y ∈ positiveChamber (j+1)) :
    (∫⁻ z : BesqOriginPairSlot j → ℝ × ℝ,
      besqOriginNeighborCost j ε i k (y,z) *
        ∏ p, besqGibbsPairBoxWeight ν 0 0 (2*y (Fin.last j)) (z p)) ≤
      (8 : ℝ≥0∞)^(∑ a : Fin (j+1), a.val) *
        ENNReal.ofReal ((y (Fin.last j))^(∑ a : Fin (j+1), a.val)) := by
  classical
  let R := 2*y (Fin.last j)
  have hR : 0 < R := mul_pos (by norm_num) (hy.1 (Fin.last j))
  have hUnif (a b : Particle (j+1)) (ha : a.1.val%2=1) (hb : b.1.val%2=0) :
      (∫⁻ z : BesqOriginPairSlot j → ℝ × ℝ, besqOriginNeighborCost j ε a b (y,z) *
        ∏ p, besqGibbsPairBoxWeight ν 0 0 R (z p)) ≤ (4*ENNReal.ofReal R)^Fintype.card (BesqOriginPairSlot j) := by
    obtain ⟨p,rfl⟩ := exists_besqOriginPairParticle_one j a ha
    rcases besqOriginOddParticle_cases j b hb with ⟨q,rfl⟩ | ⟨l,rfl⟩
    · simp_rw [besqOriginNeighborCost_pair_pair]
      by_cases he : p=q
      · subst q
        simp_rw [fun z : BesqOriginPairSlot j → ℝ × ℝ =>
          besqGapHalfCurvatureCost_comm ε (z p).2 (z p).1]
        exact lintegral_besq_full_slots_own_contact_le_pow hν (fun _ => 0) (fun _ => 0)
          (fun _ => le_rfl) (fun _ => le_rfl) hR hε p
      · exact hCross R hR p q he
    · simp_rw [besqOriginNeighborCost_pair_top]
      have hyR : y l ∈ Icc 0 R := by
        refine ⟨(hy.1 l).le,?_⟩
        exact (hy.2.monotone (Fin.le_last l)).trans (by dsimp [R]; linarith [hy.1 (Fin.last j)])
      exact lintegral_besq_full_slots_top_contact_le_pow hν (fun _ => 0) (fun _ => 0)
        (fun _ => le_rfl) (fun _ => le_rfl) hR hyR hε p
  have hBound :
      (∫⁻ z : BesqOriginPairSlot j → ℝ × ℝ, besqOriginNeighborCost j ε i k (y,z) *
        ∏ p, besqGibbsPairBoxWeight ν 0 0 R (z p)) ≤ (4*ENNReal.ofReal R)^Fintype.card (BesqOriginPairSlot j) := by
    rcases besqOrigin_neighbor_parity i k hNeighbor with h | h
    · rw [besqOriginNeighborCost_comm j ε i k]
      exact hUnif k i h.2 h.1
    · exact hUnif i k h.1 h.2
  refine hBound.trans_eq ?_
  rw [card_besqOriginPairSlot]
  dsimp [R]
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2),← mul_assoc,
    show (4 : ℝ≥0∞)*ENNReal.ofReal 2 = 8 by norm_num,mul_pow,ENNReal.ofReal_pow (hy.1 (Fin.last j)).le]

/-- The full actual zero-entrance law has a uniform contact bound across
every physical wall on all positive times up to one. -/
theorem exists_zeroEntranceArrayLaw_curvature_bound
    (j : ℕ) (δ : ℝ) (hδ : 2 ≤ δ) (μ : ClosedChamber (j+1)) (hμ : StrictMono μ.val) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (t : Time), 0 < t → t ≤ 1 → ∀ ε : ℝ, 0 < ε →
      ∀ i k : Particle (j+1), (lowerNeighbor i = some (k.1.val,k.2.val) ∨
        upperNeighbor i = some (k.1.val,k.2.val)) →
      (∫⁻ x, ENNReal.ofReal (besqGapHalfCurvatureCost ε (x i.1 i.2) (x k.1 k.2))
        ∂zeroEntranceArrayLaw (Nat.succ_pos j) δ μ t) ≤ C := by
  let ν := δ/2-1
  let θ := μ.val (Fin.last j)/2
  let m := ∑ i : Fin (j+1), i.val
  let A : ℝ := (∏ i : Fin (j+1), (1/2 : ℝ)^i.val) /
    ∏ i : Fin (j+1), doubleBesselZeroCoefficient ν i.val
  let B : ℝ≥0∞ := ∫⁻ y in positiveChamber (j+1),
    ENNReal.ofReal (besqArrayTerminalMomentEnvelope ν θ m y)
  have hν : 0 ≤ ν := by dsimp [ν]; linarith
  have hθ : 0 ≤ θ := div_nonneg (μ.property.1 _) (by norm_num)
  have hB : B < ∞ := lintegral_besqArrayTerminalMomentEnvelope_lt_top hν hθ m
  refine ⟨ENNReal.ofReal A * (8 : ℝ≥0∞)^m * B, ?_,fun t ht ht1 ε hε i k hNeighbor => ?_⟩
  · finiteness
  have hM : Measurable (fun yz : Row (j+1) × (BesqOriginPairSlot j → ℝ × ℝ) =>
      ∏ p : BesqOriginPairSlot j, besqGibbsPairBoxWeight ν 0 0 (2*yz.1 (Fin.last j)) (yz.2 p)) := by
    apply Finset.measurable_prod
    intro p _
    have hR : Measurable (fun yz : Row (j+1) × (BesqOriginPairSlot j → ℝ × ℝ) =>
      2*yz.1 (Fin.last j)) := ((measurable_pi_apply (Fin.last j)).comp measurable_fst).const_mul _
    have hZ : Measurable (fun yz : Row (j+1) × (BesqOriginPairSlot j → ℝ × ℝ) => yz.2 p) :=
      (measurable_pi_apply p).comp measurable_snd
    exact (measurable_besqGibbsPairBoxWeight_joint hν 0 0).comp (hR.prodMk hZ)
  have hCost := lintegral_zeroEntranceArrayLaw_le_of_pair_cost j δ hδ μ hμ ht ht1
    (besqOriginNeighborCost j ε i k) (measurable_besqOriginNeighborCost j ε hε i k) (8^m) hM
    (lintegral_besqOriginNeighbor_pair_section_le j hν hε i k hNeighbor
      (fun R hR p q hpq => lintegral_besq_full_slots_cross_contact_le_pow hν
        (fun _ => 0) (fun _ => 0) (fun _ => le_rfl) (fun _ => le_rfl) hR hε p q hpq.symm))
  simpa only [besqOriginNeighborCost,MeasurableEquiv.symm_apply_apply] using hCost

end MatrixBMDrift.AppendixB
