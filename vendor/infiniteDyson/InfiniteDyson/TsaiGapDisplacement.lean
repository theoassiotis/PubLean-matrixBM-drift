module

public import InfiniteDyson.TsaiBufferedBlockBounds
public import InfiniteDyson.TsaiCommonBlockEvent
public import InfiniteDyson.SummedGapDisplacement

/-! Final deterministic assembly of the finite-volume gap displacement
estimate in Assiotis–Li, arXiv:2609.26386v1, Lemma 8.17, (8.46)–(8.50).
Any common lower infinite gap field is supplied explicitly; its existence
is not an assumption hidden in the finite-volume conclusions. -/

@[expose] public section
open Set Filter MeasureTheory
open scoped BigOperators NNReal Topology
namespace InfiniteDyson
noncomputable section

/-- The source one-sided density at its selected anchors. -/
def tsaiAnchorDensity (κ ρ : ℝ) : ℝ := ρ/(4*(1+(2 : ℝ)^(1/κ+2)))

/-- The four source anchors for a nonempty core, with exact opposite
half-open endpoint conventions and all directed lower bounds retained. -/
structure TsaiWindowAnchors (m : ℤ → ℤ) (d : ℤ) (ell : ℤ → ℝ) (c : ℝ) where
  leftPlus : ℤ
  leftMinus : ℤ
  rightPlus : ℤ
  rightMinus : ℤ
  leftPlus_mem : leftPlus ∈ Finset.Ico (m (-1)) 0
  leftMinus_mem : leftMinus ∈ Finset.Ioc (m (-1)) 0
  rightPlus_mem : rightPlus ∈ Finset.Ico (m d) (m (d+1))
  rightMinus_mem : rightMinus ∈ Finset.Ioc (m d) (m (d+1))
  leftPlus_lower : ∀ r > leftPlus, c*((r-leftPlus : ℤ) : ℝ) ≤ intervalGapMass ell leftPlus r
  leftMinus_lower : ∀ r < leftMinus, c*((leftMinus-r : ℤ) : ℝ) ≤ intervalGapMass ell r leftMinus
  rightPlus_lower : ∀ r > rightPlus, c*((r-rightPlus : ℤ) : ℝ) ≤ intervalGapMass ell rightPlus r
  rightMinus_lower : ∀ r < rightMinus, c*((rightMinus-r : ℤ) : ℝ) ≤ intervalGapMass ell r rightMinus

/-- The checked common block event supplies the four anchors needed by
(8.46) and (8.48) on every fixed grid interval. -/
theorem TsaiCommonBlockBounds.windowAnchors
    {Ω : Type*} [MeasurableSpace Ω] {κ ρ β : ℝ} {T : Time} {n k : ℕ}
    {Q : Fin (n+1) → ℤ → Time → Ω → ℝ} {ell : ℤ → Time → Ω → ℝ}
    {B : Particles Ω} {ω : Ω}
    (h : TsaiCommonBlockBounds κ ρ β T n Q ell B k ω)
    (hκ : 0 < κ) (hκ1 : κ < 1) (d : ℤ) (j : Fin n) :
    Nonempty (TsaiWindowAnchors (tsaiBlockBoundary (1/κ) (k+2)) d
      (fun i => tsaiIntervalInf T n ell j i ω) (tsaiAnchorDensity κ ρ)) := by
  have hθ : 1 < 1/κ := (lt_div_iff₀ hκ).mpr (by linarith)
  have hzero := tsaiBlockBoundary_zero hθ (k+2)
  have ha := h.2.2.2.2.2.1
  obtain ⟨lp, hlp, hlpl⟩ := (ha (-1) j).1
  obtain ⟨lm, hlm, hlml⟩ := (ha (-1) j).2
  obtain ⟨rp, hrp, hrpl⟩ := (ha d j).1
  obtain ⟨rm, hrm, hrml⟩ := (ha d j).2
  rw [show (-1 : ℤ)+1 = 0 by omega, hzero] at hlp hlm
  exact ⟨⟨lp, lm, rp, rm, hlp, hlm, hrp, hrm, hlpl, hlml, hrpl, hrml⟩⟩

/-- A coordinatewise lower gap field transfers its finite cumulative sums
to particle differences, with the physical active interval explicit. -/
theorem intervalGapMass_le_particle_difference {x ell : ℤ → ℝ} {L U a b : ℤ}
    (hab : a ≤ b) (hL : L ≤ a) (hU : b ≤ U)
    (hgap : ∀ i ∈ Finset.Ico L U, ell i ≤ realGaps x i) :
    intervalGapMass ell a b ≤ x b-x a := by
  rw [← sum_realGaps_Ico x hab]
  exact Finset.sum_le_sum (fun i hi => hgap i
    (Finset.Ico_subset_Ico hL hU hi))

/-- An anchor interval containing a nonempty core has strictly ordered
particle endpoints within the finite row. -/
theorem BufferedCoreGeometry.anchor_particle_support {m : ℤ → ℤ}
    (hm : StrictMono m) (hm0 : m 0 = 0) {L U M : ℤ}
    (g : BufferedCoreGeometry m L U M) (hd : 0 < g.cut) {r s : ℤ}
    (hr : r ∈ Set.Icc (m (-1)) 0) (hs : s ∈ Set.Icc (m g.cut) (m (g.cut+1))) :
    r < s ∧ L ≤ r ∧ s ≤ U ∧ Finset.Icc r s ⊆ Finset.Icc L U := by
  obtain ⟨hcore, hactive, _, _⟩ := g.anchor_interval_geometry hm hm0 hd hr hs
  have hne := (g.core_nonempty_iff hm hm0).mpr hd
  have hrs : r < s := Finset.nonempty_Ico.mp (hne.mono hcore)
  obtain ⟨hL, hU⟩ := (Finset.Ico_subset_Ico_iff hrs).mp hactive
  exact ⟨hrs, hL, hU, Finset.Icc_subset_Icc hL hU⟩

/-- The inward and outward source anchors give both logarithmic
interaction bounds (8.46),(8.48) for the actual finite ordered row. -/
theorem TsaiWindowAnchors.interaction_bounds {m : ℤ → ℤ}
    (hm : StrictMono m) (hm0 : m 0 = 0) {L U M : ℤ}
    (g : BufferedCoreGeometry m L U M) (hd : 0 < g.cut)
    {ell x : ℤ → ℝ} {c : ℝ} (a : TsaiWindowAnchors m g.cut ell c)
    (hc : 0 < c) (hx : StrictMonoOn x (Set.Icc L U))
    (hgap : ∀ i ∈ Finset.Ico L U, ell i ≤ realGaps x i) :
    summedGapUpper x a.leftPlus a.rightMinus ≤
      c⁻¹*(1+Real.log ((a.rightMinus-a.leftPlus : ℤ) : ℝ)) ∧
    summedGapLower (Finset.Icc L U) x a.leftMinus a.rightPlus ≤
      c⁻¹*(1+Real.log (1+(x a.rightPlus-x a.leftMinus)/c)) := by
  have hlp : a.leftPlus ∈ Set.Icc (m (-1)) 0 :=
    ⟨(Finset.mem_Ico.mp a.leftPlus_mem).1, (Finset.mem_Ico.mp a.leftPlus_mem).2.le⟩
  have hlm : a.leftMinus ∈ Set.Icc (m (-1)) 0 :=
    ⟨(Finset.mem_Ioc.mp a.leftMinus_mem).1.le, (Finset.mem_Ioc.mp a.leftMinus_mem).2⟩
  have hrp : a.rightPlus ∈ Set.Icc (m g.cut) (m (g.cut+1)) :=
    ⟨(Finset.mem_Ico.mp a.rightPlus_mem).1, (Finset.mem_Ico.mp a.rightPlus_mem).2.le⟩
  have hrm : a.rightMinus ∈ Set.Icc (m g.cut) (m (g.cut+1)) :=
    ⟨(Finset.mem_Ioc.mp a.rightMinus_mem).1.le, (Finset.mem_Ioc.mp a.rightMinus_mem).2⟩
  obtain ⟨hru, hLu, hUu, _⟩ := g.anchor_particle_support hm hm0 hd hlp hrm
  obtain ⟨hrl, hLl, hUl, _⟩ := g.anchor_particle_support hm hm0 hd hlm hrp
  constructor
  · apply summedGapUpper_le_log hru.le hc
    · intro i hi
      have hi' := Finset.mem_Ioc.mp hi
      exact (a.leftPlus_lower i hi'.1).trans
        (intervalGapMass_le_particle_difference hi'.1.le hLu (hi'.2.trans hUu) hgap)
    · intro i hi
      have hi' := Finset.mem_Ico.mp hi
      exact (a.rightMinus_lower i hi'.2).trans
        (intervalGapMass_le_particle_difference hi'.2.le (hLu.trans hi'.1) hUu hgap)
  · apply summedGapLower_le_log hLl hrl hUl hx hc
    · intro i hi
      have hi' := Finset.mem_Ico.mp hi
      exact (a.leftMinus_lower i hi'.2).trans
        (intervalGapMass_le_particle_difference hi'.2.le hi'.1 (by omega) hgap)
    · intro i hi
      have hi' := Finset.mem_Ioc.mp hi
      exact (a.rightPlus_lower i hi'.1).trans
        (intervalGapMass_le_particle_difference hi'.1.le (by omega) hi'.2 hgap)

/-- Literal bridge between the two independently checked source-oscillation
APIs; their definitions are identical. -/
theorem summedGapNoiseOscillation_eq_blockEndpointOscillation
    (b : ℤ → Time → ℝ) (r s : ℤ) (u₀ u₁ : Time) :
    summedGapNoiseOscillation b r s u₀ u₁ = blockEndpointOscillation b r s u₀ u₁ := rfl




theorem intervalIntegral_le_window_width {f : Time → ℝ} {u₀ u₁ u : Time} {K : ℝ}
    (hu : u ∈ Icc u₀ u₁) (hK : 0 ≤ K)
    (hi : IntervalIntegrable (fun w : ℝ => f w.toNNReal) volume (u₀ : ℝ) (u : ℝ))
    (hb : ∀ t ∈ Icc u₀ u₁, f t ≤ K) :
    (∫ w in (u₀ : ℝ)..(u : ℝ), f w.toNNReal) ≤ ((u₁ : ℝ)-u₀)*K := by
  have hh : (∫ w in (u₀ : ℝ)..(u : ℝ), f w.toNNReal) ≤
      ∫ _w in (u₀ : ℝ)..(u : ℝ), K := by
    apply intervalIntegral.integral_mono_on (show (u₀ : ℝ) ≤ u from hu.1) hi
      (continuous_const.intervalIntegrable _ _)
    intro w hw
    have hw0 : 0 ≤ w := u₀.coe_nonneg.trans hw.1
    apply hb w.toNNReal
    constructor
    · rw [← NNReal.coe_le_coe, Real.coe_toNNReal w hw0]
      exact hw.1
    · rw [← NNReal.coe_le_coe, Real.coe_toNNReal w hw0]
      exact hw.2.trans hu.2
  have hc : (∫ _w in (u₀ : ℝ)..(u : ℝ), K) = ((u : ℝ)-u₀)*K := by
    simp only [intervalIntegral.integral_const, smul_eq_mul]
  rw [hc] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (sub_le_sub_right (show (u : ℝ) ≤ u₁ from hu.2) _) hK)

/-- Fixed-window deterministic consequence of the actual finite SDE and
its two buffered summed-gap inequalities. The explicit interaction and
buffer bounds are supplied by the source anchors and common block event. -/
theorem FiniteDysonSolution.ae_core_window_displacement_bound
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration Time m}
    {B X : Particles Ω} {β : ℝ} {J : Finset ℤ} {x : ℤ → ℝ}
    (hX : FiniteDysonSolution P F B β J x X) (hB : BrownianFamily P F B) (hβ : 0 ≤ β) :
    ∀ᵐ ω ∂P, ∀ rl sl ru su : ℤ,
      rl < sl → ru < su → Finset.Icc rl sl ⊆ J → Finset.Icc ru su ⊆ J →
      ∀ C : Finset ℤ, C ⊆ Finset.Ico rl sl → C ⊆ Finset.Ico ru su →
      ∀ u₀ u₁ u : Time, u ∈ Icc u₀ u₁ → ∀ Q : ℤ → ℝ,
      (∀ i ∈ Finset.Ico rl sl \ C,
        realGaps (fun j => X j u ω) i-realGaps (fun j => X j u₀ ω) i ≤ Q i) →
      ∀ Kl Ku El Eu : ℝ, 0 ≤ Kl → 0 ≤ Ku → 0 ≤ El → 0 ≤ Eu →
      (∀ v ∈ Icc u₀ u₁, summedGapLower J (fun j => X j v ω) rl sl ≤ Kl) →
      (∀ v ∈ Icc u₀ u₁, summedGapUpper (fun j => X j v ω) ru su ≤ Ku) →
      summedGapNoiseOscillation (fun i t => B i t ω) rl sl u₀ u₁ +
        (∑ i ∈ Finset.Ico rl sl \ C, Q i) ≤ El →
      summedGapNoiseOscillation (fun i t => B i t ω) ru su u₀ u₁ +
        (∑ i ∈ Finset.Ico ru su \ C, realGaps (fun j => X j u₀ ω) i) ≤ Eu →
      |(∑ i ∈ C, realGaps (fun j => X j u ω) i)-
        (∑ i ∈ C, realGaps (fun j => X j u₀ ω) i)| ≤
          β*((u₁ : ℝ)-u₀)*(Kl+Ku)+El+Eu := by
  filter_upwards [hX.ae_buffered_summed_gap_oscillation_inequalities hB hβ,
    hX.ae_summed_gap_equation] with ω hbuf heq
  intro rl sl ru su hrl hru hsubL hsubU C hCL hCU u₀ u₁ u hu Q hQ
    Kl Ku El Eu hKl hKu hEl hEu hlow hupp hElb hEub
  have hl := (hbuf rl sl hrl hsubL C hCL u₀ u₁ u hu Q hQ).1
  have hupper := (hbuf ru su hru hsubU C hCU u₀ u₁ u hu
    (fun i => realGaps (fun j => X j u ω) i-realGaps (fun j => X j u₀ ω) i)
    (fun _ _ => le_rfl)).2
  have hIl := intervalIntegral_le_window_width hu hKl (heq rl sl hrl hsubL u₀ u).2.1 hlow
  have hIu := intervalIntegral_le_window_width hu hKu (heq ru su hru hsubU u₀ u).1 hupp
  have hbl := mul_le_mul_of_nonneg_left hIl hβ
  have hbu := mul_le_mul_of_nonneg_left hIu hβ
  have hwidth : 0 ≤ (u₁ : ℝ)-u₀ := sub_nonneg.mpr (show (u₀ : ℝ) ≤ u₁ from hu.1.trans hu.2)
  have hKlterm := mul_nonneg (mul_nonneg hβ hwidth) hKl
  have hKuterm := mul_nonneg (mul_nonneg hβ hwidth) hKu
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

/-- An explicit row-independent coefficient absorbing a logarithm into
the positive sublinear power used in (8.49). -/
def tsaiLogPowerCap (a K : ℝ) : ℝ := 1+|Real.log K|+(2 : ℝ)^a/a

/-- The elementary logarithm-to-power conversion used after (8.48). -/
theorem one_add_log_scaled_integer_le {a K : ℝ} (ha : 0 < a) (hK : 0 < K)
    {M : ℤ} (hM : 0 ≤ M) :
    1+Real.log (K*(1+(M : ℝ))) ≤ tsaiLogPowerCap a K*(1+|(M : ℝ)|^a) := by
  have hMr : (0 : ℝ) ≤ M := by exact_mod_cast hM
  have htwo : (1 : ℝ) ≤ (2 : ℝ)^a := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num) ha.le
  have hp : (1+(M : ℝ))^a ≤ (2 : ℝ)^a*(1+|(M : ℝ)|^a) := by
    by_cases hzero : M = 0
    · simpa only [hzero, Int.cast_zero, add_zero, abs_zero, Real.one_rpow, Real.zero_rpow ha.ne', mul_one] using htwo
    · have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (show (1 : ℤ) ≤ M by omega)
      have hh := Real.rpow_le_rpow (show 0 ≤ 1+(M : ℝ) by positivity)
        (show 1+(M : ℝ) ≤ 2*(M : ℝ) by linarith) ha.le
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hMr] at hh
      rw [abs_of_nonneg hMr]
      nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) a]
  have hl := Real.log_le_rpow_div (show 0 ≤ 1+(M : ℝ) by positivity) ha
  have hdiv := div_le_div_of_nonneg_right hp ha.le
  have hw : 1 ≤ 1+|(M : ℝ)|^a := by linarith [Real.rpow_nonneg (abs_nonneg (M : ℝ)) a]
  have hbase := mul_le_mul_of_nonneg_left hw (show 0 ≤ 1+|Real.log K| by positivity)
  rw [Real.log_mul hK.ne' (by positivity : 1+(M : ℝ) ≠ 0)]
  dsimp only [tsaiLogPowerCap]
  have hcancel : ((2 : ℝ)^a*(1+|(M : ℝ)|^a))/a = ((2 : ℝ)^a/a)*(1+|(M : ℝ)|^a) := by ring
  rw [hcancel] at hdiv
  nlinarith [le_abs_self (Real.log K)]

/-- The two actual logarithmic interaction bounds have coefficients
independent of the finite row and target. The common event enters through
the explicit lower gap field and the actual per-block whole-horizon mass. -/
theorem TsaiWindowAnchors.uniform_interaction_caps {m : ℤ → ℤ}
    (hm : StrictMono m) (hm0 : m 0 = 0) {L U M : ℤ}
    (g : BufferedCoreGeometry m L U M) (hd : 0 < g.cut)
    {ell x q : ℤ → ℝ} {c Cl Cq D a : ℝ} (anchors : TsaiWindowAnchors m g.cut ell c)
    (hc : 0 < c) (hCl : 0 ≤ Cl) (hCq : 0 ≤ Cq) (hD : 0 ≤ D)
    (ha : 0 < a) (ha1 : a ≤ 1)
    (hsize : bufferedNeighborSize g ≤ D*(1+|(M : ℝ)|^a))
    (hx : StrictMonoOn x (Set.Icc L U))
    (hgap : ∀ i ∈ Finset.Ico L U, ell i ≤ realGaps x i)
    (hq : ∀ i, 0 ≤ q i) (hupper : ∀ i ∈ Finset.Ico L U, realGaps x i ≤ Cl+q i)
    (hblock : ∀ b, (∑ i ∈ integerGapBlock m b, q i) ≤ Cq*(integerGapBlock m b).card) :
    summedGapUpper x anchors.leftPlus anchors.rightMinus ≤
      (c⁻¹*tsaiLogPowerCap a (1+D))*(1+|(M : ℝ)|^a) ∧
    summedGapLower (Finset.Icc L U) x anchors.leftMinus anchors.rightPlus ≤
      (c⁻¹*tsaiLogPowerCap a (1+(Cl+Cq)*(1+D)/c))*(1+|(M : ℝ)|^a) := by
  have hlp : anchors.leftPlus ∈ Set.Icc (m (-1)) 0 :=
    ⟨(Finset.mem_Ico.mp anchors.leftPlus_mem).1, (Finset.mem_Ico.mp anchors.leftPlus_mem).2.le⟩
  have hlm : anchors.leftMinus ∈ Set.Icc (m (-1)) 0 :=
    ⟨(Finset.mem_Ioc.mp anchors.leftMinus_mem).1.le, (Finset.mem_Ioc.mp anchors.leftMinus_mem).2⟩
  have hrp : anchors.rightPlus ∈ Set.Icc (m g.cut) (m (g.cut+1)) :=
    ⟨(Finset.mem_Ico.mp anchors.rightPlus_mem).1, (Finset.mem_Ico.mp anchors.rightPlus_mem).2.le⟩
  have hrm : anchors.rightMinus ∈ Set.Icc (m g.cut) (m (g.cut+1)) :=
    ⟨(Finset.mem_Ioc.mp anchors.rightMinus_mem).1.le, (Finset.mem_Ioc.mp anchors.rightMinus_mem).2⟩
  obtain ⟨hru, hLu, hUu, _⟩ := g.anchor_particle_support hm hm0 hd hlp hrm
  obtain ⟨hrl, hLl, hUl, _⟩ := g.anchor_particle_support hm hm0 hd hlm hrp
  have hM0 : 0 ≤ M := g.core_endpoint_nonneg.trans g.core_endpoint_le
  have hMr : (0 : ℝ) ≤ M := by exact_mod_cast hM0
  have hw := integer_sublinear_weight_le ha ha1 hM0
  have hsize' := hsize.trans (mul_le_mul_of_nonneg_left hw hD)
  have hlength := g.anchor_interval_card_real_le hm hm0 hd hlp hrm
  have hcard : ((Finset.Ico anchors.leftPlus anchors.rightMinus).card : ℝ) =
      ((anchors.rightMinus-anchors.leftPlus : ℤ) : ℝ) := by
    exact_mod_cast Int.card_Ico_of_le anchors.leftPlus anchors.rightMinus hru.le
  rw [hcard] at hlength
  have hlength' : ((anchors.rightMinus-anchors.leftPlus : ℤ) : ℝ) ≤
      (1+D)*(1+(M : ℝ)) := by
    change _ ≤ (M : ℝ)+bufferedNeighborSize g at hlength
    nlinarith
  have hspan := g.anchor_gap_span_linear_le hm hm0 hd hlm hrp hCl hCq ha ha1 hD hsize hq
    (fun i hi => hupper i ((g.anchor_interval_geometry hm hm0 hd hlm hrp).2.1 hi)) hblock
  rw [sum_realGaps_Ico x hrl.le] at hspan
  have hzpos : 0 < x anchors.rightPlus-x anchors.leftMinus :=
    sub_pos.mpr (hx ⟨hLl, by omega⟩ ⟨by omega, hUl⟩ hrl)
  have hzcap : 1+(x anchors.rightPlus-x anchors.leftMinus)/c ≤
      (1+(Cl+Cq)*(1+D)/c)*(1+(M : ℝ)) := by
    have hh := div_le_div_of_nonneg_right hspan hc.le
    have he : ((Cl+Cq)*(1+D)*(1+(M : ℝ)))/c = ((Cl+Cq)*(1+D)/c)*(1+(M : ℝ)) := by ring
    rw [he] at hh
    nlinarith
  obtain ⟨hu, hl⟩ := anchors.interaction_bounds hm hm0 g hd hc hx hgap
  constructor
  · have hlog := Real.log_le_log (show 0 < ((anchors.rightMinus-anchors.leftPlus : ℤ) : ℝ) by exact_mod_cast sub_pos.mpr hru) hlength'
    have hpower := one_add_log_scaled_integer_le ha (show 0 < 1+D by positivity) hM0
    have hh := mul_le_mul_of_nonneg_left (show 1+Real.log (((anchors.rightMinus-anchors.leftPlus : ℤ) : ℝ)) ≤
      tsaiLogPowerCap a (1+D)*(1+|(M : ℝ)|^a) by linarith) (inv_nonneg.mpr hc.le)
    nlinarith
  · have hlog := Real.log_le_log (show 0 < 1+(x anchors.rightPlus-x anchors.leftMinus)/c by positivity) hzcap
    have hK : 0 < 1+(Cl+Cq)*(1+D)/c := by positivity
    have hpower := one_add_log_scaled_integer_le ha hK hM0
    have hh := mul_le_mul_of_nonneg_left (show 1+Real.log (1+(x anchors.rightPlus-x anchors.leftMinus)/c) ≤
      tsaiLogPowerCap a (1+(Cl+Cq)*(1+D)/c)*(1+|(M : ℝ)|^a) by linarith) (inv_nonneg.mpr hc.le)
    nlinarith

/-- Finite-grid telescoping in (8.49). Every intermediate time is handled
by the grid interval containing it, so no time-discretization error appears. -/
theorem tsai_grid_displacement_bound {T : Time} (hT : 0 < T) {n : ℕ} (hn : 0 < n)
    (F : Time → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hwindow : ∀ j : Fin n, ∀ u ∈ Icc (tsaiTimeGrid T n j.castSucc) (tsaiTimeGrid T n j.succ),
      |F u-F (tsaiTimeGrid T n j.castSucc)| ≤ K) :
    ∀ u ≤ T, |F u-F 0| ≤ (n : ℝ)*K := by
  have hg : ∀ j : Fin (n+1), |F (tsaiTimeGrid T n j)-F 0| ≤ (j.val : ℝ)*K := by
    intro j
    induction j using Fin.induction with
    | zero => simp only [tsaiTimeGrid_zero, sub_self, abs_zero, Fin.val_zero, Nat.cast_zero, zero_mul, le_refl]
    | succ j ih =>
      have hh := hwindow j (tsaiTimeGrid T n j.succ)
        ⟨(tsaiTimeGrid_strictMono hT hn Fin.castSucc_lt_succ).le, le_rfl⟩
      have ht := (abs_sub_le (F (tsaiTimeGrid T n j.succ)) (F (tsaiTimeGrid T n j.castSucc)) (F 0)).trans
        (add_le_add hh ih)
      simpa only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm] using! ht
  intro u hu
  obtain ⟨j, hj⟩ := exists_tsai_time_grid_interval T hn hu
  have hh := (abs_sub_le (F u) (F (tsaiTimeGrid T n j.castSucc)) (F 0)).trans
    (add_le_add (hwindow j u hj) (hg j.castSucc))
  have hjn : (j.val : ℝ)+1 ≤ n := by exact_mod_cast j.isLt
  have hmul := mul_le_mul_of_nonneg_right hjn hK
  have hmul' : K+(j.castSucc.val : ℝ)*K ≤ (n : ℝ)*K := by
    simpa only [Fin.val_castSucc, add_mul, one_mul, add_comm] using! hmul
  exact hh.trans hmul'

/-- Source core and fringe recombine to the exact positive clipped-target
sum. The time-zero identity is explicit and can be supplied by the actual
finite SDE's Brownian zero-start equation. -/
theorem buffered_core_fringe_displacement_bound {m : ℤ → ℤ} {L U M : ℤ}
    (g : BufferedCoreGeometry m L U M) (z : Time → ℤ → ℝ) (l : ℤ → ℝ)
    {T : Time} {Ccore Cfringe W : ℝ}
    (hzero : ∀ i ∈ bufferedBlockCore m L U M, z 0 i = l i)
    (hcore : ∀ u ≤ T, |(∑ i ∈ bufferedBlockCore m L U M, z u i)-
      (∑ i ∈ bufferedBlockCore m L U M, z 0 i)| ≤ Ccore*W)
    (hfringe : ∀ u ≤ T, |∑ i ∈ bufferedBlockFringe m L U M, (z u i-l i)| ≤ Cfringe*W) :
    ∀ u ≤ T, |∑ i ∈ Finset.Ico 0 M, (z u i-l i)| ≤ (Ccore+Cfringe)*W := by
  have hsub : bufferedBlockCore m L U M ⊆ Finset.Ico 0 M := by
    rw [g.core_eq]
    exact Finset.Ico_subset_Ico le_rfl g.core_endpoint_le
  intro u hu
  have he : (∑ i ∈ Finset.Ico 0 M, (z u i-l i)) =
      (∑ i ∈ bufferedBlockCore m L U M, (z u i-l i)) +
      ∑ i ∈ bufferedBlockFringe m L U M, (z u i-l i) := by
    rw [bufferedBlockFringe]
    have hh := Finset.sum_sdiff hsub (f := fun i => z u i-l i)
    linarith
  rw [he]
  have hcore' : |∑ i ∈ bufferedBlockCore m L U M, (z u i-l i)| ≤ Ccore*W := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_congr rfl hzero]
    exact hcore u hu
  exact (abs_add_le _ _).trans (by nlinarith [hfringe u hu])

/-- The deterministic whole-horizon Bessel block coefficient in (8.33c). -/
def tsaiWholeMassCap (β : ℝ) (T : Time) : ℝ :=
  4*brownianPrefixMeanConstant*Real.sqrt (T : ℝ)+Real.sqrt (2*β*(T : ℝ))+1

/-- Explicit row-independent constant for one grid window. -/
def tsaiCoreWindowConstant (β : ℝ) (T : Time) (c Cl Cs Cw Cb D a : ℝ) : ℝ :=
  β*(T : ℝ)*(c⁻¹*tsaiLogPowerCap a (1+D)+
    c⁻¹*tsaiLogPowerCap a (1+(Cl+Cw)*(1+D)/c))+(4*Cb+Cs+Cl+Cw)*D

theorem tsaiLogPowerCap_nonneg {a : ℝ} (ha : 0 < a) (K : ℝ) : 0 ≤ tsaiLogPowerCap a K := by
  dsimp only [tsaiLogPowerCap]
  positivity

/-- Actual finite-SDE fixed-window estimate from the common block event.
The only displayed path inputs are the original lower-gap comparison and
the checked initial/elapsed Bessel comparisons. The constant is independent
of the finite row, the target and the selected grid interval. -/
theorem FiniteDysonSolution.ae_tsai_core_window_bound
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration Time mΩ}
    {B X : Particles Ω} {β κ ρ : ℝ} {L U : ℤ} {x : ℤ → ℝ}
    (hX : FiniteDysonSolution P F B β (Finset.Icc L U) x X)
    (hB : BrownianFamily P F B) (hβ : 0 ≤ β) (hκ : 0 < κ) (hκ1 : κ < 1) (hρ : 0 < ρ)
    {T : Time} (hT : 0 < T) {n : ℕ} (hn : 0 < n)
    (Q : Fin (n+1) → ℤ → Time → Ω → ℝ) (ell : ℤ → Time → Ω → ℝ) :
    ∀ᵐ ω ∂P, ∀ k : ℕ, TsaiCommonBlockBounds κ ρ β T n Q ell B k ω →
      ∀ Cl D : ℝ, 0 ≤ Cl → 0 ≤ D → ∀ M : ℤ,
      ∀ g : BufferedCoreGeometry (tsaiBlockBoundary (1/κ) (k+2)) L U M,
      0 < g.cut → bufferedNeighborSize g ≤ D*(1+|(M : ℝ)|^(1-κ)) →
      (∀ i, 0 ≤ besselPrefixSup (fun t => Q 0 i t ω) 0 T) →
      (∀ j : Fin n, ∀ i, 0 ≤ besselPrefixSup (fun t => Q j.castSucc i t ω) 0 (T/(n : Time))) →
      (∀ t ≤ T, ∀ i ∈ Finset.Ico L U,
        realGaps (fun z => X z t ω) i ≤ Cl+besselPrefixSup (fun v => Q 0 i v ω) 0 T) →
      (∀ t ≤ T, ∀ i ∈ Finset.Ico L U, ell i t ω ≤ realGaps (fun z => X z t ω) i) →
      (∀ j : Fin n, ∀ t ∈ Icc (tsaiTimeGrid T n j.castSucc) (tsaiTimeGrid T n j.succ),
        ∀ i ∈ Finset.Ico L U,
        realGaps (fun z => X z t ω) i-realGaps (fun z => X z (tsaiTimeGrid T n j.castSucc) ω) i ≤
          besselPrefixSup (fun v => Q j.castSucc i v ω) 0 (T/(n : Time))) →
      ∀ j : Fin n, ∀ t ∈ Icc (tsaiTimeGrid T n j.castSucc) (tsaiTimeGrid T n j.succ),
      |(∑ i ∈ bufferedBlockCore (tsaiBlockBoundary (1/κ) (k+2)) L U M,
          realGaps (fun z => X z t ω) i)-
        (∑ i ∈ bufferedBlockCore (tsaiBlockBoundary (1/κ) (k+2)) L U M,
          realGaps (fun z => X z (tsaiTimeGrid T n j.castSucc) ω) i)| ≤
        tsaiCoreWindowConstant β T (tsaiAnchorDensity κ ρ) Cl (ρ/4) (tsaiWholeMassCap β T)
          (2*Real.sqrt (T : ℝ)) D (1-κ) * (1+|(M : ℝ)|^(1-κ)) := by
  have hbc := ae_all_iff.mpr (fun i => (hB.1 i).1.cont)
  filter_upwards [hX.ae_core_window_displacement_bound hB hβ, hX.2, hbc] with ω hmaster hω hcont
  intro k hcommon Cl D hCl hD M g hd hsize hqw hqs hupper hbelow hinc j t ht
  let m := tsaiBlockBoundary (1/κ) (k+2)
  let c := tsaiAnchorDensity κ ρ
  let Cw := tsaiWholeMassCap β T
  let Cb := 2*Real.sqrt (T : ℝ)
  let W := 1+|(M : ℝ)|^(1-κ)
  let N := bufferedNeighborSize g
  let qw := fun i => besselPrefixSup (fun v => Q 0 i v ω) 0 T
  let qs := fun i => besselPrefixSup (fun v => Q j.castSucc i v ω) 0 (T/(n : Time))
  have hθ : 1 < 1/κ := (lt_div_iff₀ hκ).mpr (by linarith)
  have hm : StrictMono m := tsaiBlockBoundary_strictMono hθ (by omega)
  have hm0 : m 0 = 0 := tsaiBlockBoundary_zero hθ (k+2)
  have hc : 0 < c := by dsimp only [c, tsaiAnchorDensity]; positivity
  have hCw : 0 ≤ Cw := by dsimp only [Cw, tsaiWholeMassCap]; positivity [brownianPrefixMeanConstant_nonneg]
  have hCb : 0 ≤ Cb := by dsimp only [Cb]; positivity
  have hW : 0 ≤ W := by dsimp only [W]; positivity
  have hN : 0 ≤ N := by dsimp only [N, bufferedNeighborSize]; positivity
  have hmass (b : ℤ) : (∑ i ∈ integerGapBlock m b, qw i) ≤ Cw*(integerGapBlock m b).card := hcommon.2.2.1 b
  have hshort (b : ℤ) : (∑ i ∈ integerGapBlock m b, qs i) ≤ (ρ/4)*(integerGapBlock m b).card := hcommon.2.1 b j
  have hvertex (b i : ℤ) (hi : i ∈ Finset.Icc (m b) (m (b+1))) :
      compactPrefixAbs (fun v => B i v ω) T ≤ Cb*Real.sqrt ((integerGapBlock m b).card : ℝ) := hcommon.2.2.2.1 b i hi
  have hbabs (i : ℤ) (v : Time) (hv : v ≤ T) : |B i v ω| ≤ compactPrefixAbs (fun v => B i v ω) T :=
    le_compactPrefixAbs (hcont i) hv
  obtain ⟨anchors⟩ := hcommon.windowAnchors hκ hκ1 g.cut j
  have hlp : anchors.leftPlus ∈ Set.Icc (m (-1)) 0 :=
    ⟨(Finset.mem_Ico.mp anchors.leftPlus_mem).1, (Finset.mem_Ico.mp anchors.leftPlus_mem).2.le⟩
  have hlm : anchors.leftMinus ∈ Set.Icc (m (-1)) 0 :=
    ⟨(Finset.mem_Ioc.mp anchors.leftMinus_mem).1.le, (Finset.mem_Ioc.mp anchors.leftMinus_mem).2⟩
  have hrp : anchors.rightPlus ∈ Set.Icc (m g.cut) (m (g.cut+1)) :=
    ⟨(Finset.mem_Ico.mp anchors.rightPlus_mem).1, (Finset.mem_Ico.mp anchors.rightPlus_mem).2.le⟩
  have hrm : anchors.rightMinus ∈ Set.Icc (m g.cut) (m (g.cut+1)) :=
    ⟨(Finset.mem_Ioc.mp anchors.rightMinus_mem).1.le, (Finset.mem_Ioc.mp anchors.rightMinus_mem).2⟩
  obtain ⟨hrl, hLl, hUl, hsubL⟩ := g.anchor_particle_support hm hm0 hd hlm hrp
  obtain ⟨hru, hLu, hUu, hsubU⟩ := g.anchor_particle_support hm hm0 hd hlp hrm
  have hgrid : tsaiTimeGrid T n j.castSucc ≤ tsaiTimeGrid T n j.succ :=
    (tsaiTimeGrid_strictMono hT hn Fin.castSucc_lt_succ).le
  have hgridT := tsaiTimeGrid_le T hn j.succ
  have hgeomL := g.anchor_interval_geometry hm hm0 hd hlm hrp
  have hgeomU := g.anchor_interval_geometry hm hm0 hd hlp hrm
  let Ku := c⁻¹*tsaiLogPowerCap (1-κ) (1+D)
  let Kl := c⁻¹*tsaiLogPowerCap (1-κ) (1+(Cl+Cw)*(1+D)/c)
  have hKu : 0 ≤ Ku := mul_nonneg (inv_nonneg.mpr hc.le) (tsaiLogPowerCap_nonneg (by linarith) _)
  have hKl : 0 ≤ Kl := mul_nonneg (inv_nonneg.mpr hc.le) (tsaiLogPowerCap_nonneg (by linarith) _)
  have hcaps (v : Time) (hv : v ∈ Icc (tsaiTimeGrid T n j.castSucc) (tsaiTimeGrid T n j.succ)) :=
    anchors.uniform_interaction_caps hm hm0 g hd hc hCl hCw hD (by linarith : 0 < 1-κ) (by linarith : 1-κ ≤ 1)
      hsize (fun a ha b hb hab => hω.2.1 v a b (Finset.mem_Icc.mpr ha) (Finset.mem_Icc.mpr hb) hab)
      (fun i hi => ((hcommon.2.2.2.2.2.2 j i).2 v hv).trans (hbelow v (hv.2.trans hgridT) i hi))
      hqw (hupper v (hv.2.trans hgridT)) hmass
  have hOl := g.anchor_oscillation_le hm0 hlm hrp hCb hgrid hgridT hbabs hvertex
  have hOu := g.anchor_oscillation_le hm0 hlp hrm hCb hgrid hgridT hbabs hvertex
  have hQl := g.anchor_buffer_mass_le hm hm0 hd hlm hrp (hqs j) hshort
  have hZu := g.anchor_buffer_gap_mass_le hm hm0 hd hlp hrm hCl hqw
    (fun i hi => hupper (tsaiTimeGrid T n j.castSucc) (tsaiTimeGrid_le T hn j.castSucc) i
      (hgeomU.2.1 (Finset.mem_sdiff.mp hi).1)) hmass
  have hEl : summedGapNoiseOscillation (fun i v => B i v ω) anchors.leftMinus anchors.rightPlus
      (tsaiTimeGrid T n j.castSucc) (tsaiTimeGrid T n j.succ)+
      (∑ i ∈ Finset.Ico anchors.leftMinus anchors.rightPlus \ bufferedBlockCore m L U M, qs i) ≤ (2*Cb+ρ/4)*N := by
    rw [summedGapNoiseOscillation_eq_blockEndpointOscillation]
    exact (add_le_add hOl hQl).trans_eq (by ring)
  have hEu : summedGapNoiseOscillation (fun i v => B i v ω) anchors.leftPlus anchors.rightMinus
      (tsaiTimeGrid T n j.castSucc) (tsaiTimeGrid T n j.succ)+
      (∑ i ∈ Finset.Ico anchors.leftPlus anchors.rightMinus \ bufferedBlockCore m L U M,
        realGaps (fun z => X z (tsaiTimeGrid T n j.castSucc) ω) i) ≤ (2*Cb+Cl+Cw)*N := by
    rw [summedGapNoiseOscillation_eq_blockEndpointOscillation]
    exact (add_le_add hOu hZu).trans_eq (by ring)
  have hh := hmaster anchors.leftMinus anchors.rightPlus anchors.leftPlus anchors.rightMinus hrl hru
    hsubL hsubU (bufferedBlockCore m L U M) hgeomL.1 hgeomU.1
    (tsaiTimeGrid T n j.castSucc) (tsaiTimeGrid T n j.succ) t ht qs
    (fun i hi => hinc j t ht i (hgeomL.2.1 (Finset.mem_sdiff.mp hi).1))
    (Kl*W) (Ku*W) ((2*Cb+ρ/4)*N) ((2*Cb+Cl+Cw)*N)
    (mul_nonneg hKl hW) (mul_nonneg hKu hW) (by positivity) (by positivity)
    (fun v hv => (hcaps v hv).2) (fun v hv => (hcaps v hv).1) hEl hEu
  have hwidth : (tsaiTimeGrid T n j.succ : ℝ)-tsaiTimeGrid T n j.castSucc ≤ T := by
    have hn0 := (tsaiTimeGrid T n j.castSucc).coe_nonneg
    have hgridTr : (tsaiTimeGrid T n j.succ : ℝ) ≤ T := hgridT
    linarith
  have htime := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hwidth hβ)
    (add_nonneg (mul_nonneg hKl hW) (mul_nonneg hKu hW))
  have herr := mul_le_mul_of_nonneg_left hsize (show 0 ≤ 4*Cb+ρ/4+Cl+Cw by positivity)
  dsimp only [tsaiCoreWindowConstant]
  change _ ≤ (β*(T : ℝ)*(Ku+Kl)+(4*Cb+ρ/4+Cl+Cw)*D)*W
  linarith only [hh, htime, herr]

/-- The deterministic geometric constant depends only on the regularity
exponent and the physical block scale, not on any finite system. -/
theorem exists_tsai_error_geometry_constant (κ : ℝ) (hκ : 0 < κ) (hκ1 : κ < 1) (k : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ L U M : ℤ,
      ∀ g : BufferedCoreGeometry (tsaiBlockBoundary (1/κ) (k+2)) L U M,
        ((bufferedBlockFringe (tsaiBlockBoundary (1/κ) (k+2)) L U M).card : ℝ) ≤ D*(1+|(M : ℝ)|^(1-κ)) ∧
        bufferedFringeCoverSize g ≤ D*(1+|(M : ℝ)|^(1-κ)) ∧
        bufferedNeighborSize g ≤ D*(1+|(M : ℝ)|^(1-κ)) := by
  have hθ : 1 < 1/κ := (lt_div_iff₀ hκ).mpr (by linarith)
  have he : (1/κ)*(1-κ) = 1/κ-1 := by field_simp
  exact exists_tsai_buffered_error_size_bound hθ (by linarith) he (by omega)

/-- A single fixed choice of the geometric constant, shared by all finite
systems on the same common block event. -/
def tsaiErrorGeometryConstant (κ : ℝ) (hκ : 0 < κ) (hκ1 : κ < 1) (k : ℕ) : ℝ :=
  Classical.choose (exists_tsai_error_geometry_constant κ hκ hκ1 k)

theorem tsaiErrorGeometryConstant_spec (κ : ℝ) (hκ : 0 < κ) (hκ1 : κ < 1) (k : ℕ) :
    0 < tsaiErrorGeometryConstant κ hκ hκ1 k ∧ ∀ L U M : ℤ,
      ∀ g : BufferedCoreGeometry (tsaiBlockBoundary (1/κ) (k+2)) L U M,
        ((bufferedBlockFringe (tsaiBlockBoundary (1/κ) (k+2)) L U M).card : ℝ) ≤
          tsaiErrorGeometryConstant κ hκ hκ1 k*(1+|(M : ℝ)|^(1-κ)) ∧
        bufferedFringeCoverSize g ≤ tsaiErrorGeometryConstant κ hκ hκ1 k*(1+|(M : ℝ)|^(1-κ)) ∧
        bufferedNeighborSize g ≤ tsaiErrorGeometryConstant κ hκ hκ1 k*(1+|(M : ℝ)|^(1-κ)) :=
  Classical.choose_spec (exists_tsai_error_geometry_constant κ hκ hκ1 k)

/-- The final positive-target coefficient after summing the finitely many
windows and the fringe. Its explicit arguments expose independence from
all finite-row endpoints and initial rows with the same upper-gap cap. -/
def tsaiPositiveDisplacementConstant (β κ ρ Cl : ℝ) (T : Time) (n k : ℕ)
    (hκ : 0 < κ) (hκ1 : κ < 1) : ℝ :=
  (n : ℝ)*tsaiCoreWindowConstant β T (tsaiAnchorDensity κ ρ) Cl (ρ/4) (tsaiWholeMassCap β T)
    (2*Real.sqrt (T : ℝ)) (tsaiErrorGeometryConstant κ hκ hκ1 k) (1-κ) +
    (Cl+tsaiWholeMassCap β T)*tsaiErrorGeometryConstant κ hκ hκ1 k

/-- All explicit displacement coefficients are nonnegative. -/
theorem tsaiPositiveDisplacementConstant_nonneg {β κ ρ Cl : ℝ}
    (hβ : 0 ≤ β) (hκ : 0 < κ) (hκ1 : κ < 1) (hρ : 0 < ρ) (hCl : 0 ≤ Cl)
    (T : Time) (n k : ℕ) :
    0 ≤ tsaiPositiveDisplacementConstant β κ ρ Cl T n k hκ hκ1 := by
  have hD := (tsaiErrorGeometryConstant_spec κ hκ hκ1 k).1
  have hc : 0 < tsaiAnchorDensity κ ρ := by dsimp only [tsaiAnchorDensity]; positivity
  have hCw : 0 ≤ tsaiWholeMassCap β T := by
    have hB := brownianPrefixMeanConstant_nonneg
    dsimp only [tsaiWholeMassCap]
    positivity
  have hlog1 := tsaiLogPowerCap_nonneg (by linarith : 0 < 1-κ) (1+tsaiErrorGeometryConstant κ hκ hκ1 k)
  have hlog2 := tsaiLogPowerCap_nonneg (by linarith : 0 < 1-κ)
    (1+(Cl+tsaiWholeMassCap β T)*(1+tsaiErrorGeometryConstant κ hκ hκ1 k)/tsaiAnchorDensity κ ρ)
  dsimp only [tsaiPositiveDisplacementConstant, tsaiCoreWindowConstant]
  positivity

/-- A nonnegative continuous Bessel path has a nonnegative actual prefix supremum. -/
theorem besselPrefixSup_zero_nonneg {q : Time → ℝ} (hc : Continuous q) (hq : ∀ t, 0 ≤ q t) (T : Time) :
    0 ≤ besselPrefixSup q 0 T :=
  (hq 0).trans (le_csSup ((isCompact_Icc.image hc).bddAbove) (mem_image_of_mem q ⟨le_rfl, zero_le⟩))

/-- Nonnegativity of the fixed-window coefficient used in grid telescoping. -/
theorem tsaiCoreWindowConstant_nonneg {β c Cl Cs Cw Cb D a : ℝ}
    (hβ : 0 ≤ β) (hc : 0 < c) (hCl : 0 ≤ Cl) (hCs : 0 ≤ Cs)
    (hCw : 0 ≤ Cw) (hCb : 0 ≤ Cb) (hD : 0 ≤ D) (ha : 0 < a) (T : Time) :
    0 ≤ tsaiCoreWindowConstant β T c Cl Cs Cw Cb D a := by
  have hlog1 := tsaiLogPowerCap_nonneg ha (1+D)
  have hlog2 := tsaiLogPowerCap_nonneg ha (1+(Cl+Cw)*(1+D)/c)
  dsimp only [tsaiCoreWindowConstant]
  positivity

/-- Actual positive clipped-target estimate (8.50), with explicit uniform
coefficient. All initial and elapsed Bessel comparisons are discharged by
the supplied constructed Bessel paths. The original common lower-gap
comparison remains an explicit mathematical input; no infinite existence
is inferred. The coefficient depends on the common block scale, never on
the finite row or its target. -/
theorem FiniteDysonSolution.ae_tsai_positive_gap_displacement
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration Time mΩ}
    {B X : Particles Ω} {β κ ρ Cl : ℝ} {L U : ℤ} {x : ℤ → ℝ}
    (hX : FiniteDysonSolution P F B β (Finset.Icc L U) x X)
    (hB : BrownianFamily P F B) (hβ : 0 ≤ β) (hκ : 0 < κ) (hκ1 : κ < 1) (hρ : 0 < ρ)
    (hCl : 0 ≤ Cl) (hinit : ∀ i ∈ Finset.Ico L U, realGaps x i ≤ Cl)
    {T : Time} (hT : 0 < T) {n : ℕ} (hn : 0 < n)
    (Q : Fin (n+1) → ℤ → Time → Ω → ℝ)
    (hQ : ∀ j i, ∀ᵐ ω ∂P, NonnegativeReciprocalPath β
      (fun t => brownianShift B (tsaiTimeGrid T n j) (i+1) t ω-
        brownianShift B (tsaiTimeGrid T n j) i t ω) (fun t => Q j i t ω) ∧
        ∀ t, 0 < t → 0 < Q j i t ω)
    (ell : ℤ → Time → Ω → ℝ)
    (hbelow : ∀ᵐ ω ∂P, ∀ t ≤ T, ∀ i ∈ Finset.Ico L U,
      ell i t ω ≤ realGaps (fun z => X z t ω) i) :
    ∀ᵐ ω ∂P, ∀ k : ℕ, TsaiCommonBlockBounds κ ρ β T n Q ell B k ω →
      L ≤ tsaiBlockBoundary (1/κ) (k+2) (-1) →
      ∀ target : ℤ, 0 < target → ∀ t ≤ T,
      |∑ i ∈ Finset.Ico 0 (min target U), (realGaps (fun z => X z t ω) i-realGaps x i)| ≤
        tsaiPositiveDisplacementConstant β κ ρ Cl T n k hκ hκ1 *
          (1+|((min target U : ℤ) : ℝ)|^(1-κ)) := by
  have hQzero (i : ℤ) := hQ 0 i
  simp only [tsaiTimeGrid_zero] at hQzero
  have hwhole := hX.ae_initial_elapsed_bessel_gap_bounds hB hβ T (Q 0) hQzero
  have hshort := ae_all_iff.mpr (fun j : Fin n =>
    hX.ae_elapsed_bessel_gap_bounds hβ (tsaiTimeGrid T n j.castSucc) (tsaiTimeGrid T n j.succ)
      (T/(n : Time)) (tsaiTimeGrid_strictMono hT hn Fin.castSucc_lt_succ).le
      (by rw [tsaiTimeGrid_elapsed T hn j]) (Q j.castSucc) (hQ j.castSucc))
  have hpaths := ae_all_iff.mpr (fun j => ae_all_iff.mpr (hQ j))
  have hzero := ae_all_iff.mpr (fun i => (hB.1 i).1.eval_zero_ae_eq_zero)
  filter_upwards [hX.ae_tsai_core_window_bound hB hβ hκ hκ1 hρ hT hn Q ell,
    hwhole, hshort, hpaths, hbelow, hX.2, hzero] with ω hwindow hinitial hstep hq hlow hω hbzero
  have hrowzero (i : ℤ) (hi : i ∈ Finset.Icc L U) : X i 0 ω = x i := by
    have he := (hω.2.2 i hi 0).2
    simpa only [NNReal.coe_zero, intervalIntegral.integral_same, mul_zero, add_zero, hbzero i] using he
  have hindices (i : ℤ) (hi : i ∈ Finset.Ico L U) : i ∈ Finset.Icc L U ∧ i+1 ∈ Finset.Icc L U := by
    have hi' := Finset.mem_Ico.mp hi
    exact ⟨Finset.mem_Icc.mpr ⟨hi'.1, hi'.2.le⟩, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  have hqw (i : ℤ) : 0 ≤ besselPrefixSup (fun t => Q 0 i t ω) 0 T :=
    besselPrefixSup_zero_nonneg (hq 0 i).1.1 (hq 0 i).1.2.1 T
  have hqs (j : Fin n) (i : ℤ) : 0 ≤ besselPrefixSup (fun t => Q j.castSucc i t ω) 0 (T/(n : Time)) :=
    besselPrefixSup_zero_nonneg (hq j.castSucc i).1.1 (hq j.castSucc i).1.2.1 _
  have hupper (t : Time) (ht : t ≤ T) (i : ℤ) (hi : i ∈ Finset.Ico L U) :
      realGaps (fun z => X z t ω) i ≤ Cl+besselPrefixSup (fun v => Q 0 i v ω) 0 T := by
    obtain ⟨hi0, hi1⟩ := hindices i hi
    have hh := (hinitial i hi0 hi1 t ht).2
    linarith [hinit i hi]
  have hinc (j : Fin n) (t : Time)
      (ht : t ∈ Icc (tsaiTimeGrid T n j.castSucc) (tsaiTimeGrid T n j.succ))
      (i : ℤ) (hi : i ∈ Finset.Ico L U) :=
    (hstep j i (hindices i hi).1 (hindices i hi).2 t ht).2
  intro k hcommon hL target htarget t ht
  have hconstant := tsaiPositiveDisplacementConstant_nonneg hβ hκ hκ1 hρ hCl T n k
  by_cases hMpos : 0 < min target U
  · let m := tsaiBlockBoundary (1/κ) (k+2)
    let M := min target U
    let D := tsaiErrorGeometryConstant κ hκ hκ1 k
    let W := 1+|(M : ℝ)|^(1-κ)
    let CW := tsaiCoreWindowConstant β T (tsaiAnchorDensity κ ρ) Cl (ρ/4) (tsaiWholeMassCap β T)
      (2*Real.sqrt (T : ℝ)) D (1-κ)
    have hθ : 1 < 1/κ := (lt_div_iff₀ hκ).mpr (by linarith)
    have hm : StrictMono m := tsaiBlockBoundary_strictMono hθ (by omega)
    have hm0 : m 0 = 0 := tsaiBlockBoundary_zero hθ (k+2)
    obtain ⟨g⟩ := exists_bufferedCoreGeometry hm hm0 hL hMpos.le (min_le_right target U)
    obtain ⟨hD, hsize⟩ := tsaiErrorGeometryConstant_spec κ hκ hκ1 k
    obtain ⟨hfringesize, hcoversize, hneighborsize⟩ := hsize L U M g
    have hW : 0 ≤ W := by dsimp only [W]; positivity
    have hCw : 0 ≤ tsaiWholeMassCap β T := by
      have hb := brownianPrefixMeanConstant_nonneg
      dsimp only [tsaiWholeMassCap]
      positivity
    have hc : 0 < tsaiAnchorDensity κ ρ := by dsimp only [tsaiAnchorDensity]; positivity
    have hCW : 0 ≤ CW := tsaiCoreWindowConstant_nonneg hβ hc hCl (by positivity) hCw (by positivity) hD.le (by linarith) T
    have hcorewindow (j : Fin n) (u : Time)
        (hu : u ∈ Icc (tsaiTimeGrid T n j.castSucc) (tsaiTimeGrid T n j.succ)) :
        |(∑ i ∈ bufferedBlockCore m L U M, realGaps (fun z => X z u ω) i)-
          (∑ i ∈ bufferedBlockCore m L U M, realGaps (fun z => X z (tsaiTimeGrid T n j.castSucc) ω) i)| ≤ CW*W := by
      by_cases hd : 0 < g.cut
      · exact hwindow k hcommon Cl D hCl hD.le M g hd hneighborsize hqw hqs hupper hlow hinc j u hu
      · have hempty : bufferedBlockCore m L U M = ∅ := by
          apply Finset.not_nonempty_iff_eq_empty.mp
          intro he
          exact hd ((g.core_nonempty_iff hm hm0).mp he)
        simp only [hempty, Finset.sum_empty, sub_self, abs_zero]
        exact mul_nonneg hCW hW
    have hcoreall := tsai_grid_displacement_bound hT hn
      (fun u => ∑ i ∈ bufferedBlockCore m L U M, realGaps (fun z => X z u ω) i)
      (mul_nonneg hCW hW) hcorewindow
    have htargetactive : Finset.Ico 0 M ⊆ Finset.Ico L U := clipped_positive_target_subset hm hm0 hL
    have hfringeactive : bufferedBlockFringe m L U M ⊆ Finset.Ico L U :=
      fun i hi => htargetactive (Finset.mem_sdiff.mp hi).1
    have hcoreactive : bufferedBlockCore m L U M ⊆ Finset.Ico L U := by
      rw [g.core_eq]
      exact (Finset.Ico_subset_Ico le_rfl g.core_endpoint_le).trans htargetactive
    have hgapzero (i : ℤ) (hi : i ∈ bufferedBlockCore m L U M) :
        realGaps (fun z => X z 0 ω) i = realGaps x i := by
      obtain ⟨hi0, hi1⟩ := hindices i (hcoreactive hi)
      simp only [realGaps, hrowzero i hi0, hrowzero (i+1) hi1]
    have hfringe (u : Time) (hu : u ≤ T) :
        |∑ i ∈ bufferedBlockFringe m L U M, (realGaps (fun z => X z u ω) i-realGaps x i)| ≤
          ((Cl+tsaiWholeMassCap β T)*D)*W := by
      apply g.fringe_displacement_polynomial_le hCl hCw hqw
      · intro i hi
        have hia := hfringeactive hi
        obtain ⟨hi0, hi1⟩ := hindices i hia
        refine ⟨?_, hinit i hia⟩
        have hh := (hω.2.1 0 i (i+1) hi0 hi1 (by omega)).le
        simpa only [realGaps, hrowzero i hi0, hrowzero (i+1) hi1] using sub_nonneg.mpr hh
      · intro i hi
        exact hinitial i (hindices i (hfringeactive hi)).1 (hindices i (hfringeactive hi)).2 u hu
      · exact hcommon.2.2.1
      · exact hfringesize
      · exact hcoversize
    have hh := buffered_core_fringe_displacement_bound (Ccore := (n : ℝ)*CW) g
      (fun u i => realGaps (fun z => X z u ω) i) (realGaps x) hgapzero
      (fun u hu => by simpa only [mul_assoc] using! hcoreall u hu) hfringe t ht
    exact hh
  · have hempty : Finset.Ico 0 (min target U) = ∅ := by
      ext i
      simp only [Finset.mem_Ico, Finset.notMem_empty, iff_false]
      omega
    simp only [hempty, Finset.sum_empty, abs_zero]
    exact mul_nonneg hconstant (by positivity)

end
end InfiniteDyson
