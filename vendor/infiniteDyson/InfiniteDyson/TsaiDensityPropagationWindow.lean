module

public import InfiniteDyson.TsaiDensityPropagationControls

/-! A fixed-window displacement bound for Tsai's infinite gap equation,
arXiv:1405.6692v3, Lemma 6.4, (6.29)–(6.36). The anchors are selected
from the ends of the containing blocks, so the interaction bounds are
independent of the cutoff in the absolute compression series. -/

@[expose] public section
open Set Filter MeasureTheory
open scoped BigOperators NNReal Topology
namespace InfiniteDyson
noncomputable section

/-- Inward and outward fixed-window interaction estimates, conditional
only on the one-sided interval density and the whole block mass cap. -/
theorem TsaiWindowAnchors.infinite_interaction_caps {m : ℤ → ℤ}
    (hm : StrictMono m) (hm0 : m 0 = 0) {L U M : ℤ}
    (g : BufferedCoreGeometry m L U M) (hd : 0 < g.cut)
    {ell x : ℤ → ℝ} {c C D a : ℝ} (anchors : TsaiWindowAnchors m g.cut ell c)
    (hc : 0 < c) (hC : 0 ≤ C) (hD : 0 ≤ D) (ha : 0 < a) (ha1 : a ≤ 1)
    (hsize : bufferedNeighborSize g ≤ D*(1+|(M : ℝ)|^a))
    (hx : StrictMono x) (hgap : ∀ i, ell i ≤ realGaps x i)
    (hcap : ∀ b, (∑ i ∈ integerGapBlock m b, realGaps x i) ≤ C*(integerGapBlock m b).card) :
    summedGapUpper x anchors.leftPlus anchors.rightMinus ≤
      (c⁻¹*tsaiLogPowerCap a (1+D))*(1+|(M : ℝ)|^a) ∧
    ∀ K : ℕ, Finset.Icc anchors.leftMinus anchors.rightPlus ⊆ labelBlock K →
      summedGapLower (labelBlock K) x anchors.leftMinus anchors.rightPlus ≤
        (c⁻¹*tsaiLogPowerCap a (1+C*(1+D)/c))*(1+|(M : ℝ)|^a) := by
  have hlp : anchors.leftPlus ∈ Set.Icc (m (-1)) 0 :=
    ⟨(Finset.mem_Ico.mp anchors.leftPlus_mem).1, (Finset.mem_Ico.mp anchors.leftPlus_mem).2.le⟩
  have hlm : anchors.leftMinus ∈ Set.Icc (m (-1)) 0 :=
    ⟨(Finset.mem_Ioc.mp anchors.leftMinus_mem).1.le, (Finset.mem_Ioc.mp anchors.leftMinus_mem).2⟩
  have hrp : anchors.rightPlus ∈ Set.Icc (m g.cut) (m (g.cut+1)) :=
    ⟨(Finset.mem_Ico.mp anchors.rightPlus_mem).1, (Finset.mem_Ico.mp anchors.rightPlus_mem).2.le⟩
  have hrm : anchors.rightMinus ∈ Set.Icc (m g.cut) (m (g.cut+1)) :=
    ⟨(Finset.mem_Ioc.mp anchors.rightMinus_mem).1.le, (Finset.mem_Ioc.mp anchors.rightMinus_mem).2⟩
  obtain ⟨hru, _, _, _⟩ := g.anchor_particle_support hm hm0 hd hlp hrm
  obtain ⟨hrl, _, _, _⟩ := g.anchor_particle_support hm hm0 hd hlm hrp
  have hM0 := g.core_endpoint_nonneg.trans g.core_endpoint_le
  have hw := integer_sublinear_weight_le ha ha1 hM0
  have hsize' := hsize.trans (mul_le_mul_of_nonneg_left hw hD)
  have hwidthU := g.anchor_interval_card_real_le hm hm0 hd hlp hrm
  have hcardU : ((Finset.Ico anchors.leftPlus anchors.rightMinus).card : ℝ) =
      ((anchors.rightMinus-anchors.leftPlus : ℤ) : ℝ) := by
    exact_mod_cast Int.card_Ico_of_le anchors.leftPlus anchors.rightMinus hru.le
  rw [hcardU] at hwidthU
  have hwidthU' : ((anchors.rightMinus-anchors.leftPlus : ℤ) : ℝ) ≤ (1+D)*(1+(M : ℝ)) := by
    change _ ≤ (M : ℝ)+bufferedNeighborSize g at hwidthU
    nlinarith
  have hspan := g.anchor_mass_le hm hm0 hlm hrp hC
    (fun i => (sub_pos.mpr (hx (show i < i+1 by omega))).le) hcap
  change (∑ i ∈ Finset.Ico anchors.leftMinus anchors.rightPlus, realGaps x i) ≤ _ at hspan
  rw [sum_realGaps_Ico x hrl.le] at hspan
  have hspan' : x anchors.rightPlus - x anchors.leftMinus ≤ C*((1+D)*(1+(M : ℝ))) :=
    hspan.trans (mul_le_mul_of_nonneg_left (by nlinarith) hC)
  have hzpos : 0 < x anchors.rightPlus-x anchors.leftMinus := sub_pos.mpr (hx hrl)
  have hzcap : 1+(x anchors.rightPlus-x anchors.leftMinus)/c ≤
      (1+C*(1+D)/c)*(1+(M : ℝ)) := by
    have hh := div_le_div_of_nonneg_right hspan' hc.le
    have he : (C*((1+D)*(1+(M : ℝ))))/c = (C*(1+D)/c)*(1+(M : ℝ)) := by ring
    rw [he] at hh
    have hMr : (0 : ℝ) ≤ M := by exact_mod_cast hM0
    linarith
  have hcompare {r s : ℤ} (hrs : r ≤ s) : intervalGapMass ell r s ≤ x s-x r := by
    rw [← sum_realGaps_Ico x hrs]
    exact Finset.sum_le_sum fun i _ => hgap i
  constructor
  · have hup := summedGapUpper_le_log hru.le hc
      (fun i hi => (anchors.leftPlus_lower i (Finset.mem_Ioc.mp hi).1).trans
        (hcompare (Finset.mem_Ioc.mp hi).1.le))
      (fun i hi => (anchors.rightMinus_lower i (Finset.mem_Ico.mp hi).2).trans
        (hcompare (Finset.mem_Ico.mp hi).2.le))
    have hlog := Real.log_le_log
      (show 0 < ((anchors.rightMinus-anchors.leftPlus : ℤ) : ℝ) by exact_mod_cast sub_pos.mpr hru)
      hwidthU'
    have hpower := one_add_log_scaled_integer_le ha (show 0 < 1+D by positivity) hM0
    have hterm : 1+Real.log ((anchors.rightMinus-anchors.leftPlus : ℤ) : ℝ) ≤
        tsaiLogPowerCap a (1+D)*(1+|(M : ℝ)|^a) := by linarith
    exact hup.trans (by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hterm (inv_nonneg.mpr hc.le))
  · intro K hK
    have hrK := Finset.mem_Icc.mp (hK (Finset.mem_Icc.mpr ⟨le_rfl, hrl.le⟩))
    have hsK := Finset.mem_Icc.mp (hK (Finset.mem_Icc.mpr ⟨hrl.le, le_rfl⟩))
    change -(K : ℤ) ≤ anchors.leftMinus ∧ anchors.leftMinus ≤ (K : ℤ) at hrK
    change -(K : ℤ) ≤ anchors.rightPlus ∧ anchors.rightPlus ≤ (K : ℤ) at hsK
    have hlow := summedGapLower_le_log hrK.1 hrl hsK.2 (hx.strictMonoOn _) hc
      (fun i hi => (anchors.leftMinus_lower i (Finset.mem_Ico.mp hi).2).trans
        (hcompare (Finset.mem_Ico.mp hi).2.le))
      (fun i hi => (anchors.rightPlus_lower i (Finset.mem_Ioc.mp hi).1).trans
        (hcompare (Finset.mem_Ioc.mp hi).1.le))
    have hlog := Real.log_le_log (show 0 < 1+(x anchors.rightPlus-x anchors.leftMinus)/c by positivity) hzcap
    have hpower := one_add_log_scaled_integer_le ha (show 0 < 1+C*(1+D)/c by positivity) hM0
    have hterm : 1+Real.log (1+(x anchors.rightPlus-x anchors.leftMinus)/c) ≤
        tsaiLogPowerCap a (1+C*(1+D)/c)*(1+|(M : ℝ)|^a) := by linarith
    exact hlow.trans (by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hterm (inv_nonneg.mpr hc.le))

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- The actual infinite-gap-equation bound on a buffered core over one
time-grid window. Extending the outer intervals on the two different
sides keeps the signs of the omitted buffer masses. -/
theorem LowerDensityGapSolution.ae_tsai_core_window_bound
    {F : Filtration Time mΩ} {B Y : Particles Ω} {β κ ρ δ : ℝ} {x : ℤ → ℝ}
    (hY : LowerDensityGapSolution P F B Y β δ x)
    (hB : BrownianFamily P F B) (hβ : 0 ≤ β) (hκ : 0 < κ) (hκ1 : κ < 1) (hρ : 0 < ρ)
    {T : Time} (hT : 0 < T) {n : ℕ} (hn : 0 < n)
    (Q : Fin (n+1) → Particles Ω) :
    ∀ᵐ ω ∂P, ∀ k : ℕ, TsaiCommonBlockBounds κ ρ β T n Q Y B k ω →
      ∀ C D : ℝ, 0 ≤ C → 0 ≤ D → ∀ L U M : ℤ,
      ∀ g : BufferedCoreGeometry (tsaiBlockBoundary (1/κ) (k+2)) L U M,
      0 < g.cut → bufferedNeighborSize g ≤ D*(1+|(M : ℝ)|^(1-κ)) →
      (∀ t ≤ T, ∀ b : ℤ, (∑ i ∈ tsaiGapBlock (1/κ) (k+2) b, Y i t ω) ≤
        C*(tsaiGapBlock (1/κ) (k+2) b).card) →
      (∀ j : Fin n, ∀ i, 0 ≤ besselPrefixSup (fun v => Q j.castSucc i v ω) 0 (T/(n : Time))) →
      (∀ j : Fin n, ∀ t ∈ Icc (tsaiTimeGrid T n j.castSucc) (tsaiTimeGrid T n j.succ),
        ∀ i : ℤ, Y i t ω - Y i (tsaiTimeGrid T n j.castSucc) ω ≤
          besselPrefixSup (fun v => Q j.castSucc i v ω) 0 (T/(n : Time))) →
      ∀ j : Fin n, ∀ t ∈ Icc (tsaiTimeGrid T n j.castSucc) (tsaiTimeGrid T n j.succ),
      |(∑ i ∈ bufferedBlockCore (tsaiBlockBoundary (1/κ) (k+2)) L U M, Y i t ω) -
        (∑ i ∈ bufferedBlockCore (tsaiBlockBoundary (1/κ) (k+2)) L U M,
          Y i (tsaiTimeGrid T n j.castSucc) ω)| ≤
        tsaiCoreWindowConstant β T (tsaiAnchorDensity κ ρ) 0 (ρ/4) C
          (2*Real.sqrt (T : ℝ)) D (1-κ) * (1+|(M : ℝ)|^(1-κ)) := by
  have hbc := ae_all_iff.mpr (fun i => (hB.1 i).1.cont)
  filter_upwards [hY.2, hY.ae_summed_gap_evolution, hbc] with ω hy heq hcont
  intro k hcommon C D hC hD L U M g hd hsize hmass hnonneg hinc j t ht
  let m := tsaiBlockBoundary (1/κ) (k+2)
  let c := tsaiAnchorDensity κ ρ
  let Cb := 2*Real.sqrt (T : ℝ)
  let N := bufferedNeighborSize g
  let W := 1+|(M : ℝ)|^(1-κ)
  let Ku := c⁻¹ * tsaiLogPowerCap (1-κ) (1+D)
  let Kl := c⁻¹ * tsaiLogPowerCap (1-κ) (1+C*(1+D)/c)
  let qs := fun i => besselPrefixSup (fun v => Q j.castSucc i v ω) 0 (T/(n : Time))
  let u₀ := tsaiTimeGrid T n j.castSucc
  let u₁ := tsaiTimeGrid T n j.succ
  let z : Time → ℤ → ℝ := fun v => gapPrimitive (fun i => Y i v ω)
  let drift := fun v i => absoluteAdjacentGapDrift (z v) i
  let core := bufferedBlockCore m L U M
  have hθ : 1 < 1/κ := (lt_div_iff₀ hκ).mpr (by linarith)
  have hm : StrictMono m := tsaiBlockBoundary_strictMono hθ (by omega)
  have hm0 : m 0 = 0 := tsaiBlockBoundary_zero hθ (k+2)
  have hc : 0 < c := by dsimp [c, tsaiAnchorDensity]; positivity
  have ha : 0 < 1-κ := by linarith
  have ha1 : 1-κ ≤ 1 := by linarith
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hCb : 0 ≤ Cb := by dsimp [Cb]; positivity
  have hKu : 0 ≤ Ku := mul_nonneg (inv_nonneg.mpr hc.le) (tsaiLogPowerCap_nonneg ha _)
  have hKl : 0 ≤ Kl := mul_nonneg (inv_nonneg.mpr hc.le) (tsaiLogPowerCap_nonneg ha _)
  have hz (v : Time) : StrictMono (z v) := by
    apply strictMono_int_of_lt_succ
    intro i
    apply sub_pos.mp
    change 0 < realGaps (z v) i
    simpa only [z, realGaps_gapPrimitive] using hy.2.1 i v
  have hshort (b : ℤ) : (∑ i ∈ integerGapBlock m b, qs i) ≤ (ρ/4)*(integerGapBlock m b).card :=
    hcommon.2.1 b j
  have hvertex (b i : ℤ) (hi : i ∈ Finset.Icc (m b) (m (b+1))) :
      compactPrefixAbs (fun v => B i v ω) T ≤ Cb*Real.sqrt ((integerGapBlock m b).card : ℝ) :=
    hcommon.2.2.2.1 b i hi
  have hbabs (i : ℤ) (v : Time) (hv : v ≤ T) : |B i v ω| ≤ compactPrefixAbs (fun v => B i v ω) T :=
    le_compactPrefixAbs (hcont i) hv
  obtain ⟨a⟩ := hcommon.windowAnchors hκ hκ1 g.cut j
  have hlp : a.leftPlus ∈ Set.Icc (m (-1)) 0 :=
    ⟨(Finset.mem_Ico.mp a.leftPlus_mem).1, (Finset.mem_Ico.mp a.leftPlus_mem).2.le⟩
  have hlm : a.leftMinus ∈ Set.Icc (m (-1)) 0 :=
    ⟨(Finset.mem_Ioc.mp a.leftMinus_mem).1.le, (Finset.mem_Ioc.mp a.leftMinus_mem).2⟩
  have hrp : a.rightPlus ∈ Set.Icc (m g.cut) (m (g.cut+1)) :=
    ⟨(Finset.mem_Ico.mp a.rightPlus_mem).1, (Finset.mem_Ico.mp a.rightPlus_mem).2.le⟩
  have hrm : a.rightMinus ∈ Set.Icc (m g.cut) (m (g.cut+1)) :=
    ⟨(Finset.mem_Ioc.mp a.rightMinus_mem).1.le, (Finset.mem_Ioc.mp a.rightMinus_mem).2⟩
  obtain ⟨hrl, _, _, _⟩ := g.anchor_particle_support hm hm0 hd hlm hrp
  obtain ⟨hru, _, _, _⟩ := g.anchor_particle_support hm hm0 hd hlp hrm
  have hCL : core ⊆ Finset.Ico a.leftMinus a.rightPlus := (g.anchor_interval_geometry hm hm0 hd hlm hrp).1
  have hCU : core ⊆ Finset.Ico a.leftPlus a.rightMinus := (g.anchor_interval_geometry hm hm0 hd hlp hrm).1
  have hgrid : u₀ ≤ u₁ := (tsaiTimeGrid_strictMono hT hn Fin.castSucc_lt_succ).le
  have hgridT : u₁ ≤ T := tsaiTimeGrid_le T hn j.succ
  have hcaps (v : Time) (hv : v ∈ Icc u₀ u₁) :=
    a.infinite_interaction_caps hm hm0 g hd hc hC hD ha ha1 hsize (hz v)
      (fun i => by simpa only [z, realGaps_gapPrimitive] using (hcommon.2.2.2.2.2.2 j i).2 v hv)
      (fun b => by
        simpa only [z, realGaps_gapPrimitive, m, integerGapBlock, tsaiGapBlock] using
          hmass v (hv.2.trans hgridT) b)
  have Hlow (v : Time) (hv : v ∈ Icc u₀ u₁) :
      -2*(Kl*W) ≤ ∑ i ∈ Finset.Ico a.leftMinus a.rightPlus, drift v i :=
    (sum_absoluteAdjacentGapDrift_bounds (hz v) hrl
      (fun i _ => (hy.2.2.2.2 i).1 v) (hcaps v hv).2).1
  have Hup (v : Time) (hv : v ∈ Icc u₀ u₁) :
      (∑ i ∈ Finset.Ico a.leftPlus a.rightMinus, drift v i) ≤ 2*(Ku*W) :=
    (sum_absoluteAdjacentGapDrift_le_upper (hz v) hru (fun i _ => (hy.2.2.2.2 i).1 v)).trans
      (mul_le_mul_of_nonneg_left (hcaps v hv).1 (by norm_num))
  have hLow := heq a.leftMinus a.rightPlus hrl.le u₀ t
  have hUp := heq a.leftPlus a.rightMinus hru.le u₀ t
  have hiL := intervalIntegral_le_window_width
    (f := fun v => -(∑ i ∈ Finset.Ico a.leftMinus a.rightPlus, drift v i))
    ht (show 0 ≤ 2*(Kl*W) by positivity)
    (by exact hLow.1.neg) (fun v hv => by linarith [Hlow v hv])
  rw [intervalIntegral.integral_neg] at hiL
  have hiU := intervalIntegral_le_window_width ht (show 0 ≤ 2*(Ku*W) by positivity) hUp.1 Hup
  have hOL := g.anchor_oscillation_le hm0 hlm hrp hCb hgrid hgridT hbabs hvertex
  have hOU := g.anchor_oscillation_le hm0 hlp hrm hCb hgrid hgridT hbabs hvertex
  have hnL := (abs_summed_gap_noise_le_oscillation (b := fun i v => B i v ω)
    (hcont a.leftMinus) (hcont a.rightPlus) ht).trans_eq
      (summedGapNoiseOscillation_eq_blockEndpointOscillation _ _ _ _ _)
  have hnU := (abs_summed_gap_noise_le_oscillation (b := fun i v => B i v ω)
    (hcont a.leftPlus) (hcont a.rightMinus) ht).trans_eq
      (summedGapNoiseOscillation_eq_blockEndpointOscillation _ _ _ _ _)
  have hQL := g.anchor_buffer_mass_le hm hm0 hd hlm hrp (hnonneg j) hshort
  have hZU := g.anchor_buffer_mass_le hm hm0 hd hlp hrm (fun i => (hy.2.1 i u₀).le)
    (fun b => by
      simpa only [m, integerGapBlock, tsaiGapBlock] using (hmass u₀ (tsaiTimeGrid_le T hn j.castSucc) b))
  have heL := hLow.2
  have heU := hUp.2
  dsimp only at heL heU
  have eqsum {r s : ℤ} (v : Time) (hsub : core ⊆ Finset.Ico r s) :
      (∑ i ∈ core, Y i v ω) + (∑ i ∈ Finset.Ico r s \ core, Y i v ω) =
        intervalGapMass (fun i => Y i v ω) r s := by
    rw [add_comm, Finset.sum_sdiff hsub]
    rfl
  have hFL : (∑ i ∈ Finset.Ico a.leftMinus a.rightPlus \ core, Y i t ω) -
      (∑ i ∈ Finset.Ico a.leftMinus a.rightPlus \ core, Y i u₀ ω) ≤
      ∑ i ∈ Finset.Ico a.leftMinus a.rightPlus \ core, qs i := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun i _ => hinc j t ht i
  have hFU : 0 ≤ ∑ i ∈ Finset.Ico a.leftPlus a.rightMinus \ core, Y i t ω :=
    Finset.sum_nonneg fun i _ => (hy.2.1 i t).le
  let IL := ∫ w in (u₀ : ℝ)..(t : ℝ), ∑ i ∈ Finset.Ico a.leftMinus a.rightPlus, drift w.toNNReal i
  let IU := ∫ w in (u₀ : ℝ)..(t : ℝ), ∑ i ∈ Finset.Ico a.leftPlus a.rightMinus, drift w.toNNReal i
  let width := (u₁ : ℝ)-u₀
  change -IL ≤ width*(2*(Kl*W)) at hiL
  change IU ≤ width*(2*(Ku*W)) at hiU
  have hiL' : -(β*width*(Kl*W)) ≤ β/2*IL := by
    calc
      _ = -(β/2*(width*(2*(Kl*W)))) := by ring
      _ ≤ -(β/2*(-IL)) := neg_le_neg (mul_le_mul_of_nonneg_left hiL (by positivity))
      _ = _ := by ring
  have hiU' : β/2*IU ≤ β*width*(Ku*W) :=
    (mul_le_mul_of_nonneg_left hiU (by positivity : 0 ≤ β/2)).trans_eq (by ring)
  change _ = _ + β/2*IL at heL
  change _ = _ + β/2*IU at heU
  change _ ≤ (ρ/4)*N at hQL
  change _ ≤ C*N at hZU
  have hNL := (abs_le.mp (hnL.trans hOL)).1
  have hNU := (abs_le.mp (hnU.trans hOU)).2
  change -(2*Cb*N) ≤ _ at hNL
  change _ ≤ 2*Cb*N at hNU
  have hleft : -(β*((u₁ : ℝ)-u₀)*(Kl*W)+(2*Cb+ρ/4)*N) ≤
      (∑ i ∈ core, Y i t ω) - (∑ i ∈ core, Y i u₀ ω) := by
    change -(β*width*(Kl*W)+(2*Cb+ρ/4)*N) ≤ _
    linarith only [heL, hiL', hNL, hFL, hQL, eqsum t hCL, eqsum u₀ hCL]
  have hright : (∑ i ∈ core, Y i t ω) - (∑ i ∈ core, Y i u₀ ω) ≤
      β*((u₁ : ℝ)-u₀)*(Ku*W)+(2*Cb+C)*N := by
    change _ ≤ β*width*(Ku*W)+(2*Cb+C)*N
    linarith only [heU, hiU', hNU, hFU, hZU, eqsum t hCU, eqsum u₀ hCU]
  have hwidth : width ≤ T := by
    dsimp only [width]
    linarith [u₀.coe_nonneg, (show (u₁ : ℝ) ≤ T from hgridT)]
  have hwidth0 : 0 ≤ width := sub_nonneg.mpr (show (u₀ : ℝ) ≤ u₁ from hgrid)
  have hN : 0 ≤ N := add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have htime {K : ℝ} (hKle : K ≤ Ku+Kl) :
      β*width*(K*W) ≤ (β*(T : ℝ)*(Ku+Kl))*W := by
    calc
      _ ≤ β*width*((Ku+Kl)*W) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hKle hW) (mul_nonneg hβ hwidth0)
      _ ≤ β*(T : ℝ)*((Ku+Kl)*W) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hwidth hβ) (mul_nonneg (add_nonneg hKu hKl) hW)
      _ = _ := by ring
  have herr {C' : ℝ} (hC'le : C' ≤ 4*Cb+ρ/4+C) :
      C'*N ≤ ((4*Cb+ρ/4+C)*D)*W := by
    calc
      _ ≤ (4*Cb+ρ/4+C)*N := mul_le_mul_of_nonneg_right hC'le hN
      _ ≤ (4*Cb+ρ/4+C)*(D*W) := mul_le_mul_of_nonneg_left hsize (by positivity)
      _ = _ := by ring
  have htimeL := htime (K := Kl) (by linarith)
  have htimeU := htime (K := Ku) (by linarith)
  have herrL := herr (C' := 2*Cb+ρ/4) (by linarith)
  have herrU := herr (C' := 2*Cb+C) (by linarith)
  apply abs_le.mpr
  dsimp only [tsaiCoreWindowConstant]
  simp only [zero_add, add_zero]
  change -((β*(T : ℝ)*(Ku+Kl)+(4*Cb+ρ/4+C)*D)*W) ≤ _ ∧
    _ ≤ (β*(T : ℝ)*(Ku+Kl)+(4*Cb+ρ/4+C)*D)*W
  constructor
  · linarith only [hleft, htimeL, herrL]
  · linarith only [hright, htimeU, herrU]

end
end InfiniteDyson
