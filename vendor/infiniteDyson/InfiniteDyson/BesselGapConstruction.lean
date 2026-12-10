module

public import InfiniteDyson.FiniteStrongDysonExistence
public import InfiniteDyson.FiniteGapComparison
public import InfiniteDyson.BrownianDeterministicShift
public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Topology.UniformSpace.UniformApproximation
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! Actual same-driver Bessel gap construction for Assiotis–Li,
arXiv:2609.26386v1, Lemma 8.17, (8.26)–(8.29). Positive-start gaps come
from the checked finite two-particle equation; the zero start is obtained
by contraction and a decreasing-start limit. The normalization is `Q/√2`. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal Topology

namespace InfiniteDyson

noncomputable section

/-- The exact two-particle adjacent-gap interaction, including its factor two. -/
theorem finiteGapDrift_pair (i : ℤ) (x : ℤ → ℝ) :
    finiteGapDrift {i, i + 1} x i = 2 * (realGaps x i)⁻¹ := by
  have hi : i ≠ i + 1 := by omega
  have hi' : i + 1 ≠ i := Ne.symm hi
  have h0 : finiteDrift {i, i + 1} x i = (x i - x (i + 1))⁻¹ := by
    simp [finiteDrift, hi]
  have h1 : finiteDrift {i, i + 1} x (i + 1) = (x (i + 1) - x i)⁻¹ := by
    simp [finiteDrift, hi, hi']
  have he : (x i - x (i + 1))⁻¹ = -(realGaps x i)⁻¹ := by
    rw [show x i - x (i + 1) = -realGaps x i from by dsimp [realGaps]; ring, inv_neg]
  rw [finiteGapDrift, h1, h0, he]
  change (realGaps x i)⁻¹ - -(realGaps x i)⁻¹ = _
  ring

/-- Actual positive-start same-driver Bessel gap, obtained from the global
finite Dyson theorem on precisely the two active labels `{i,i+1}`. -/
theorem exists_positive_bessel_gap
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time m} {B : Particles Ω} (hB : BrownianFamily P F B)
    (β : ℝ) (hβ : 1 ≤ β) (i : ℤ) (ε : ℝ) (hε : 0 < ε) :
    ∃ Q : Time → Ω → ℝ, StronglyAdapted F Q ∧
      ∀ᵐ ω ∂P, Continuous (fun t => Q t ω) ∧ (∀ t, 0 < Q t ω) ∧
        ∀ T : Time,
          IntervalIntegrable (fun r : ℝ => (Q r.toNNReal ω)⁻¹) volume 0 (T : ℝ) ∧
          Q T ω = ε + (B (i + 1) T ω - B i T ω) +
            β * ∫ r in (0 : ℝ)..(T : ℝ), (Q r.toNNReal ω)⁻¹ := by
  classical
  let x := fun j : ℤ => ε * (j : ℝ)
  have hx : StrictMonoOn x (↑({i, i + 1} : Finset ℤ) : Set ℤ) := by
    intro j _ k _ hjk
    exact mul_lt_mul_of_pos_left (by exact_mod_cast hjk) hε
  obtain ⟨X, hX, _hStrong⟩ := exists_finite_strong_dyson hB {i, i + 1} β hβ x hx
  have hi : i ∈ ({i, i + 1} : Finset ℤ) := by simp
  have hi1 : i + 1 ∈ ({i, i + 1} : Finset ℤ) := by simp
  let Q := fun t ω => X (i + 1) t ω - X i t ω
  refine ⟨Q, (hX.stronglyAdapted hi1).sub (hX.stronglyAdapted hi), ?_⟩
  filter_upwards [hX.2, hX.ae_adjacent_gap_equation] with ω hx he
  have hc : Continuous (fun t => Q t ω) := (hx.1 (i + 1) hi1).sub (hx.1 i hi)
  have hp (t : Time) : 0 < Q t ω := sub_pos.mpr (hx.2.1 t i (i + 1) hi hi1 (by omega))
  refine ⟨hc, hp, fun T => ⟨?_, ?_⟩⟩
  · exact ((hc.inv₀ fun t => (hp t).ne').comp continuous_real_toNNReal).intervalIntegrable _ _
  · have hh := (he i hi hi1 T).2
    simp_rw [finiteGapDrift_pair] at hh
    have hstart : realGaps x i = ε := by dsimp [realGaps, x]; push_cast; ring
    rw [hstart, intervalIntegral.integral_const_mul] at hh
    dsimp only [Q]
    change X (i + 1) T ω - X i T ω = _
    dsimp only [realGaps] at hh
    linarith only [hh]

/-- Ordered positive solutions of the same reciprocal-drift equation
remain ordered, and their distance never exceeds the initial distance.
The common continuous driver cancels, so no probabilistic input is needed. -/
theorem positive_reciprocal_same_driver_order_contraction
    (β a b : ℝ) (hβ : 0 ≤ β) (hab : a ≤ b)
    (G X Y : Time → ℝ) (hXc : Continuous X) (hYc : Continuous Y)
    (hXp : ∀ t, 0 < X t) (hYp : ∀ t, 0 < Y t)
    (hXe : ∀ T, X T = a + G T + β * ∫ r in (0 : ℝ)..(T : ℝ), (X r.toNNReal)⁻¹)
    (hYe : ∀ T, Y T = b + G T + β * ∫ r in (0 : ℝ)..(T : ℝ), (Y r.toNNReal)⁻¹) :
    ∀ T, 0 ≤ Y T - X T ∧ Y T - X T ≤ b - a := by
  let f := fun r : ℝ => (Y r.toNNReal)⁻¹ - (X r.toNNReal)⁻¹
  let d := fun r : ℝ => (b - a) + β * ∫ u in (0 : ℝ)..r, f u
  let d' := fun r : ℝ => β * f r
  have hXi : Continuous (fun r : ℝ => (X r.toNNReal)⁻¹) := by
    convert! (hXc.inv₀ fun t => (hXp t).ne').comp continuous_real_toNNReal using 1
  have hYi : Continuous (fun r : ℝ => (Y r.toNNReal)⁻¹) := by
    convert! (hYc.inv₀ fun t => (hYp t).ne').comp continuous_real_toNNReal using 1
  have hfc : Continuous f :=
    ((hYc.inv₀ fun t => (hYp t).ne').comp continuous_real_toNNReal).sub
      ((hXc.inv₀ fun t => (hXp t).ne').comp continuous_real_toNNReal)
  have hd (r : ℝ) : HasDerivAt d (d' r) r := by
    have hi := intervalIntegral.integral_hasDerivAt_right (hfc.intervalIntegrable (0 : ℝ) r)
      hfc.aestronglyMeasurable.stronglyMeasurableAtFilter hfc.continuousAt
    convert! (hi.const_mul β).const_add (b - a) using 1
  have hdiff (r : ℝ) (hr : 0 ≤ r) : d r = Y r.toNNReal - X r.toNNReal := by
    have hx := hXe r.toNNReal
    have hy := hYe r.toNNReal
    rw [Real.coe_toNNReal r hr] at hx hy
    dsimp [d, f]
    rw [intervalIntegral.integral_sub
      (hYi.intervalIntegrable _ _) (hXi.intervalIntegrable _ _)]
    linarith
  have hzero : d 0 = b - a := by simp [d]
  intro T
  have hupper := finite_comparison_of_one_sided_bound
    (fun _ : Unit => fun r => d r - (b - a)) (fun _ : Unit => d')
    (fun _ r => (hd r).sub_const (b - a)) 0 (T : ℝ) (by norm_num) T.coe_nonneg
    (fun _ => by rw [hzero]; simp) (fun r hr _ hpos => by
      have hxy : X r.toNNReal ≤ Y r.toNNReal := by
        have hh := hdiff r hr.1
        linarith
      have hi := inv_anti₀ (hXp r.toNNReal) hxy
      change d' r ≤ _
      simp only [zero_mul]
      exact mul_nonpos_of_nonneg_of_nonpos hβ (sub_nonpos.mpr hi))
  have hlower := finite_comparison_of_one_sided_bound
    (fun _ : Unit => fun r => -d r) (fun _ : Unit => fun r => -d' r)
    (fun _ r => (hd r).neg) 0 (T : ℝ) (by norm_num) T.coe_nonneg
    (fun _ => by rw [hzero]; linarith) (fun r hr _ hpos => by
      have hyx : Y r.toNNReal ≤ X r.toNNReal := by
        have hh := hdiff r hr.1
        linarith
      have hi := inv_anti₀ (hYp r.toNNReal) hyx
      change -d' r ≤ _
      simp only [zero_mul]
      exact neg_nonpos.mpr (mul_nonneg hβ (sub_nonneg.mpr hi)))
  have hu := hupper (T : ℝ) ⟨T.coe_nonneg, le_rfl⟩ ()
  have hl := hlower (T : ℝ) ⟨T.coe_nonneg, le_rfl⟩ ()
  have he := hdiff T T.coe_nonneg
  simp only [Real.toNNReal_coe] at he
  constructor <;> linarith

/-- Decreasing positive starts used in the zero-start construction. -/
def besselApproxStart (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem besselApproxStart_properties :
    (∀ n, 0 < besselApproxStart n) ∧ Antitone besselApproxStart ∧
      Tendsto besselApproxStart atTop (𝓝 0) := by
  refine ⟨fun n => by dsimp [besselApproxStart]; positivity, ?_, ?_⟩
  · intro n k hnk
    apply one_div_le_one_div_of_le (by positivity : 0 < (n : ℝ) + 1)
    have hn : (n : ℝ) ≤ k := Nat.cast_le.mpr hnk
    linarith
  · exact tendsto_one_div_add_atTop_nhds_zero_nat

/-- A deterministic global uniform limit from the same-driver contraction.
The actual `limUnder` representative is used, allowing exact adaptation of
its stochastic realization even on exceptional sample paths. -/
theorem reciprocal_gap_uniform_limit
    (a : ℕ → ℝ) (ha : ∀ n, 0 < a n) (ha0 : Tendsto a atTop (𝓝 0))
    (X : ℕ → Time → ℝ) (hXc : ∀ n, Continuous (X n)) (hXp : ∀ n t, 0 < X n t)
    (hc : ∀ n k, n ≤ k → ∀ t, 0 ≤ X n t - X k t ∧ X n t - X k t ≤ a n - a k) :
    let Q := fun t => limUnder atTop (fun n => X n t)
    Continuous Q ∧ (∀ t, 0 ≤ Q t) ∧
      (∀ n t, 0 ≤ X n t - Q t ∧ X n t - Q t ≤ a n) ∧
      (∀ t, Tendsto (fun n => X n t) atTop (𝓝 (Q t))) ∧
      TendstoUniformly X Q atTop := by
  let Q := fun t => limUnder atTop (fun n => X n t)
  have hlim (t : Time) : Tendsto (fun n => X n t) atTop (𝓝 (Q t)) := by
    have hm : Antitone (fun n => X n t) := fun n k hnk => sub_nonneg.mp (hc n k hnk t).1
    have hb : BddBelow (Set.range (fun n => X n t)) := ⟨0, by rintro _ ⟨n, rfl⟩; exact (hXp n t).le⟩
    exact tendsto_nhds_limUnder ⟨_, tendsto_atTop_ciInf hm hb⟩
  have hQ0 (t : Time) : 0 ≤ Q t :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds (hlim t) (fun n => (hXp n t).le)
  have hb (n : ℕ) (t : Time) : 0 ≤ X n t - Q t ∧ X n t - Q t ≤ a n := by
    have hle : Q t ≤ X n t := le_of_tendsto (hlim t)
      (eventually_atTop.mpr ⟨n, fun k hnk => sub_nonneg.mp (hc n k hnk t).1⟩)
    have hbound : X n t - Q t ≤ a n := le_of_tendsto (tendsto_const_nhds.sub (hlim t))
      (eventually_atTop.mpr ⟨n, fun k hnk => (hc n k hnk t).2.trans (by linarith [ha k])⟩)
    exact ⟨sub_nonneg.mpr hle, hbound⟩
  have hUnif : TendstoUniformly X Q atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    filter_upwards [ha0.eventually (gt_mem_nhds hε)] with n hn t
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (hb n t).1]
    exact (hb n t).2.trans_lt hn
  exact ⟨hUnif.continuous (Eventually.of_forall hXc).frequently, hQ0, hb, hlim, hUnif⟩

/-- Monotone convergence of the extended reciprocal proves the zero-start
integral equation. At a zero of the limit the extended reciprocal is `∞`;
its finite integral therefore proves that the zero times are Lebesgue null.
No strict-positivity assumption on the limit is used here. -/
theorem reciprocal_gap_limit_integral
    (β : ℝ) (hβ : 0 < β) (a : ℕ → ℝ) (ha0 : Tendsto a atTop (𝓝 0))
    (G : Time → ℝ) (X : ℕ → Time → ℝ) (Q : Time → ℝ)
    (hXc : ∀ n, Continuous (X n)) (hXp : ∀ n t, 0 < X n t)
    (hXa : ∀ t, Antitone (fun n => X n t))
    (hQc : Continuous Q) (hQ0 : ∀ t, 0 ≤ Q t)
    (hlim : ∀ t, Tendsto (fun n => X n t) atTop (𝓝 (Q t)))
    (hXe : ∀ n T, X n T = a n + G T + β * ∫ r in (0 : ℝ)..(T : ℝ), (X n r.toNNReal)⁻¹)
    (T : Time) :
    IntervalIntegrable (fun r : ℝ => (Q r.toNNReal)⁻¹) volume 0 (T : ℝ) ∧
      Q T = G T + β * ∫ r in (0 : ℝ)..(T : ℝ), (Q r.toNNReal)⁻¹ ∧
      ∀ᵐ r ∂volume.restrict (Ioc (0 : ℝ) (T : ℝ)), 0 < Q r.toNNReal := by
  let μ := volume.restrict (Ioc (0 : ℝ) (T : ℝ))
  let f := fun n (r : ℝ) => (ENNReal.ofReal (X n r.toNNReal))⁻¹
  let F := fun r : ℝ => (ENNReal.ofReal (Q r.toNNReal))⁻¹
  let I := (Q T - G T) / β
  have hfm (n : ℕ) : Measurable (f n) :=
    (ENNReal.measurable_ofReal.comp ((hXc n).comp continuous_real_toNNReal).measurable).inv
  have hFm : Measurable F :=
    (ENNReal.measurable_ofReal.comp (hQc.comp continuous_real_toNNReal).measurable).inv
  have hfn (n : ℕ) (r : ℝ) : f n r = ENNReal.ofReal ((X n r.toNNReal)⁻¹) :=
    (ENNReal.ofReal_inv_of_pos (hXp n r.toNNReal)).symm
  have hInt (n : ℕ) : IntervalIntegrable (fun r : ℝ => (X n r.toNNReal)⁻¹) volume 0 (T : ℝ) :=
    (((hXc n).inv₀ fun t => (hXp n t).ne').comp continuous_real_toNNReal).intervalIntegrable _ _
  have hval (n : ℕ) : (X n T - a n - G T) / β =
      ∫ r in (0 : ℝ)..(T : ℝ), (X n r.toNNReal)⁻¹ := by
    apply (div_eq_iff hβ.ne').mpr
    have hh := hXe n T
    nlinarith
  have hval0 (n : ℕ) : 0 ≤ (X n T - a n - G T) / β := by
    rw [hval n]
    exact intervalIntegral.integral_nonneg_of_forall T.coe_nonneg fun r => inv_nonneg.mpr (hXp n r.toNNReal).le
  have hJ (n : ℕ) : (∫⁻ r, f n r ∂μ) = ENNReal.ofReal ((X n T - a n - G T) / β) := by
    rw [hval n, intervalIntegral.integral_of_le T.coe_nonneg]
    have hh := ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp (hInt n))
      (Eventually.of_forall fun r => inv_nonneg.mpr (hXp n r.toNNReal).le)
    rw [hh]
    exact lintegral_congr_ae (Eventually.of_forall fun r => hfn n r)
  have hseq : Tendsto (fun n => (X n T - a n - G T) / β) atTop (𝓝 I) := by
    simpa only [sub_zero, I] using ((hlim T).sub ha0).sub_const (G T) |>.div_const β
  have hI0 : 0 ≤ I := ge_of_tendsto' hseq hval0
  have hmono : ∀ᵐ r ∂μ, Monotone (fun n => f n r) := Eventually.of_forall fun r n k hnk =>
    ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal (hXa r.toNNReal hnk))
  have hpoint : ∀ᵐ r ∂μ, Tendsto (fun n => f n r) atTop (𝓝 (F r)) :=
    Eventually.of_forall fun r => tendsto_inv_iff.mpr
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hlim r.toNNReal))
  have hMCT := lintegral_tendsto_of_tendsto_of_monotone (μ := μ)
    (fun n => (hfm n).aemeasurable) hmono hpoint
  have hJlim : Tendsto (fun n => ∫⁻ r, f n r ∂μ) atTop (𝓝 (ENNReal.ofReal I)) := by
    simp_rw [hJ]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hseq
  have hFintegral : (∫⁻ r, F r ∂μ) = ENNReal.ofReal I := tendsto_nhds_unique hMCT hJlim
  have hFfinite : (∫⁻ r, F r ∂μ) ≠ ∞ := by rw [hFintegral]; exact ENNReal.ofReal_ne_top
  have hpos : ∀ᵐ r ∂μ, 0 < Q r.toNNReal := by
    filter_upwards [ae_lt_top hFm hFfinite] with r hr
    by_contra hn
    have hz : Q r.toNNReal = 0 := le_antisymm (le_of_not_gt hn) (hQ0 _)
    simp only [F, hz, ENNReal.ofReal_zero, ENNReal.inv_zero, lt_self_iff_false] at hr
  have hEq : (fun r : ℝ => ENNReal.ofReal ((Q r.toNNReal)⁻¹)) =ᵐ[μ] F := by
    filter_upwards [hpos] with r hr
    exact ENNReal.ofReal_inv_of_pos hr
  have hqm : AEStronglyMeasurable (fun r : ℝ => (Q r.toNNReal)⁻¹) μ :=
    ((hQc.comp continuous_real_toNNReal).measurable.inv).aestronglyMeasurable
  have hqn : ∀ᵐ r ∂μ, 0 ≤ (Q r.toNNReal)⁻¹ := Eventually.of_forall fun r => inv_nonneg.mpr (hQ0 _)
  have hQi : Integrable (fun r : ℝ => (Q r.toNNReal)⁻¹) μ := by
    apply (lintegral_ofReal_ne_top_iff_integrable hqm hqn).mp
    rw [lintegral_congr_ae hEq]
    exact hFfinite
  have he : (∫ r, (Q r.toNNReal)⁻¹ ∂μ) = I := by
    have hh := (ofReal_integral_eq_lintegral_ofReal hQi hqn).trans
      ((lintegral_congr_ae hEq).trans hFintegral)
    have ht := congrArg ENNReal.toReal hh
    simpa only [ENNReal.toReal_ofReal (integral_nonneg_of_ae hqn), ENNReal.toReal_ofReal hI0] using ht
  have he' : (∫ r in (0 : ℝ)..(T : ℝ), (Q r.toNNReal)⁻¹) = I := by
    rw [intervalIntegral.integral_of_le T.coe_nonneg]
    exact he
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mpr hQi, ?_, hpos⟩
  rw [he']
  dsimp [I]
  field_simp
  ring

/-- Deterministic positive reciprocal-drift path, with the stated initial
constant and the literal common driver. -/
def PositiveReciprocalPath (β ε : ℝ) (G X : Time → ℝ) : Prop :=
  Continuous X ∧ (∀ t, 0 < X t) ∧ ∀ T,
    X T = ε + G T + β * ∫ r in (0 : ℝ)..(T : ℝ), (X r.toNNReal)⁻¹

/-- The zero-start reciprocal equation before the separate strict-positivity
argument. The last assertion records that zero times have Lebesgue measure zero. -/
def NonnegativeReciprocalPath (β : ℝ) (G Q : Time → ℝ) : Prop :=
  Continuous Q ∧ (∀ t, 0 ≤ Q t) ∧ Q 0 = 0 ∧ ∀ T : Time,
    IntervalIntegrable (fun r : ℝ => (Q r.toNNReal)⁻¹) volume 0 (T : ℝ) ∧
    Q T = G T + β * ∫ r in (0 : ℝ)..(T : ℝ), (Q r.toNNReal)⁻¹ ∧
    ∀ᵐ r ∂volume.restrict (Ioc (0 : ℝ) (T : ℝ)), 0 < Q r.toNNReal

/-- Actual adapted zero-start same-driver limit. Positive-start approximants
are retained for rational-time restart comparisons in the positivity proof.
Reciprocal integrability and the exact equation are proved by extended-valued
monotone convergence, not postulated as properties of the uniform limit. -/
theorem exists_zero_bessel_gap_approximation
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time m} {B : Particles Ω} (hB : BrownianFamily P F B)
    (β : ℝ) (hβ : 1 ≤ β) (i : ℤ) :
    ∃ X : ℕ → Time → Ω → ℝ, ∃ Q : Time → Ω → ℝ,
      StronglyAdapted F Q ∧ (∀ n, StronglyAdapted F (X n)) ∧
      ∀ᵐ ω ∂P,
        (∀ n, PositiveReciprocalPath β (besselApproxStart n)
          (fun t => B (i + 1) t ω - B i t ω) (fun t => X n t ω)) ∧
        NonnegativeReciprocalPath β (fun t => B (i + 1) t ω - B i t ω) (fun t => Q t ω) ∧
        (∀ n t, 0 ≤ X n t ω - Q t ω ∧ X n t ω - Q t ω ≤ besselApproxStart n) ∧
        (∀ t, Tendsto (fun n => X n t ω) atTop (𝓝 (Q t ω))) ∧
        TendstoUniformly (fun n t => X n t ω) (fun t => Q t ω) atTop := by
  have ha := besselApproxStart_properties
  have hex (n : ℕ) := exists_positive_bessel_gap hB β hβ i (besselApproxStart n) (ha.1 n)
  choose X hXa hX using hex
  let Q := fun t ω => limUnder atTop (fun n => X n t ω)
  have hQa : StronglyAdapted F Q := by
    intro t
    let : MeasurableSpace Ω := F t
    exact StronglyMeasurable.limUnder (fun n => hXa n t)
  refine ⟨X, Q, hQa, hXa, ?_⟩
  filter_upwards [ae_all_iff.mpr hX, (hB.1 i).1.eval_zero_ae_eq_zero,
    (hB.1 (i + 1)).1.eval_zero_ae_eq_zero] with ω hx hBi hBi1
  have hp (n : ℕ) : PositiveReciprocalPath β (besselApproxStart n)
      (fun t => B (i + 1) t ω - B i t ω) (fun t => X n t ω) :=
    ⟨(hx n).1, (hx n).2.1, fun T => ((hx n).2.2 T).2⟩
  have hctr (n k : ℕ) (hnk : n ≤ k) (t : Time) :
      0 ≤ X n t ω - X k t ω ∧ X n t ω - X k t ω ≤ besselApproxStart n - besselApproxStart k :=
    positive_reciprocal_same_driver_order_contraction β _ _ (by linarith) (ha.2.1 hnk)
      (fun t => B (i + 1) t ω - B i t ω) (fun t => X k t ω) (fun t => X n t ω)
      (hp k).1 (hp n).1 (hp k).2.1 (hp n).2.1 (hp k).2.2 (hp n).2.2 t
  obtain ⟨hQc, hQ0, hb, hlim, hu⟩ := reciprocal_gap_uniform_limit besselApproxStart ha.1 ha.2.2
    (fun n t => X n t ω) (fun n => (hp n).1) (fun n => (hp n).2.1) hctr
  have hz (n : ℕ) : X n 0 ω = besselApproxStart n := by
    have hh := (hp n).2.2 0
    simpa only [NNReal.coe_zero, intervalIntegral.integral_same, hBi, hBi1,
      sub_self, add_zero, mul_zero] using hh
  have hQzero : Q 0 ω = 0 := by
    have hh : Tendsto (fun n => X n 0 ω) atTop (𝓝 0) := by simp only [hz]; exact ha.2.2
    exact tendsto_nhds_unique (hlim 0) hh
  refine ⟨hp, ⟨hQc, hQ0, hQzero, ?_⟩, hb, hlim, hu⟩
  intro T
  exact reciprocal_gap_limit_integral β (by linarith) besselApproxStart ha.2.2
    (fun t => B (i + 1) t ω - B i t ω) (fun n t => X n t ω) (fun t => Q t ω)
    (fun n => (hp n).1) (fun n => (hp n).2.1)
    (fun t n k hnk => sub_nonneg.mp (hctr n k hnk t).1) hQc hQ0 hlim
    (fun n => (hp n).2.2) T

/-- Positive reciprocal paths may be restarted at an arbitrary deterministic
time with their current gap and the corresponding shifted driver. -/
theorem PositiveReciprocalPath.shift {β ε : ℝ} {G X : Time → ℝ}
    (hX : PositiveReciprocalPath β ε G X) (s : Time) :
    PositiveReciprocalPath β (X s) (fun t => G (s + t) - G s) (fun t => X (s + t)) := by
  have hi : Continuous (fun r : ℝ => (X r.toNNReal)⁻¹) := by
    convert! (hX.1.inv₀ fun t => (hX.2.1 t).ne').comp continuous_real_toNNReal using 1
  refine ⟨hX.1.comp (continuous_const.add continuous_id), fun t => hX.2.1 _, ?_⟩
  intro T
  have htranslate : (∫ r in (0 : ℝ)..(T : ℝ), (X (s + r.toNNReal))⁻¹) =
      ∫ r in (s : ℝ)..((s + T : Time) : ℝ), (X r.toNNReal)⁻¹ := by
    calc
      _ = ∫ r in (0 : ℝ)..(T : ℝ), (X (r + (s : ℝ)).toNNReal)⁻¹ := by
        apply intervalIntegral.integral_congr
        intro r hr
        rw [uIcc_of_le T.coe_nonneg] at hr
        have he : s + r.toNNReal = (r + (s : ℝ)).toNNReal := by
          apply NNReal.coe_injective
          rw [NNReal.coe_add, Real.coe_toNNReal r hr.1,
            Real.coe_toNNReal (r + (s : ℝ)) (by linarith [hr.1, s.coe_nonneg])]
          ring
        change (X (s + r.toNNReal))⁻¹ = (X (r + (s : ℝ)).toNNReal)⁻¹
        rw [he]
      _ = _ := by
        convert! intervalIntegral.integral_comp_add_right
          (fun r : ℝ => (X r.toNNReal)⁻¹) (s : ℝ) (a := 0) (b := (T : ℝ)) using 1
        simp only [zero_add, NNReal.coe_add]
        rw [add_comm (T : ℝ) (s : ℝ)]
  have hcancel : X (s + T) = X s + (G (s + T) - G s) + β *
      ((∫ r in (0 : ℝ)..((s + T : Time) : ℝ), (X r.toNNReal)⁻¹) -
        ∫ r in (0 : ℝ)..(s : ℝ), (X r.toNNReal)⁻¹) := by
    rw [hX.2.2 (s + T), hX.2.2 s]
    ring
  rw [intervalIntegral.integral_interval_sub_left (hi.intervalIntegrable _ _) (hi.intervalIntegrable _ _),
    ← htranslate] at hcancel
  exact hcancel

/-- Finiteness of the extended reciprocal integral prevents the zero-start
limit from vanishing on an initial interval. Continuity then gives a positive
value at a rational time strictly before every positive horizon. -/
theorem NonnegativeReciprocalPath.exists_rational_positive_before
    {β : ℝ} {G Q : Time → ℝ} (hQ : NonnegativeReciprocalPath β G Q)
    (T : Time) (hT : 0 < T) :
    ∃ q : ℚ, 0 < q ∧ (q : ℝ) < (T : ℝ) ∧ 0 < Q (q : ℝ).toNNReal := by
  let U : Time := T / 2
  have hU : 0 < U := by dsimp [U]; positivity
  have hUT : (U : ℝ) < T := by
    convert! half_lt_self (show (0 : ℝ) < T by exact_mod_cast hT) using 1
  have hmeasure : volume (Ioc (0 : ℝ) (U : ℝ)) ≠ 0 := by
    rw [Real.volume_Ioc, sub_zero]
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (by exact_mod_cast hU))
  obtain ⟨r, hr, hp⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hmeasure ((hQ.2.2.2 U).2.2)
  have hr0 : 0 < r := hr.1
  have hrT : r < (T : ℝ) := hr.2.trans_lt hUT
  have hc : Continuous (fun u : ℝ => Q u.toNNReal) := hQ.1.comp continuous_real_toNNReal
  have hopen : IsOpen (Ioo (0 : ℝ) (T : ℝ) ∩ {u : ℝ | 0 < Q u.toNNReal}) :=
    isOpen_Ioo.inter (isOpen_lt continuous_const hc)
  have hmem := hopen.mem_nhds (show r ∈ Ioo (0 : ℝ) (T : ℝ) ∩ {u : ℝ | 0 < Q u.toNNReal} from
    ⟨⟨hr0, hrT⟩, hp⟩)
  obtain ⟨q, hq⟩ := Rat.denseRange_cast.mem_nhds hmem
  exact ⟨q, by exact_mod_cast hq.1.1, hq.1.2, hq.2⟩

/-- Countable deterministic-time positive restarts force strict positivity
of the zero-start limit. The restarting time is selected only after the
common event is fixed; no random-time Markov theorem is used. -/
theorem reciprocal_limit_strictly_positive
    (β : ℝ) (hβ : 0 ≤ β) (G : Time → ℝ) (X : ℕ → Time → ℝ) (Q : Time → ℝ)
    (hX : ∀ n, PositiveReciprocalPath β (besselApproxStart n) G (X n))
    (hQ : NonnegativeReciprocalPath β G Q) (hLower : ∀ n t, Q t ≤ X n t)
    (hlim : ∀ t, Tendsto (fun n => X n t) atTop (𝓝 (Q t)))
    (R : ℚ → {d : ℚ // 0 < d} → Time → ℝ)
    (hR : ∀ (q : ℚ) (d : {d : ℚ // 0 < d}), PositiveReciprocalPath β (d.val : ℝ)
      (fun t => G ((q : ℝ).toNNReal + t) - G (q : ℝ).toNNReal) (R q d)) :
    ∀ T, 0 < T → 0 < Q T := by
  intro T hT
  obtain ⟨q, hq0, hqT, hqQ⟩ := hQ.exists_rational_positive_before T hT
  let s := (q : ℝ).toNNReal
  have hs : s < T := by
    apply NNReal.coe_lt_coe.mp
    rw [Real.coe_toNNReal _ (by exact_mod_cast hq0.le)]
    exact hqT
  obtain ⟨d, hd0, hdQ⟩ := exists_rat_btwn hqQ
  have hd0' : (0 : ℚ) < d := by exact_mod_cast hd0
  let dpos : {d : ℚ // 0 < d} := ⟨d, hd0'⟩
  let u := T - s
  have hsu : s + u = T := add_tsub_cancel_of_le hs.le
  have hbound (n : ℕ) : R q dpos u ≤ X n T := by
    have hshift := (hX n).shift s
    have hh := positive_reciprocal_same_driver_order_contraction β (d : ℝ) (X n s) hβ
      (hdQ.le.trans (hLower n s)) (fun t => G (s + t) - G s) (R q dpos) (fun t => X n (s + t))
      (hR q dpos).1 hshift.1 (hR q dpos).2.1 hshift.2.1 (hR q dpos).2.2 hshift.2.2 u
    rw [hsu] at hh
    exact sub_nonneg.mp hh.1
  have hle : R q dpos u ≤ Q T := le_of_tendsto_of_tendsto' tendsto_const_nhds (hlim T) hbound
  exact ((hR q dpos).2.1 u).trans_le hle

/-- Actual zero-start Bessel gap driven by the prescribed adjacent noises,
strictly positive at every positive time on one common probability-one event.
The construction uses countably many rational deterministic shifts only. -/
theorem exists_zero_bessel_gap
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time m} {B : Particles Ω} (hB : BrownianFamily P F B)
    (β : ℝ) (hβ : 1 ≤ β) (i : ℤ) :
    ∃ Q : Time → Ω → ℝ, StronglyAdapted F Q ∧
      ∀ᵐ ω ∂P,
        NonnegativeReciprocalPath β (fun t => B (i + 1) t ω - B i t ω) (fun t => Q t ω) ∧
          ∀ t, 0 < t → 0 < Q t ω := by
  classical
  obtain ⟨X, Q, hQa, _hXa, hspec⟩ := exists_zero_bessel_gap_approximation hB β hβ i
  have hex (p : ℚ × {d : ℚ // 0 < d}) := exists_positive_bessel_gap
    (hB.deterministicShift (p.1 : ℝ).toNNReal) β hβ i (p.2.val : ℝ) (by exact_mod_cast p.2.property)
  choose R _hRa hR using hex
  refine ⟨Q, hQa, ?_⟩
  filter_upwards [hspec, ae_all_iff.mpr hR] with ω hq hr
  refine ⟨hq.2.1, ?_⟩
  apply reciprocal_limit_strictly_positive β (by linarith)
    (fun t => B (i + 1) t ω - B i t ω) (fun n t => X n t ω) (fun t => Q t ω)
    hq.1 hq.2.1 (fun n t => sub_nonneg.mp (hq.2.2.1 n t).1) hq.2.2.2.1
    (fun q d => fun t => R (q, d) t ω)
  intro q d
  refine ⟨(hr (q, d)).1, (hr (q, d)).2.1, ?_⟩
  intro T
  have he := ((hr (q, d)).2.2 T).2
  simp only [brownianShift_apply] at he
  change R (q, d) T ω = (d.val : ℝ) +
    ((B (i + 1) ((q : ℝ).toNNReal + T) ω - B i ((q : ℝ).toNNReal + T) ω) -
      (B (i + 1) (q : ℝ).toNNReal ω - B i (q : ℝ).toNNReal ω)) + _
  linarith only [he]

/-- Flattened source-facing same-driver control for Lemma 8.17. One event
covers every time, including the zero initial value and positivity at all
strictly positive times. -/
theorem exists_bessel_gap_control
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time m} {B : Particles Ω} (hB : BrownianFamily P F B)
    (β : ℝ) (hβ : 1 ≤ β) (i : ℤ) :
    ∃ Q : Time → Ω → ℝ, StronglyAdapted F Q ∧
      ∀ᵐ ω ∂P, Continuous (fun t => Q t ω) ∧ Q 0 ω = 0 ∧
        (∀ t, 0 ≤ Q t ω) ∧ (∀ t, 0 < t → 0 < Q t ω) ∧
        ∀ T : Time,
          IntervalIntegrable (fun r : ℝ => (Q r.toNNReal ω)⁻¹) volume 0 (T : ℝ) ∧
          Q T ω = B (i + 1) T ω - B i T ω +
            β * ∫ r in (0 : ℝ)..(T : ℝ), (Q r.toNNReal ω)⁻¹ := by
  obtain ⟨Q, hQa, hQ⟩ := exists_zero_bessel_gap hB β hβ i
  refine ⟨Q, hQa, ?_⟩
  filter_upwards [hQ] with ω hω
  exact ⟨hω.1.1, hω.1.2.2.1, hω.1.2.1, hω.2,
    fun T => ⟨(hω.1.2.2.2 T).1, (hω.1.2.2.2 T).2.1⟩⟩

/-- Exact Bessel normalization: dividing the gap and driver by `√2`
changes the reciprocal drift coefficient from β to β/2, hence the standard
Bessel dimension is β+1. No distributional assertion is hidden in this algebra. -/
theorem NonnegativeReciprocalPath.sqrt_two_normalization
    {β : ℝ} {G Q : Time → ℝ} (hQ : NonnegativeReciprocalPath β G Q) :
    NonnegativeReciprocalPath (β / 2) (fun t => G t / Real.sqrt 2) (fun t => Q t / Real.sqrt 2) := by
  have hs : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hsq : Real.sqrt (2 : ℝ) * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hcoeff : (β / 2) * Real.sqrt 2 = β / Real.sqrt 2 := by
    apply (eq_div_iff hs.ne').mpr
    calc
      _ = (β / 2) * (Real.sqrt 2 * Real.sqrt 2) := by ring
      _ = β := by rw [hsq]; ring
  refine ⟨hQ.1.div_const _, fun t => div_nonneg (hQ.2.1 t) hs.le, ?_, ?_⟩
  · simp only [hQ.2.2.1, zero_div]
  · intro T
    have hfun : (fun r : ℝ => (Q r.toNNReal / Real.sqrt 2)⁻¹) =
        fun r => Real.sqrt 2 * (Q r.toNNReal)⁻¹ := by
      funext r
      rw [inv_div, div_eq_mul_inv]
    have hInt : (∫ r in (0 : ℝ)..(T : ℝ), (Q r.toNNReal / Real.sqrt 2)⁻¹) =
        Real.sqrt 2 * ∫ r in (0 : ℝ)..(T : ℝ), (Q r.toNNReal)⁻¹ := by
      rw [hfun, intervalIntegral.integral_const_mul]
    refine ⟨?_, ?_, ?_⟩
    · rw [hfun]
      exact (hQ.2.2.2 T).1.const_mul _
    · rw [hInt, ← mul_assoc, hcoeff]
      change Q T / Real.sqrt 2 = G T / Real.sqrt 2 +
        (β / Real.sqrt 2) * ∫ r in (0 : ℝ)..(T : ℝ), (Q r.toNNReal)⁻¹
      rw [(hQ.2.2.2 T).2.1]
      ring
    · filter_upwards [(hQ.2.2.2 T).2.2] with r hr
      exact div_pos hr hs

/-- The constructed normalized gap satisfies the β+1-dimensional Bessel
equation with the normalized adjacent driver `(Bᵢ₊₁−Bᵢ)/√2`. -/
theorem exists_normalized_bessel_gap
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time m} {B : Particles Ω} (hB : BrownianFamily P F B)
    (β : ℝ) (hβ : 1 ≤ β) (i : ℤ) :
    ∃ R : Time → Ω → ℝ, StronglyAdapted F R ∧
      ∀ᵐ ω ∂P,
        NonnegativeReciprocalPath (β / 2)
          (fun t => (B (i + 1) t ω - B i t ω) / Real.sqrt 2) (fun t => R t ω) ∧
          ∀ t, 0 < t → 0 < R t ω := by
  obtain ⟨Q, hQa, hQ⟩ := exists_zero_bessel_gap hB β hβ i
  refine ⟨fun t ω => Q t ω / Real.sqrt 2, ?_, ?_⟩
  · intro t
    exact (hQa t).div stronglyMeasurable_const
  · filter_upwards [hQ] with ω hω
    refine ⟨hω.1.sqrt_two_normalization, fun t ht => ?_⟩
    exact div_pos (hω.2 t ht) (Real.sqrt_pos.mpr (by norm_num))

end
end InfiniteDyson
