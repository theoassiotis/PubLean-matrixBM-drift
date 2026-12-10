module
public import MatrixBMDrift.WideBesqAlmostSureSpeedTails
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! # Almost-sure quadratic speed along deterministic time sequences

The exponential bounds use the specified wide BESQ kernel. Borel--Cantelli
then gives almost-sure speed along every fixed sequence growing at least linearly.
No statement about interpolation between these times is used here.
-/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology BigOperators
namespace MatrixBMDrift

/-- A first Borel--Cantelli consequence of an exponential one-time bound. -/
theorem ae_eventually_notMem_of_exponential_bound {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (s : ℕ → Set Ω) (τ : ℕ → ℝ)
    (hτ : ∀ n : ℕ, (n : ℝ) ≤ τ n) {C c : ℝ} (hC : 0 ≤ C) (hc : 0 < c)
    (hbound : ∀ n, P.real (s n) ≤ C * Real.exp (-c * τ n)) :
    ∀ᵐ w ∂P, ∀ᶠ n in atTop, w ∉ s n := by
  have hsummable : Summable (fun n : ℕ => C * Real.exp ((n : ℝ)*(-c))) :=
    (Real.summable_exp_nat_mul_iff.mpr (neg_neg_of_pos hc)).mul_left C
  have hsum : (∑' n, P (s n)) < ∞ := by
    apply lt_of_le_of_lt (ENNReal.tsum_le_tsum (fun n => ?_)) hsummable.tsum_ofReal_lt_top
    rw [← ENNReal.ofReal_toReal (measure_ne_top P (s n))]
    apply ENNReal.ofReal_le_ofReal
    exact (hbound n).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hτ n])) hC)
  exact ae_eventually_notMem hsum.ne

theorem IsWideBESQ.quadratic_upper_tail_exponential {δ rate x a : ℝ}
    {L : ℝ → Measure RealPath} (h : IsWideBESQ δ rate L) (hδ : 2 ≤ δ)
    (hrate : 0 ≤ rate) (hx : 0 ≤ x) (ha : 2*rate < a) :
    ∃ C c : ℝ, 0<C ∧ 0<c ∧ ∀ t : Time, 1≤t →
      (L x).real {w | a*(t : ℝ)^2 ≤ w.val t} ≤ C*Real.exp (-c*(t : ℝ)) := by
  obtain ⟨C,c,hC,hc,hbound⟩ := wideBesq_quadratic_upper_tail_exponential (by linarith : 0≤δ/2-1) hrate hx ha
  refine ⟨C,c,hC,hc,fun t ht => ?_⟩
  have ht0 : 0<t := lt_of_lt_of_le zero_lt_one ht
  have hmap := h.map_eval_eq_wideBesqMarkovSemigroup hδ hrate hx t ht0
  have heval : Measurable (fun w : RealPath => w.val t) := (measurable_pi_apply t).comp measurable_subtype_coe
  have hevent : MeasurableSet {y : ℝ | a*(t : ℝ)^2≤y} := measurableSet_Ici
  have hmeasure := congrArg (fun μ : Measure ℝ => μ {y | a*(t : ℝ)^2≤y}) hmap
  rw [Measure.map_apply heval hevent] at hmeasure
  simp only [Set.preimage_ofPred_eq] at hmeasure
  change ((L x) {w | a*(t : ℝ)^2≤w.val t}).toReal ≤ _
  rw [hmeasure]
  exact hbound t ht

theorem IsWideBESQ.quadratic_lower_tail_exponential {δ rate x a : ℝ}
    {L : ℝ → Measure RealPath} (h : IsWideBESQ δ rate L) (hδ : 2 ≤ δ)
    (hrate : 0 ≤ rate) (hx : 0 ≤ x) (ha0 : 0<a) (ha : a<2*rate) :
    ∃ C c : ℝ, 0<C ∧ 0<c ∧ ∀ t : Time, 1≤t →
      (L x).real {w | w.val t≤a*(t : ℝ)^2} ≤ C*Real.exp (-c*(t : ℝ)) := by
  obtain ⟨C,c,hC,hc,hbound⟩ := wideBesq_quadratic_lower_tail_exponential (by linarith : 0≤δ/2-1) hrate hx ha0 ha
  refine ⟨C,c,hC,hc,fun t ht => ?_⟩
  have ht0 : 0<t := lt_of_lt_of_le zero_lt_one ht
  have hmap := h.map_eval_eq_wideBesqMarkovSemigroup hδ hrate hx t ht0
  have heval : Measurable (fun w : RealPath => w.val t) := (measurable_pi_apply t).comp measurable_subtype_coe
  have hevent : MeasurableSet {y : ℝ | y≤a*(t : ℝ)^2} := measurableSet_Iic
  have hmeasure := congrArg (fun μ : Measure ℝ => μ {y | y≤a*(t : ℝ)^2}) hmap
  rw [Measure.map_apply heval hevent] at hmeasure
  simp only [Set.preimage_ofPred_eq] at hmeasure
  change ((L x) {w | w.val t≤a*(t : ℝ)^2}).toReal ≤ _
  rw [hmeasure]
  exact hbound t ht

/-- Almost-sure upper bounds for each fixed speed threshold and deterministic
sequence whose n-th time is at least n+1. -/
theorem IsWideBESQ.ae_eventually_quadratic_upper {δ rate x a : ℝ}
    {L : ℝ → Measure RealPath} (h : IsWideBESQ δ rate L) (hδ : 2 ≤ δ)
    (hrate : 0 ≤ rate) (hx : 0 ≤ x) (ha : 2*rate<a)
    (τ : ℕ → Time) (hτ : ∀ n : ℕ, (n : ℝ)+1 ≤ τ n) :
    ∀ᵐ w ∂L x, ∀ᶠ n in atTop, w.val (τ n)/(τ n : ℝ)^2<a := by
  obtain ⟨Q,hQ⟩ := h
  let : IsProbabilityMeasure (L x) := (hQ x hx).2.1.1
  obtain ⟨C,c,hC,hc,hbound⟩ := (show IsWideBESQ δ rate L from ⟨Q,hQ⟩).quadratic_upper_tail_exponential hδ hrate hx ha
  have hBC := ae_eventually_notMem_of_exponential_bound (L x)
    (fun n => {w | a*(τ n : ℝ)^2≤w.val (τ n)}) (fun n => (τ n : ℝ))
    (fun n => by linarith [hτ n]) hC.le hc (fun n => hbound (τ n) (by exact_mod_cast (show (1 : ℝ)≤τ n by linarith [hτ n])))
  filter_upwards [hBC] with w hw
  filter_upwards [hw] with n hn
  have ht : 0<(τ n : ℝ)^2 := sq_pos_of_pos (by linarith [hτ n] : (0 : ℝ)<τ n)
  exact (div_lt_iff₀ ht).mpr (lt_of_not_ge hn)

/-- Almost-sure lower bounds; nonpositive thresholds follow directly from the
strictly positive path property, so zero rate is included. -/
theorem IsWideBESQ.ae_eventually_quadratic_lower {δ rate x a : ℝ}
    {L : ℝ → Measure RealPath} (h : IsWideBESQ δ rate L) (hδ : 2 ≤ δ)
    (hrate : 0 ≤ rate) (hx : 0 ≤ x) (ha : a<2*rate)
    (τ : ℕ → Time) (hτ : ∀ n : ℕ, (n : ℝ)+1 ≤ τ n) :
    ∀ᵐ w ∂L x, ∀ᶠ n in atTop, a<w.val (τ n)/(τ n : ℝ)^2 := by
  obtain ⟨Q,hQ⟩ := h
  let : IsProbabilityMeasure (L x) := (hQ x hx).2.1.1
  by_cases ha0 : 0<a
  · obtain ⟨C,c,hC,hc,hbound⟩ := (show IsWideBESQ δ rate L from ⟨Q,hQ⟩).quadratic_lower_tail_exponential hδ hrate hx ha0 ha
    have hBC := ae_eventually_notMem_of_exponential_bound (L x)
      (fun n => {w | w.val (τ n)≤a*(τ n : ℝ)^2}) (fun n => (τ n : ℝ))
      (fun n => by linarith [hτ n]) hC.le hc (fun n => hbound (τ n) (by exact_mod_cast (show (1 : ℝ)≤τ n by linarith [hτ n])))
    filter_upwards [hBC] with w hw
    filter_upwards [hw] with n hn
    have ht : 0<(τ n : ℝ)^2 := sq_pos_of_pos (by linarith [hτ n] : (0 : ℝ)<τ n)
    exact (lt_div_iff₀ ht).mpr (lt_of_not_ge hn)
  · filter_upwards [(hQ x hx).1] with w hw
    exact Filter.Eventually.of_forall (fun n => (le_of_not_gt ha0).trans_lt
      (div_pos (hw.2 (τ n) (by exact_mod_cast (show (0 : ℝ)<τ n by linarith [hτ n])))
        (sq_pos_of_pos (by linarith [hτ n] : (0 : ℝ)<τ n))))

/-- Source Eq. (16) along any fixed deterministic sequence growing at least
linearly. This is almost-sure convergence, including for zero rate. -/
theorem IsWideBESQ.ae_tendsto_quadratic_speed_sequence {δ rate x : ℝ}
    {L : ℝ → Measure RealPath} (h : IsWideBESQ δ rate L) (hδ : 2 ≤ δ)
    (hrate : 0 ≤ rate) (hx : 0 ≤ x)
    (τ : ℕ → Time) (hτ : ∀ n : ℕ, (n : ℝ)+1 ≤ τ n) :
    ∀ᵐ w ∂L x, Tendsto (fun n => w.val (τ n)/(τ n : ℝ)^2) atTop (𝓝 (2*rate)) := by
  have hu : ∀ j : ℕ, ∀ᵐ w ∂L x, ∀ᶠ n in atTop,
      w.val (τ n)/(τ n : ℝ)^2 < 2*rate+1/(j+1 : ℝ) := by
    intro j
    apply h.ae_eventually_quadratic_upper hδ hrate hx _ τ hτ
    have hp : 0<(1 : ℝ)/(j+1) := by positivity
    linarith
  have hl : ∀ j : ℕ, ∀ᵐ w ∂L x, ∀ᶠ n in atTop,
      2*rate-1/(j+1 : ℝ) < w.val (τ n)/(τ n : ℝ)^2 := by
    intro j
    apply h.ae_eventually_quadratic_lower hδ hrate hx _ τ hτ
    have hp : 0<(1 : ℝ)/(j+1) := by positivity
    linarith
  filter_upwards [ae_all_iff.mpr hu,ae_all_iff.mpr hl] with w hwu hwl
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨j,hj⟩ := exists_nat_one_div_lt (sub_pos.mpr ha)
    filter_upwards [hwl j] with n hn
    linarith
  · intro a ha
    obtain ⟨j,hj⟩ := exists_nat_one_div_lt (sub_pos.mpr ha)
    filter_upwards [hwu j] with n hn
    linarith

/-- In particular the full integer sequence has almost-sure quadratic speed. -/
theorem IsWideBESQ.ae_tendsto_quadratic_speed_nat {δ rate x : ℝ}
    {L : ℝ → Measure RealPath} (h : IsWideBESQ δ rate L) (hδ : 2 ≤ δ)
    (hrate : 0 ≤ rate) (hx : 0 ≤ x) :
    ∀ᵐ w ∂L x, Tendsto (fun n : ℕ => w.val ((n : Time)+1)/((n : ℝ)+1)^2)
      atTop (𝓝 (2*rate)) := by
  simpa only [NNReal.coe_add,NNReal.coe_natCast,NNReal.coe_one] using
    h.ae_tendsto_quadratic_speed_sequence hδ hrate hx (fun n => (n : Time)+1) (by intro n; simp)

/-- The unshifted integer-time formulation of the almost-sure speed. -/
theorem IsWideBESQ.ae_tendsto_quadratic_speed_integer {δ rate x : ℝ}
    {L : ℝ → Measure RealPath} (h : IsWideBESQ δ rate L) (hδ : 2 ≤ δ)
    (hrate : 0 ≤ rate) (hx : 0 ≤ x) :
    ∀ᵐ w ∂L x, Tendsto (fun n : ℕ => w.val (n : Time)/(n : ℝ)^2)
      atTop (𝓝 (2*rate)) := by
  filter_upwards [h.ae_tendsto_quadratic_speed_nat hδ hrate hx] with w hw
  apply (tendsto_add_atTop_iff_nat 1).mp
  simpa only [Nat.cast_add,Nat.cast_one] using hw

/-- In particular the almost-sure speed holds on dyadic times. -/
theorem IsWideBESQ.ae_tendsto_quadratic_speed_dyadic {δ rate x : ℝ}
    {L : ℝ → Measure RealPath} (h : IsWideBESQ δ rate L) (hδ : 2 ≤ δ)
    (hrate : 0 ≤ rate) (hx : 0 ≤ x) :
    ∀ᵐ w ∂L x, Tendsto (fun n : ℕ => w.val ((2 : Time)^n)/(2^n : ℝ)^2)
      atTop (𝓝 (2*rate)) := by
  apply h.ae_tendsto_quadratic_speed_sequence hδ hrate hx
  intro n
  change (n : ℝ)+1≤(2 : ℝ)^n
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Nat.cast_succ,pow_succ]
    have hn : (0 : ℝ)≤n := Nat.cast_nonneg n
    nlinarith

end MatrixBMDrift
