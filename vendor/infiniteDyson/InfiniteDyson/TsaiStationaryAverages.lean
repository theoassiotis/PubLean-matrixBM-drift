module

public import Mathlib.Dynamics.BirkhoffSum.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! Nonnegative stationary orbit averages for Tsai's constant-gap construction.
A maximal inequality gives the limsup bound. The complementary liminf bound
and almost-sure limit are proved here. 


-/
@[expose] public section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace InfiniteDyson

noncomputable section

variable {Ω : Type*}

/-- Maximum of zero and the first finite orbit sums, evaluated recursively
from the first iterate. -/
private def orbitSumMaximum (T : Ω → Ω) (f : Ω → ℝ) : ℕ → Ω → ℝ
  | 0, _ => 0
  | n + 1, x => max 0 (f x + orbitSumMaximum T f n (T x))

private theorem orbitSumMaximum_nonneg (T : Ω → Ω) (f : Ω → ℝ) (n : ℕ) (x : Ω) :
    0 ≤ orbitSumMaximum T f n x := by
  cases n <;> simp [orbitSumMaximum]

private theorem orbitSumMaximum_monotone (T : Ω → Ω) (f : Ω → ℝ) :
    Monotone (orbitSumMaximum T f) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero => exact fun x => orbitSumMaximum_nonneg T f 1 x
  | succ n ih =>
    intro x
    exact max_le_max le_rfl (add_le_add_right (ih (T x)) _)

private theorem birkhoffSum_le_orbitSumMaximum (T : Ω → Ω) (f : Ω → ℝ)
    (n : ℕ) (x : Ω) : birkhoffSum T f n x ≤ orbitSumMaximum T f n x := by
  induction n generalizing x with
  | zero => simp [orbitSumMaximum]
  | succ n ih =>
    rw [birkhoffSum_succ_apply', orbitSumMaximum]
    exact le_max_of_le_right (add_le_add_right (ih (T x)) _)

variable [MeasurableSpace Ω]

private theorem measurable_orbitSumMaximum {T : Ω → Ω} (hT : Measurable T)
    {f : Ω → ℝ} (hf : Measurable f) (n : ℕ) : Measurable (orbitSumMaximum T f n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact measurable_const.max (hf.add (ih.comp hT))

private theorem integrable_orbitSumMaximum {μ : Measure Ω} {T : Ω → Ω}
    (hT : MeasurePreserving T μ μ) {f : Ω → ℝ} (hf : Integrable f μ) (n : ℕ) :
    Integrable (orbitSumMaximum T f n) μ := by
  induction n with
  | zero => exact integrable_zero _ _ _
  | succ n ih =>
    exact (integrable_zero Ω ℝ μ).sup (hf.add (hT.integrable_comp_of_integrable ih))

omit [MeasurableSpace Ω] in
private theorem orbitSumMaximum_sub_comp_le_indicator (T : Ω → Ω) (f : Ω → ℝ)
    (n : ℕ) (x : Ω) :
    orbitSumMaximum T f n x - orbitSumMaximum T f n (T x) ≤
      {y | 0 < orbitSumMaximum T f n y}.indicator f x := by
  by_cases hx : x ∈ {y | 0 < orbitSumMaximum T f n y}
  · rw [indicator_of_mem hx]
    cases n with
    | zero => exact (lt_irrefl 0 (show 0 < (0 : ℝ) from hx)).elim
    | succ n =>
      have hPos : 0 < f x + orbitSumMaximum T f n (T x) := by
        simpa only [mem_ofPred_eq, orbitSumMaximum, lt_max_iff, lt_irrefl, false_or] using hx
      rw [orbitSumMaximum, max_eq_right hPos.le]
      have h := orbitSumMaximum_monotone T f (Nat.le_succ n) (T x)
      linarith
  · rw [indicator_of_notMem hx]
    have hPos : orbitSumMaximum T f n x ≤ 0 := le_of_not_gt hx
    linarith [orbitSumMaximum_nonneg T f n (T x)]

/-- The maximal ergodic inequality in the full-measure case used below.
If some finite orbit sum of `f` is positive almost surely, its integral
is nonnegative. -/
theorem integral_nonneg_of_ae_exists_pos_birkhoffSum {μ : Measure Ω}
    {T : Ω → Ω} (hT : MeasurePreserving T μ μ) {f : Ω → ℝ}
    (hf : Measurable f) (hi : Integrable f μ)
    (hPos : ∀ᵐ x ∂μ, ∃ n, 0 < birkhoffSum T f n x) :
    0 ≤ ∫ x, f x ∂μ := by
  let E := fun n => {x | 0 < orbitSumMaximum T f n x}
  have hE (n : ℕ) : MeasurableSet (E n) :=
    measurableSet_lt measurable_const (measurable_orbitSumMaximum hT.measurable hf n)
  let F := fun n => (E n).indicator f
  have hF (n : ℕ) : Measurable (F n) := hf.indicator (hE n)
  have hI (n : ℕ) : 0 ≤ ∫ x, F n x ∂μ := by
    let s := orbitSumMaximum T f n
    have hs : Measurable s := measurable_orbitSumMaximum hT.measurable hf n
    have hsi : Integrable s μ := integrable_orbitSumMaximum hT hi n
    have hsc : Integrable (fun x => s (T x)) μ := hT.integrable_comp_of_integrable hsi
    have hEq : (∫ x, s (T x) ∂μ) = ∫ x, s x ∂μ := by
      rw [← integral_map hT.measurable.aemeasurable hs.aestronglyMeasurable, hT.map_eq]
    have hZero : (∫ x, s x - s (T x) ∂μ) = 0 := by
      rw [integral_sub hsi hsc, hEq, sub_self]
    rw [← hZero]
    exact integral_mono (hsi.sub hsc) (hi.indicator (hE n)) (orbitSumMaximum_sub_comp_le_indicator T f n)
  have hLim : Tendsto (fun n => ∫ x, F n x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖f x‖)
    · exact Eventually.of_forall (fun n => (hF n).aestronglyMeasurable)
    · exact Eventually.of_forall (fun n => ae_of_all _ (fun x => by
        by_cases hx : x ∈ E n
        · rw [show F n x = f x from indicator_of_mem hx _]
        · rw [show F n x = 0 from indicator_of_notMem hx _]
          simp))
    · exact hi.norm
    · filter_upwards [hPos] with x hx
      obtain ⟨n, hn⟩ := hx
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop n] with m hm
      have hxE : x ∈ E m := hn.trans_le ((birkhoffSum_le_orbitSumMaximum T f n x).trans
        (orbitSumMaximum_monotone T f hm x))
      exact (indicator_of_mem hxE f).symm
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds hLim hI


/-- The nonnegative orbit average. Index zero has value zero. -/
def nonnegativeOrbitAverage (T : Ω → Ω) (g : Ω → ℝ≥0∞) (n : ℕ) (x : Ω) : ℝ≥0∞ :=
  birkhoffSum T g n x / (n : ℝ≥0∞)

theorem measurable_nonnegativeOrbitAverage {T : Ω → Ω} (hT : Measurable T)
    {g : Ω → ℝ≥0∞} (hg : Measurable g) (n : ℕ) :
    Measurable (nonnegativeOrbitAverage T g n) := by
  apply Measurable.div _ measurable_const
  exact Finset.measurable_fun_sum _ fun i _ => hg.comp (hT.iterate i)

omit [MeasurableSpace Ω] in
private theorem limsup_mul_of_tendsto_one {u v : ℕ → ℝ≥0∞}
    (hv : Tendsto v atTop (𝓝 1)) :
    limsup (fun n => u n * v n) atTop = limsup u atTop := by
  change limsup (u * v) atTop = _
  apply le_antisymm
  · have h₁ : limsup v atTop ≠ ∞ := by rw [hv.limsup_eq]; simp
    have h₂ : limsup v atTop ≠ 0 := by rw [hv.limsup_eq]; simp
    simpa only [hv.limsup_eq, mul_one] using
      (ENNReal.limsup_mul_le' (u := u) (v := v) (Or.inr h₁) (Or.inr h₂))
  · simpa only [hv.liminf_eq, mul_one] using
      (ENNReal.le_limsup_mul (u := u) (v := v) (f := atTop))

omit [MeasurableSpace Ω] in
private theorem limsup_nonnegativeOrbitAverage_comp_eq (T : Ω → Ω) (g : Ω → ℝ≥0∞)
    (x : Ω) (hx : g x ≠ ∞) :
    limsup (fun n => nonnegativeOrbitAverage T g n (T x)) atTop =
      limsup (fun n => nonnegativeOrbitAverage T g n x) atTop := by
  let a := fun n => nonnegativeOrbitAverage T g n x
  let a' := fun n => nonnegativeOrbitAverage T g n (T x)
  let r := fun n : ℕ => 1 + (n : ℝ≥0∞)⁻¹
  let d := fun n : ℕ => g x / (n : ℝ≥0∞)
  have hr : Tendsto r atTop (𝓝 1) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := (1 : ℝ≥0∞))).add ENNReal.tendsto_inv_nat_nhds_zero
  have hd : Tendsto d atTop (𝓝 0) := by
    have ht := ((ENNReal.continuous_mul_const hx).tendsto (0 : ℝ≥0∞)).comp
      ENNReal.tendsto_inv_nat_nhds_zero
    change Tendsto (fun n : ℕ => (n : ℝ≥0∞)⁻¹ * g x) atTop
      (𝓝 ((0 : ℝ≥0∞) * g x)) at ht
    rw [zero_mul] at ht
    simpa only [d, ENNReal.div_eq_inv_mul] using ht
  have he : (fun n => d n + a' n) =ᶠ[atTop] (fun n => a (n + 1) * r n) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn₀ : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn.ne'
    have hnTop : (n : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
    have hn₁₀ : ((n + 1 : ℕ) : ℝ≥0∞) ≠ 0 := by simp
    have hn₁Top : ((n + 1 : ℕ) : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
    have hrat : r n = ((n + 1 : ℕ) : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹ := by
      dsimp only [r]
      rw [Nat.cast_add, Nat.cast_one, add_mul, ENNReal.mul_inv_cancel hn₀ hnTop, one_mul]
    symm
    calc
      a (n + 1) * r n =
          (a (n + 1) * ((n + 1 : ℕ) : ℝ≥0∞)) * (n : ℝ≥0∞)⁻¹ := by
            rw [hrat, mul_assoc]
      _ = birkhoffSum T g (n + 1) x * (n : ℝ≥0∞)⁻¹ := by
          have hcancel : a (n + 1) * ((n + 1 : ℕ) : ℝ≥0∞) = birkhoffSum T g (n + 1) x :=
            ENNReal.div_mul_cancel hn₁₀ hn₁Top
          rw [hcancel]
      _ = d n + a' n := by
          rw [show d n + a' n = g x / (n : ℝ≥0∞) + birkhoffSum T g n (T x) / (n : ℝ≥0∞) from rfl,
            ENNReal.div_add_div_same, ← birkhoffSum_succ_apply', div_eq_mul_inv]
  change limsup a' atTop = limsup a atTop
  calc
    limsup a' atTop = limsup (d + a') atTop := (ENNReal.limsup_add_of_left_tendsto_zero hd a').symm
    _ = limsup (fun n => a (n + 1) * r n) atTop := limsup_congr he
    _ = limsup (fun n => a (n + 1)) atTop := limsup_mul_of_tendsto_one hr
    _ = limsup a atTop := limsup_nat_add _ _

/-- Upper expectation for the limsup of nonnegative time averages on a
probability space. The proof only needs the maximal inequality, applied
to the observable minus a truncated invariant limsup. -/
theorem lintegral_limsup_nonnegativeOrbitAverage_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : Ω → Ω} (hT : MeasurePreserving T μ μ) {g : Ω → ℝ≥0∞} (hg : Measurable g)
    (hInt : (∫⁻ x, g x ∂μ) ≠ ∞) :
    (∫⁻ x, limsup (fun n => nonnegativeOrbitAverage T g n x) atTop ∂μ) ≤ ∫⁻ x, g x ∂μ := by
  let L : Ω → ℝ≥0∞ := fun x => limsup (fun n => nonnegativeOrbitAverage T g n x) atTop
  have hL : Measurable L := Measurable.limsup (measurable_nonnegativeOrbitAverage hT.measurable hg)
  have hFin : ∀ᵐ x ∂μ, g x < ∞ := ae_lt_top' hg.aemeasurable hInt
  have hOrbitFin : ∀ᵐ x ∂μ, ∀ i : ℕ, g (T^[i] x) < ∞ :=
    ae_all_iff.mpr fun i => (hT.iterate i).quasiMeasurePreserving.ae hFin
  have hReal : Integrable (fun x => (g x).toReal) μ :=
    integrable_toReal_of_lintegral_ne_top hg.aemeasurable hInt
  have hCap (m : ℕ) : (∫⁻ x, L x ⊓ (m : ℝ≥0∞) ∂μ) ≤ ∫⁻ x, g x ∂μ := by
    let c := fun x => L x ⊓ (m : ℝ≥0∞)
    let a := fun x => (c x).toReal
    have hc : Measurable c := hL.min measurable_const
    have ha : Measurable a := hc.ennreal_toReal
    have hcFin (x : Ω) : c x < ∞ := lt_of_le_of_lt inf_le_right (ENNReal.natCast_lt_top _)
    have haInt : Integrable a μ := by
      apply integrable_toReal_of_lintegral_ne_top hc.aemeasurable
      exact ((lintegral_mono (f := c) (g := fun _ => (m : ℝ≥0∞)) fun _ => inf_le_right).trans_lt
        (by simp)).ne
    have hCapReal : (∫ x, a x ∂μ) ≤ ∫ x, (g x).toReal ∂μ := by
      apply le_of_forall_pos_le_add
      intro ε hε
      let b := fun x => a x - ε
      let f := fun x => (g x).toReal - b x
      have hb : Measurable b := ha.sub_const ε
      have hbInt : Integrable b μ := haInt.sub (integrable_const ε)
      have hPos : ∀ᵐ x ∂μ, ∃ n, 0 < birkhoffSum T f n x := by
        filter_upwards [hOrbitFin] with x hx
        have hInv : ∀ i : ℕ, b (T^[i] x) = b x := by
          intro i
          induction i with
          | zero => rfl
          | succ i ih =>
            have hh : L (T (T^[i] x)) = L (T^[i] x) :=
              limsup_nonnegativeOrbitAverage_comp_eq T g _ (hx i).ne
            rw [Function.iterate_succ_apply']
            exact (congrArg (fun q : ℝ≥0∞ => (q ⊓ (m : ℝ≥0∞)).toReal - ε) hh).trans ih
        by_cases hNeg : b x < 0
        · refine ⟨1, ?_⟩
          rw [birkhoffSum_one_apply]
          exact sub_pos.mpr (hNeg.trans_le ENNReal.toReal_nonneg)
        · have hb0 : 0 ≤ b x := le_of_not_gt hNeg
          have ha0 : 0 < a x := by
            change 0 ≤ a x - ε at hb0
            linarith
          have hlt : ENNReal.ofReal (b x) < L x := by
            calc
              _ < ENNReal.ofReal (a x) := (ENNReal.ofReal_lt_ofReal_iff ha0).mpr (by
                dsimp only [b]
                linarith)
              _ = c x := ENNReal.ofReal_toReal (hcFin x).ne
              _ ≤ L x := inf_le_left
          obtain ⟨n, hn, hn0⟩ := ((frequently_lt_of_lt_limsup (by isBoundedDefault) hlt).and_eventually
            (eventually_gt_atTop (0 : ℕ))).exists
          have hSFin : birkhoffSum T g n x ≠ ∞ := by
            unfold birkhoffSum
            exact ENNReal.sum_ne_top.mpr fun i _ => (hx i).ne
          have hAFin : nonnegativeOrbitAverage T g n x ≠ ∞ :=
            ENNReal.div_ne_top hSFin (by exact_mod_cast hn0.ne')
          have hnReal : b x < (nonnegativeOrbitAverage T g n x).toReal :=
            (ENNReal.ofReal_lt_iff_lt_toReal hb0 hAFin).mp hn
          have hPosn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn0
          rw [nonnegativeOrbitAverage, ENNReal.toReal_div, ENNReal.toReal_natCast,
            birkhoffSum, ENNReal.toReal_sum (fun i _ => (hx i).ne)] at hnReal
          refine ⟨n, ?_⟩
          have hnSum := (lt_div_iff₀ hPosn).mp hnReal
          have hB : (∑ i ∈ Finset.range n, b (T^[i] x)) = (n : ℝ) * b x := by
            simp [hInv, nsmul_eq_mul]
          unfold birkhoffSum f
          rw [Finset.sum_sub_distrib, hB]
          linarith
      have hMean := integral_nonneg_of_ae_exists_pos_birkhoffSum hT
        (hg.ennreal_toReal.sub hb) (hReal.sub hbInt) hPos
      change 0 ≤ ∫ x, (g x).toReal - b x ∂μ at hMean
      rw [integral_sub hReal hbInt] at hMean
      have hbEq : (∫ x, b x ∂μ) = (∫ x, a x ∂μ) - ε := by
        rw [show b = (fun x => a x - ε) from rfl, integral_sub haInt (integrable_const ε)]
        simp
      rw [hbEq] at hMean
      linarith
    rw [← ENNReal.toReal_le_toReal (by
      apply ne_of_lt
      exact (lintegral_mono (f := c) (g := fun _ => (m : ℝ≥0∞)) fun _ => inf_le_right).trans_lt
        (by simp)) hInt,
      ← integral_toReal hc.aemeasurable (ae_of_all _ hcFin), ← integral_toReal hg.aemeasurable hFin]
    exact hCapReal
  have hSup : L = fun x => ⨆ m : ℕ, L x ⊓ (m : ℝ≥0∞) := by
    funext x
    rw [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
  change (∫⁻ x, L x ∂μ) ≤ _
  rw [hSup, lintegral_iSup (fun m => hL.min measurable_const)]
  · exact iSup_le hCap
  · intro a b hab x
    exact inf_le_inf_left _ (Nat.cast_le.mpr hab)


omit [MeasurableSpace Ω] in
private theorem nonnegativeOrbitAverage_mono (T : Ω → Ω) {f g : Ω → ℝ≥0∞} (hfg : f ≤ g)
    (n : ℕ) (x : Ω) :
    nonnegativeOrbitAverage T f n x ≤ nonnegativeOrbitAverage T g n x := by
  unfold nonnegativeOrbitAverage
  simp only [div_eq_mul_inv]
  gcongr
  exact Finset.sum_le_sum fun i _ => hfg (T^[i] x)

omit [MeasurableSpace Ω] in
private theorem nonnegativeOrbitAverage_const (T : Ω → Ω) (c : ℝ≥0∞) {n : ℕ}
    (hn : n ≠ 0) (x : Ω) :
    nonnegativeOrbitAverage T (fun _ => c) n x = c := by
  unfold nonnegativeOrbitAverage birkhoffSum
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm, div_eq_mul_inv,
    mul_assoc, ENNReal.mul_inv_cancel (by exact_mod_cast hn) (ENNReal.natCast_ne_top n), mul_one]

omit [MeasurableSpace Ω] in
private theorem nonnegativeOrbitAverage_le_const (T : Ω → Ω)
    {g : Ω → ℝ≥0∞} {c : ℝ≥0∞} (hc : ∀ x, g x ≤ c) (n : ℕ) (x : Ω) :
    nonnegativeOrbitAverage T g n x ≤ c := by
  by_cases hn : n = 0
  · simp [hn, nonnegativeOrbitAverage]
  · exact (nonnegativeOrbitAverage_mono T hc n x).trans_eq
      (nonnegativeOrbitAverage_const T c hn x)

omit [MeasurableSpace Ω] in
private theorem nonnegativeOrbitAverage_const_sub (T : Ω → Ω)
    {g : Ω → ℝ≥0∞} {c : ℝ≥0∞} (hc : ∀ x, g x ≤ c) (hcfin : c ≠ ∞)
    {n : ℕ} (hn : n ≠ 0) (x : Ω) :
    nonnegativeOrbitAverage T (fun y => c - g y) n x =
      c - nonnegativeOrbitAverage T g n x := by
  have hadd : nonnegativeOrbitAverage T (fun y => c - g y) n x +
      nonnegativeOrbitAverage T g n x = c := by
    unfold nonnegativeOrbitAverage
    rw [ENNReal.div_add_div_same, ← birkhoffSum_add_apply]
    have hfun : (fun y => c - g y) + g = fun _ => c := by
      funext y
      exact tsub_add_cancel_of_le (hc y)
    change nonnegativeOrbitAverage T ((fun y => c - g y) + g) n x = c
    rw [hfun, nonnegativeOrbitAverage_const T c hn x]
  have hnfin : nonnegativeOrbitAverage T g n x ≠ ∞ :=
    ne_top_of_le_ne_top hcfin (nonnegativeOrbitAverage_le_const T hc n x)
  exact (ENNReal.cancel_of_ne hnfin).eq_tsub_of_add_eq hadd

private theorem lintegral_le_liminf_nonnegativeOrbitAverage_of_le {μ : Measure Ω}
    [IsProbabilityMeasure μ] {T : Ω → Ω} (hT : MeasurePreserving T μ μ)
    {g : Ω → ℝ≥0∞} (hg : Measurable g) {c : ℝ≥0∞} (hcfin : c ≠ ∞)
    (hc : ∀ x, g x ≤ c) :
    (∫⁻ x, g x ∂μ) ≤ ∫⁻ x, liminf (fun n => nonnegativeOrbitAverage T g n x) atTop ∂μ := by
  let L := fun x => liminf (fun n => nonnegativeOrbitAverage T g n x) atTop
  have hL : Measurable L := Measurable.liminf (measurable_nonnegativeOrbitAverage hT.measurable hg)
  have hLc (x : Ω) : L x ≤ c := by
    have hle : L x ≤ limsup (fun n => nonnegativeOrbitAverage T g n x) atTop := liminf_le_limsup
    exact hle.trans (limsup_le_of_le (by isBoundedDefault)
      (Eventually.of_forall (nonnegativeOrbitAverage_le_const T hc · x)))
  have hcomplim (x : Ω) :
      limsup (fun n => nonnegativeOrbitAverage T (fun y => c - g y) n x) atTop = c - L x := by
    rw [← ENNReal.limsup_const_sub atTop _ hcfin]
    apply limsup_congr
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact nonnegativeOrbitAverage_const_sub T hc hcfin hn.ne' x
  have hcompfin : (∫⁻ x, c - g x ∂μ) ≠ ∞ := by
    apply ne_top_of_le_ne_top hcfin
    simpa using (lintegral_mono (μ := μ) (f := fun x => c - g x)
      (g := fun _ => c) (fun _ => tsub_le_self))
  have hcomp : (∫⁻ x, c - L x ∂μ) ≤ ∫⁻ x, c - g x ∂μ := by
    simp_rw [← hcomplim]
    exact lintegral_limsup_nonnegativeOrbitAverage_le hT (measurable_const.sub hg) hcompfin
  have hLg : (∫⁻ x, L x ∂μ) + (∫⁻ x, c - L x ∂μ) = c := by
    rw [← lintegral_add_left hL]
    simpa only [Pi.add_apply, add_comm] using
      (show (∫⁻ x, c - L x + L x ∂μ) = c from by
        simp_rw [fun x => tsub_add_cancel_of_le (hLc x)]
        simp)
  have hcg : (∫⁻ x, g x ∂μ) + (∫⁻ x, c - g x ∂μ) = c := by
    rw [← lintegral_add_left hg]
    simpa only [Pi.add_apply, add_comm] using
      (show (∫⁻ x, c - g x + g x ∂μ) = c from by
        simp_rw [fun x => tsub_add_cancel_of_le (hc x)]
        simp)
  apply (ENNReal.cancel_of_ne hcompfin).add_le_add_iff_right.mp
  calc
    (∫⁻ x, g x ∂μ) + (∫⁻ x, c - g x ∂μ) = c := hcg
    _ = (∫⁻ x, L x ∂μ) + (∫⁻ x, c - L x ∂μ) := hLg.symm
    _ ≤ (∫⁻ x, L x ∂μ) + (∫⁻ x, c - g x ∂μ) := add_le_add_right hcomp _

private theorem lintegral_le_liminf_nonnegativeOrbitAverage {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : Ω → Ω} (hT : MeasurePreserving T μ μ) {g : Ω → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ x, g x ∂μ) ≤ ∫⁻ x, liminf (fun n => nonnegativeOrbitAverage T g n x) atTop ∂μ := by
  let gcap := fun (m : ℕ) x => g x ⊓ (m : ℝ≥0∞)
  have hgcap (m : ℕ) : Measurable (gcap m) := hg.min measurable_const
  have hsup : g = fun x => ⨆ m : ℕ, gcap m x := by
    funext x
    simp only [gcap, ← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
  conv_lhs => rw [hsup]
  rw [lintegral_iSup hgcap (fun a b hab x => inf_le_inf_left _ (Nat.cast_le.mpr hab))]
  apply iSup_le
  intro m
  apply (lintegral_le_liminf_nonnegativeOrbitAverage_of_le hT (hgcap m)
    (ENNReal.natCast_ne_top m) (fun _ => inf_le_right)).trans
  apply lintegral_mono
  intro x
  exact liminf_le_liminf (Eventually.of_forall fun n =>
    nonnegativeOrbitAverage_mono T (fun _ => inf_le_left) n x)

/-- The nonnegative pointwise ergodic theorem in the form used for the
stationary bounds in Tsai, arXiv:1405.6692v3, Lemmas 5.3–5.4. The forward
averages converge almost surely to a measurable limit with the same mean. -/
theorem exists_nonnegativeOrbitAverage_limit {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : Ω → Ω} (hT : MeasurePreserving T μ μ) {g : Ω → ℝ≥0∞} (hg : Measurable g)
    (hInt : (∫⁻ x, g x ∂μ) ≠ ∞) :
    ∃ L : Ω → ℝ≥0∞, Measurable L ∧
      (∀ᵐ x ∂μ, Tendsto (fun n => nonnegativeOrbitAverage T g n x) atTop (𝓝 (L x))) ∧
      (∫⁻ x, L x ∂μ) = ∫⁻ x, g x ∂μ := by
  let L := fun x => limsup (fun n => nonnegativeOrbitAverage T g n x) atTop
  let l := fun x => liminf (fun n => nonnegativeOrbitAverage T g n x) atTop
  have hL : Measurable L := Measurable.limsup (measurable_nonnegativeOrbitAverage hT.measurable hg)
  have hle : l ≤ L := fun _ => liminf_le_limsup
  have hlow := lintegral_le_liminf_nonnegativeOrbitAverage hT hg
  have hupp := lintegral_limsup_nonnegativeOrbitAverage_le hT hg hInt
  have hL_eq : (∫⁻ x, L x ∂μ) = ∫⁻ x, g x ∂μ :=
    le_antisymm hupp (hlow.trans (lintegral_mono hle))
  have hlfin : (∫⁻ x, l x ∂μ) ≠ ∞ := ne_top_of_le_ne_top hInt ((lintegral_mono hle).trans hupp)
  have h := ae_eq_of_ae_le_of_lintegral_le (ae_of_all μ hle) hlfin hL.aemeasurable (hupp.trans hlow)
  refine ⟨L, hL, h.mono (fun x hx => ?_), hL_eq⟩
  exact tendsto_of_liminf_eq_limsup hx rfl

end

end InfiniteDyson

end
