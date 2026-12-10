module

public import InfiniteDyson.FiniteDysonInputs
public import LaguerreEvolution.Internal.AdaptedTimePrimitive
public import LaguerreEvolution.Internal.ContinuousProcessLimits
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecificLimits.Normed

/-! Causal Picard construction for the time-dependent additive equation
used in the scalar regularization of Tsai, arXiv:1405.6692v3, Lemma 3.3. -/

@[expose] public section

open Filter Set MeasureTheory
open LaguerreGeneral.Internal
open scoped BigOperators NNReal Topology Nat

namespace InfiniteDyson

noncomputable section

private theorem additivePicard_increment
    (f : Time × ℝ → ℝ) (X : ℕ → Time → ℝ) (W : Time → ℝ)
    (hf : Continuous f) (hX : ∀ n, Continuous (X n)) (h0 : X 0 = W)
    (heq : ∀ n t, X (n + 1) t = W t + ∫ r in (0 : ℝ)..(t : ℝ), f (r.toNNReal, X n r.toNNReal))
    (T : Time) (L : ℝ≥0) (hL : ∀ t ≤ T, LipschitzWith L (fun x => f (t, x)))
    (M : ℝ) (hM : ∀ t ≤ T, ‖f (t, X 0 t)‖ ≤ M) :
    ∀ n t, t ≤ T →
      ‖X (n + 1) t - X n t‖ ≤ (M * T) * (L * (t : ℝ)) ^ n / (n ! : ℝ) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 bot_le)
  have hc (n : ℕ) : Continuous (fun r : ℝ => f (r.toNNReal, X n r.toNNReal)) :=
    hf.comp (continuous_real_toNNReal.prodMk ((hX n).comp continuous_real_toNNReal))
  intro n
  induction n with
  | zero =>
    intro t ht
    rw [heq, h0, add_sub_cancel_left]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M) ?_).trans ?_
    · intro r hr
      rw [uIoc_of_le t.coe_nonneg] at hr
      simpa only [h0] using hM r.toNNReal
        (Real.toNNReal_le_iff_le_coe.mpr (hr.2.trans (NNReal.coe_le_coe.mpr ht)))
    · rw [sub_zero, abs_of_nonneg t.coe_nonneg]
      exact mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr ht) hM0
  | succ n ih =>
    intro t ht
    rw [heq (n + 1), heq n, add_sub_add_left_eq_sub,
      ← intervalIntegral.integral_sub ((hc _).intervalIntegrable _ _) ((hc _).intervalIntegrable _ _)]
    have hbound : ‖∫ r in (0 : ℝ)..(t : ℝ),
          f (r.toNNReal, X (n + 1) r.toNNReal) - f (r.toNNReal, X n r.toNNReal)‖ ≤
        ∫ r in (0 : ℝ)..(t : ℝ), (L : ℝ) * ((M * T) * (L * r) ^ n / (n ! : ℝ)) := by
      refine (intervalIntegral.norm_integral_le_integral_norm t.coe_nonneg).trans ?_
      apply intervalIntegral.integral_mono_on t.coe_nonneg
        (((hc _).sub (hc _)).norm.intervalIntegrable _ _)
        ((by fun_prop : Continuous (fun r : ℝ => (L : ℝ) * ((M * T) * (L * r) ^ n / (n ! : ℝ)))).intervalIntegrable _ _)
      intro r hr
      have hrt : r.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr hr.2
      have h1 := (hL r.toNNReal (hrt.trans ht)).dist_le_mul (X (n + 1) r.toNNReal) (X n r.toNNReal)
      rw [dist_eq_norm, dist_eq_norm] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left
        (by simpa only [Real.coe_toNNReal r hr.1] using ih r.toNNReal (hrt.trans ht)) L.coe_nonneg)
    refine hbound.trans (le_of_eq ?_)
    simp_rw [mul_pow]
    have hrewrite (r : ℝ) : (L : ℝ) * (M * T * ((L : ℝ) ^ n * r ^ n) / (n ! : ℝ)) =
        ((L : ℝ) * (M * T) * (L : ℝ)^n / (n ! : ℝ)) * r^n := by ring
    simp_rw [hrewrite, intervalIntegral.integral_const_mul, integral_pow, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_succ, zero_pow (Nat.succ_ne_zero _), sub_zero, pow_succ]
    have hn : (n ! : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero n)
    have hnp : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp

private theorem additivePicard_uniform
    (X : ℕ → Time → ℝ) (T : Time) (a : ℕ → ℝ) (ha : Summable a)
    (hbound : ∀ n t, t ≤ T → ‖X (n + 1) t - X n t‖ ≤ a n) :
    TendstoUniformlyOn X (fun t => limsup (fun n => X n t) atTop) atTop (Iic T) := by
  let d := fun n t => X (n + 1) t - X n t
  have hsum := tendstoUniformlyOn_tsum_nat_eventually (f := d) (s := Iic T) ha
    (Eventually.of_forall hbound)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hsum ε hε] with n hn t ht
  have htel (k : ℕ) : (∑ j ∈ Finset.range k, d j t) = X k t - X 0 t :=
    Finset.sum_range_sub (fun n => X n t) k
  have hlim : Tendsto (fun n => X n t) atTop (𝓝 ((∑' j, d j t) + X 0 t)) := by
    refine ((hsum.tendsto_at ht).add_const (X 0 t)).congr' (Eventually.of_forall fun k => ?_)
    rw [htel, sub_add_cancel]
  rw [hlim.limsup_eq]
  have heq : dist ((∑' j, d j t) + X 0 t) (X n t) =
      dist (∑' j, d j t) (∑ j ∈ Finset.range n, d j t) := by
    rw [htel, Real.dist_eq, Real.dist_eq]
    congr 1
    ring
  rw [heq]
  exact hn t ht

/-- The adapted Picard limit for a continuous additive input and a random
drift that is uniformly Lipschitz in space on each compact time interval.
Each iterate uses the causal time primitive, so the limit retains adaptation
to the original filtration even when Lipschitz constants are path-dependent. -/
theorem exists_additive_integral_of_locally_uniform_lipschitz
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    (F : Filtration Time m) (W : Time → Ω → ℝ) (hWa : StronglyAdapted F W)
    (hWc : ∀ᵐ ω ∂P, Continuous (fun t => W t ω))
    (D : Ω → Time × ℝ → ℝ)
    (hDa : ∀ Y : Time → Ω → ℝ, StronglyAdapted F Y →
      StronglyAdapted F (fun t ω => D ω (t, Y t ω)))
    (hDc : ∀ᵐ ω ∂P, Continuous (D ω))
    (hL : ∀ᵐ ω ∂P, ∀ T : Time, ∃ L : ℝ≥0, ∀ t ≤ T,
      LipschitzWith L (fun x => D ω (t,x))) :
    ∃ Y : Time → Ω → ℝ, StronglyAdapted F Y ∧
      ∀ᵐ ω ∂P, Continuous (fun t => Y t ω) ∧ ∀ t,
        Y t ω = W t ω + ∫ r in (0 : ℝ)..(t : ℝ), D ω (r.toNNReal,Y r.toNNReal ω) := by
  let X : ℕ → Time → Ω → ℝ := fun n => Nat.rec W
    (fun _ Y t ω => W t ω + adaptedTimePrimitive (fun s α => D α (s,Y s α)) t ω) n
  have hXa (n : ℕ) : StronglyAdapted F (X n) := by
    induction n with
    | zero => exact hWa
    | succ n ih =>
      exact hWa.add (adaptedTimePrimitive_stronglyAdapted F _ (hDa _ ih))
  let Y : Time → Ω → ℝ := fun t ω => limsup (fun n => X n t ω) atTop
  refine ⟨Y, fun t => (Measurable.limsup (fun n => (hXa n t).measurable)).stronglyMeasurable, ?_⟩
  filter_upwards [hWc, hDc, hL] with ω hW hf hLip
  have hxc (n : ℕ) : Continuous fun t => X n t ω := by
    induction n with
    | zero => exact hW
    | succ n ih =>
      have hC : Continuous (fun s => D ω (s,X n s ω)) := hf.comp (continuous_id.prodMk ih)
      have hInt (a b : ℝ) : IntervalIntegrable
          (fun r : ℝ => D ω (r.toNNReal, X n r.toNNReal ω)) volume a b :=
        (hC.comp continuous_real_toNNReal).intervalIntegrable a b
      have hEq : (fun t => X (n + 1) t ω) =
          fun t => W t ω + ∫ r in Ioc (0 : ℝ) (t : ℝ), D ω (r.toNNReal,X n r.toNNReal ω) := by
        funext t
        change W t ω + adaptedTimePrimitive (fun s α => D α (s,X n s α)) t ω = _
        rw [adaptedTimePrimitive_eq_integral _ ω hC t]
      rw [hEq]
      exact hW.add (timeIntegralPrimitive_continuous _ hInt)
  have hstep (n : ℕ) (t : Time) :
      X (n + 1) t ω = W t ω + ∫ r in (0 : ℝ)..(t : ℝ), D ω (r.toNNReal,X n r.toNNReal ω) := by
    change W t ω + adaptedTimePrimitive (fun s α => D α (s,X n s α)) t ω = _
    rw [adaptedTimePrimitive_eq_integral _ ω (hf.comp (continuous_id.prodMk (hxc n))) t,
      intervalIntegral.integral_of_le t.coe_nonneg]
  have huni (T : Time) :
      TendstoUniformlyOn (fun n t => X n t ω) (fun t => Y t ω) atTop (Iic T) := by
    obtain ⟨L,hL⟩ := hLip T
    obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hf.comp (continuous_id.prodMk (hxc 0))).continuousOn (s := Icc (0 : Time) T)
    have hM' (t : Time) (ht : t ≤ T) : ‖D ω (t,X 0 t ω)‖ ≤ M := hM t ⟨bot_le, ht⟩
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM' 0 bot_le)
    have hinc := additivePicard_increment (D ω) (fun n t => X n t ω) (fun t => W t ω)
      hf hxc rfl hstep T L hL M hM'
    apply additivePicard_uniform _ T (fun n => (M * T) * (L * (T : ℝ))^n / (n ! : ℝ))
    · simpa only [mul_div_assoc] using (Real.summable_pow_div_factorial (L * (T : ℝ))).mul_left (M * T)
    · intro n t ht
      refine (hinc n t ht).trans (div_le_div_of_nonneg_right ?_ (by positivity))
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left ht L.coe_nonneg) n)
        (mul_nonneg hM0 T.coe_nonneg)
  have hY : Continuous (fun t => Y t ω) := by
    rw [continuous_iff_continuousAt]
    intro t
    have hC := (huni (t + 1)).continuousOn
      (Eventually.of_forall (fun n => (hxc n).continuousOn)).frequently
    exact hC.continuousAt (Iic_mem_nhds (lt_add_of_pos_right _ zero_lt_one))
  refine ⟨hY, fun t => ?_⟩
  obtain ⟨L,hL⟩ := hLip t
  let f : ℕ → ℝ → ℝ := fun n r => D ω (r.toNNReal,X n r.toNNReal ω)
  let g : ℝ → ℝ := fun r => D ω (r.toNNReal,Y r.toNNReal ω)
  have hc (n : ℕ) : Continuous (f n) :=
    hf.comp (continuous_real_toNNReal.prodMk ((hxc n).comp continuous_real_toNNReal))
  have hg : Continuous g :=
    hf.comp (continuous_real_toNNReal.prodMk (hY.comp continuous_real_toNNReal))
  have hlim : Tendsto (fun n => ∫ r in (0 : ℝ)..(t : ℝ), f n r) atTop
      (𝓝 (∫ r in (0 : ℝ)..(t : ℝ), g r)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hden : 0 < (L : ℝ) * t + 1 := by positivity
    have htol : 0 < ε / ((L : ℝ) * t + 1) := div_pos hε hden
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (huni t) _ htol] with n hn
    rw [dist_eq_norm, ← intervalIntegral.integral_sub
      ((hc n).intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := (L : ℝ) * (ε / ((L : ℝ) * t + 1))) ?_).trans_lt ?_
    · intro r hr
      rw [uIoc_of_le t.coe_nonneg] at hr
      have hrt := Real.toNNReal_le_iff_le_coe.mpr hr.2
      have hs := (hL r.toNNReal hrt).dist_le_mul (X n r.toNNReal ω) (Y r.toNNReal ω)
      rw [dist_eq_norm, dist_eq_norm] at hs
      refine hs.trans (mul_le_mul_of_nonneg_left ?_ L.coe_nonneg)
      exact le_of_lt (by simpa only [dist_eq_norm, norm_sub_rev] using hn r.toNNReal hrt)
    · rw [sub_zero, abs_of_nonneg t.coe_nonneg]
      calc
        (L : ℝ) * (ε / ((L : ℝ) * t + 1)) * t =
            (ε / ((L : ℝ) * t + 1)) * ((L : ℝ) * t) := by ring
        _ < (ε / ((L : ℝ) * t + 1)) * ((L : ℝ) * t + 1) :=
          mul_lt_mul_of_pos_left (by linarith) htol
        _ = ε := div_mul_cancel₀ _ hden.ne'
  have htarget := (huni t).tendsto_at (mem_Iic.mpr le_rfl)
  have hsucc := htarget.comp (tendsto_add_atTop_nat 1)
  have hright := hlim.const_add (W t ω)
  exact tendsto_nhds_unique hsucc (hright.congr' (Eventually.of_forall (fun n => (hstep n t).symm)))


end
end InfiniteDyson
