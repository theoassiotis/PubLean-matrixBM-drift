module

public import InfiniteDyson.TsaiForcedGapCutoff
public import InfiniteDyson.TsaiForcedGapCutoffComparison
public import InfiniteDyson.TsaiForcedGapLog

/-! The positive scalar equation with nonnegative compression used in
Tsai, arXiv:1405.6692v3, Lemma 3.3 and (2.8b). -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology

namespace InfiniteDyson

noncomputable section

private theorem tsaiForced_regularized_mono
    {β a δ ε : ℝ} (hβ : 0 ≤ β) (hδ : 0 < δ) (hε : 0 < ε) (hεδ : ε ≤ δ)
    (W X Y : Time → ℝ) (C : Time × ℝ → ℝ)
    (hXc : Continuous X) (hYc : Continuous Y) (hCc : Continuous C)
    (hMono : ∀ t, Monotone (fun x => C (t,x)))
    (hX : ∀ t : Time, X t = a + W t +
      β * ∫ r in (0 : ℝ)..(t : ℝ), (max δ (X r.toNNReal))⁻¹ - C (r.toNNReal,X r.toNNReal))
    (hY : ∀ t : Time, Y t = a + W t +
      β * ∫ r in (0 : ℝ)..(t : ℝ), (max ε (Y r.toNNReal))⁻¹ - C (r.toNNReal,Y r.toNNReal)) :
    ∀ t, X t ≤ Y t := by
  intro T
  have hc (η : ℝ) (hη : 0 < η) (U : Time → ℝ) (hU : Continuous U) :
      Continuous (fun t => (max η (U t))⁻¹ - C (t,U t)) :=
    ((continuous_const.max hU).inv₀ (fun t => (hη.trans_le (le_max_left η (U t))).ne')).sub
      (hCc.comp (continuous_id.prodMk hU))
  refine tsai_same_driver_order_on_of_drift hβ (a := a) (b := a) le_rfl
    (W := W) ((hc δ hδ X hXc).continuousOn) ((hc ε hε Y hYc).continuousOn)
    (fun t _ => hX t) (fun t _ => hY t) ?_ T le_rfl
  intro t _ hlt
  exact sub_le_sub
    (inv_anti₀ (hε.trans_le (le_max_left ε (Y t))) (max_le_max hεδ hlt.le))
    (hMono t hlt.le)

private theorem tsaiForced_generator_lower {β L x C : ℝ}
    (hβ : 1 ≤ β) (hx : 0 < x) (hC : C ≤ L*x) :
    -(β*L) ≤ x⁻¹ * (β * (x⁻¹ - C)) - (x^2)⁻¹ := by
  have h1 : x⁻¹ * C ≤ L := by
    calc
      x⁻¹ * C ≤ x⁻¹ * (L*x) := mul_le_mul_of_nonneg_left hC (inv_nonneg.mpr hx.le)
      _ = L := by field_simp
  rw [← inv_pow]
  nlinarith [mul_nonneg (sub_nonneg.mpr hβ) (sq_nonneg x⁻¹),
    mul_le_mul_of_nonneg_left h1 (zero_le_one.trans hβ)]

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration Time m} {B : Particles Ω}

private theorem ae_tsaiForced_cutoff_exhaustion (hB : BrownianFamily P F B)
    (i : ℤ) (β : ℝ) (hβ : 1 ≤ β) (a : ℝ) (ha : 0 < a)
    (L : ℝ) (hL : 0 ≤ L) (C : Ω → Time × ℝ → ℝ)
    (hCc : ∀ᵐ ω ∂P, Continuous (C ω))
    (hCap : ∀ᵐ ω ∂P, ∀ (t : Time) (y : ℝ), 0 ≤ y →
      0 ≤ C ω (t,y) ∧ C ω (t,y) ≤ L*y)
    (δ : ℕ → ℝ) (hδ : ∀ n, 0 < δ n) (hδa : ∀ n, δ n ≤ a)
    (hδ0 : Tendsto δ atTop (𝓝 0))
    (X : ℕ → Time → Ω → ℝ) (hXa : ∀ n, StronglyAdapted F (X n))
    (hX : ∀ᵐ ω ∂P, ∀ n, Continuous (fun t => X n t ω) ∧ ∀ t,
      X n t ω = a + (B (i+1) t ω - B i t ω) +
        β * ∫ r in (0 : ℝ)..(t : ℝ), (max (δ n) (X n r.toNNReal ω))⁻¹ -
          C ω (r.toNNReal, X n r.toNNReal ω)) :
    ∀ᵐ ω ∂P, ∀ T : Time, ∃ n, ∀ t ≤ T, δ n < X n t ω := by
  obtain ⟨Q,_,hQ⟩ := exists_positive_bessel_gap hB β hβ i a ha
  have hQbound : ∀ᵐ ω ∂P, ∀ n t, X n t ω ≤ Q t ω := by
    filter_upwards [hQ,hX,hCap,hCc] with ω hq hx hc hcont
    intro n t
    have hcmp := tsai_forcedGap_cutoff_le_free_on (zero_le_one.trans hβ) (a:=a) (b:=a) le_rfl (hδ n)
      (T := t) (W := fun s => B (i+1) s ω - B i s ω)
      (X := fun s => X n s ω) (Q := fun s => Q s ω) (C := fun x s => C ω (s,x))
      (hx n).1.continuousOn hq.1.continuousOn (fun s _ => hq.2.1 s)
      (hcont.comp (continuous_id.prodMk (hx n).1)).continuousOn
      (fun s _ hs => (hc s _ hs.le).1)
      (fun s _ => (hx n).2 s) (fun s _ => (hq.2.2 s).2)
    exact hcmp t le_rfl
  have hprob (T : Time) (R : ℝ) (haR : a < R) (n : ℕ) :
      (Real.log R - Real.log (δ n)) * P.real
          {ω | (∃ t ≤ T, X n t ω ≤ δ n) ∧ ∀ t ≤ T, Q t ω < R} ≤
        Real.log R - Real.log a + (β*L)*T := by
    let D : Time → Ω → ℝ := fun t ω =>
      β * ((max (δ n) (X n t ω))⁻¹ - C ω (t, X n t ω))
    have hDc : ∀ᵐ ω ∂P, Continuous (fun t => D t ω) := by
      filter_upwards [hCc,hX] with ω hc hx
      exact (((continuous_const.max (hx n).1).inv₀ (fun t =>
        ((hδ n).trans_le (le_max_left _ (X n t ω))).ne')).sub
          (hc.comp (continuous_id.prodMk (hx n).1))).const_mul β
    have he : ∀ᵐ ω ∂P, ∀ t, X n t ω = a + (B (i+1) t ω - B i t ω) +
        ∫ r in (0 : ℝ)..(t : ℝ), D r.toNNReal ω :=
      hX.mono fun ω hx t => by simpa only [D, intervalIntegral.integral_const_mul] using (hx n).2 t
    have hD : ∀ᵐ ω ∂P, ∀ t ≤ T, δ n ≤ X n t ω → X n t ω ≤ R →
        -(β*L) ≤ (X n t ω)⁻¹ * D t ω - ((X n t ω)^2)⁻¹ := by
      filter_upwards [hCap] with ω hc
      intro t _ hmin _
      simp only [D, max_eq_right hmin]
      exact tsaiForced_generator_lower hβ ((hδ n).trans_le hmin) (hc t _ ((hδ n).le.trans hmin)).2
    have hlog := tsai_gap_lower_hit_log_bound hB i (δ n) a R (β*L) (hδ n)
      (hδa n) haR.le (mul_nonneg (zero_le_one.trans hβ) hL) (X n) D
      (hXa n) (hX.mono fun _ h => (h n).1) hDc he T hD
    have hmono : P.real {ω | (∃ t ≤ T, X n t ω ≤ δ n) ∧ ∀ t ≤ T, Q t ω < R} ≤
        P.real {ω | (∃ t ≤ T, X n t ω ≤ δ n) ∧ ∀ t ≤ T, X n t ω < R} := by
      apply ENNReal.toReal_mono (by finiteness)
      apply measure_mono_ae
      filter_upwards [hQbound] with ω hb
      intro h
      exact ⟨h.1, fun t ht => (hb n t).trans_lt (h.2 t ht)⟩
    exact (mul_le_mul_of_nonneg_left hmono
      (sub_nonneg.mpr (Real.strictMonoOn_log.monotoneOn (hδ n) (ha.trans haR) ((hδa n).trans haR.le)))).trans hlog
  have hT (T : Time) (R : ℝ) (haR : a < R) :
      ∀ᵐ ω ∂P, (∀ t ≤ T, Q t ω < R) → ∃ n, ∀ t ≤ T, δ n < X n t ω := by
    let E (n : ℕ) := {ω | (∃ t ≤ T, X n t ω ≤ δ n) ∧ ∀ t ≤ T, Q t ω < R}
    have hδ0' : Tendsto δ atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨hδ0, Eventually.of_forall hδ⟩
    have hlog := Real.tendsto_log_nhdsGT_zero.comp hδ0'
    have htop : Tendsto (fun n => Real.log R - Real.log (δ n)) atTop atTop := by
      apply tendsto_atTop.2
      intro b
      filter_upwards [tendsto_atBot.1 hlog (Real.log R - b)] with n hn
      change Real.log (δ n) ≤ _ at hn
      linarith
    have hpos (n : ℕ) : 0 < Real.log R - Real.log (δ n) :=
      sub_pos.mpr (Real.strictMonoOn_log (hδ n) (ha.trans haR) ((hδa n).trans_lt haR))
    have hlim : Tendsto (fun n => P.real (E n)) atTop (𝓝 0) :=
      probability_tendsto_zero_of_scaled_bound E _ hpos htop _ (hprob T R haR)
    let bad := {ω | ¬ ((∀ t ≤ T, Q t ω < R) → ∃ n, ∀ t ≤ T, δ n < X n t ω)}
    have hsub (n : ℕ) : bad ⊆ E n := by
      intro ω h
      classical
      have h' : ¬ ((∀ t ≤ T, Q t ω < R) → ∃ n, ∀ t ≤ T, δ n < X n t ω) := h
      push Not at h'
      exact ⟨h'.2 n,h'.1⟩
    have hz : P.real bad = 0 := le_antisymm
      (le_of_tendsto_of_tendsto' tendsto_const_nhds hlim
        (fun n => measureReal_mono (hsub n))) measureReal_nonneg
    exact ae_iff.mpr ((measureReal_eq_zero_iff (by finiteness)).mp hz)
  have hInt (k j : ℕ) := hT (k : Time) (a + ((j : ℝ) + 1))
    (by linarith [Nat.cast_nonneg (α := ℝ) j])
  filter_upwards [hQ, ae_all_iff.mpr (fun k : ℕ => ae_all_iff.mpr (hInt k))] with ω hq hon
  intro T
  obtain ⟨k,hk⟩ := exists_nat_ge T
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : Time) (k : Time)) hq.1.continuousOn
  obtain ⟨j,hj⟩ := exists_nat_gt M
  have hb (t : Time) (ht : t ≤ (k : Time)) : Q t ω < a + ((j : ℝ) + 1) := by
    have hq' := (le_abs_self (Q t ω)).trans
      (by simpa only [Real.norm_eq_abs] using hM t ⟨bot_le,ht⟩)
    linarith
  obtain ⟨n,hn⟩ := hon k j hb
  exact ⟨n,fun t ht => hn t (ht.trans hk)⟩

/-- The positive same-driver scalar gap solution when the compression
is bounded by one deterministic multiple of the gap. -/
theorem exists_tsai_forcedGap_of_linear_bound (hB : BrownianFamily P F B) (i : ℤ)
    (β : ℝ) (hβ : 1 ≤ β) (a : ℝ) (ha : 0 < a)
    (L : ℝ) (hL : 0 ≤ L) (C : Ω → Time × ℝ → ℝ)
    (hCa : ∀ Y : Time → Ω → ℝ, StronglyAdapted F Y →
      StronglyAdapted F (fun t ω => C ω (t,Y t ω)))
    (hCc : ∀ᵐ ω ∂P, Continuous (C ω))
    (hLip : ∀ᵐ ω ∂P, ∀ T : Time, ∃ K : ℝ≥0, ∀ t ≤ T,
      LipschitzWith K (fun x => C ω (t,x)))
    (hMono : ∀ᵐ ω ∂P, ∀ t, Monotone (fun x => C ω (t,x)))
    (hCap : ∀ᵐ ω ∂P, ∀ (t : Time) (y : ℝ), 0 ≤ y →
      0 ≤ C ω (t,y) ∧ C ω (t,y) ≤ L*y) :
    ∃ Y : Time → Ω → ℝ, StronglyAdapted F Y ∧
      ∀ᵐ ω ∂P, Continuous (fun t => Y t ω) ∧ (∀ t, 0 < Y t ω) ∧
        TsaiForcedGapEquation β a (fun t => B (i+1) t ω - B i t ω)
          (fun t => Y t ω) (fun y t => C ω (t,y)) := by
  classical
  let δ (n : ℕ) := a * besselApproxStart n
  obtain ⟨hbs,hbsanti,hbs0⟩ := besselApproxStart_properties
  have hδ (n : ℕ) : 0 < δ n := mul_pos ha (hbs n)
  have hδa (n : ℕ) : δ n ≤ a := by
    have h := mul_le_mul_of_nonneg_left (hbsanti (Nat.zero_le n)) ha.le
    simpa [δ, besselApproxStart] using h
  have hδanti : Antitone δ := fun n m h => mul_le_mul_of_nonneg_left (hbsanti h) ha.le
  have hδ0 : Tendsto δ atTop (𝓝 0) := by simpa only [mul_zero] using hbs0.const_mul a
  have hex (n : ℕ) := exists_tsai_forcedGap_cutoff hB i β a (δ n) (hδ n) C hCa hCc hLip
  choose X hXa hXe using hex
  have hX := ae_all_iff.mpr hXe
  have hEx := ae_tsaiForced_cutoff_exhaustion hB i β hβ a ha L hL C hCc hCap
    δ hδ hδa hδ0 X hXa hX
  let Y : Time → Ω → ℝ := fun t ω => limsup (fun n => X n t ω) atTop
  refine ⟨Y, fun t => (Measurable.limsup (fun n => (hXa n t).measurable)).stronglyMeasurable, ?_⟩
  filter_upwards [hEx,hX,hCc,hMono] with ω he hx hc hm
  let W : Time → ℝ := fun t => B (i+1) t ω - B i t ω
  have horder (n m : ℕ) (hnm : n ≤ m) : ∀ t, X n t ω ≤ X m t ω :=
    tsaiForced_regularized_mono (zero_le_one.trans hβ) (hδ n) (hδ m) (hδanti hnm)
      W _ _ (C ω) (hx n).1 (hx m).1 hc hm (hx n).2 (hx m).2
  have hprefix (T : Time) : ∃ n, (∀ t ≤ T, δ n < X n t ω) ∧
      ∀ t ≤ T, Y t ω = X n t ω := by
    obtain ⟨n,hn⟩ := he T
    refine ⟨n, hn, fun t ht => ?_⟩
    have hstable : ∀ᶠ m in atTop, X m t ω = X n t ω := by
      filter_upwards [eventually_ge_atTop n] with m hnm
      have hmpos (s : Time) (hs : s ≤ T) : δ m ≤ X m s ω :=
        ((hδanti hnm).trans (hn s hs).le).trans (horder n m hnm s)
      have hcompare := tsai_forcedGap_cutoff_eq_on_of_above_cutoffs
        (zero_le_one.trans hβ) (hδ m) (hδ n) (T := T) (W := W)
        (X := fun s => X m s ω) (Y := fun s => X n s ω) (C := fun y s => C ω (s,y))
        (hx m).1.continuousOn (hx n).1.continuousOn
        (hc.comp (continuous_id.prodMk (hx m).1)).continuousOn
        (hc.comp (continuous_id.prodMk (hx n).1)).continuousOn
        (fun s _ => (hm s).monotoneOn _) hmpos (fun s hs => (hn s hs).le)
        (fun s _ => (hx m).2 s) (fun s _ => (hx n).2 s)
      exact hcompare t ht
    exact (tendsto_const_nhds.congr' (hstable.mono (fun _ h => h.symm))).limsup_eq
  refine ⟨?_, fun t => ?_, fun t => ?_⟩
  · rw [continuous_iff_continuousAt]
    intro t
    obtain ⟨n,_,hn⟩ := hprefix (t+1)
    have hnear : Iic (t+1) ∈ 𝓝 t := Iic_mem_nhds (lt_add_of_pos_right t zero_lt_one)
    exact (hx n).1.continuousAt.congr (eventually_of_mem hnear fun s hs => (hn s hs).symm)
  · obtain ⟨n,hn,hY⟩ := hprefix t
    rw [hY t le_rfl]
    exact (hδ n).trans (hn t le_rfl)
  · obtain ⟨n,hn,hY⟩ := hprefix t
    dsimp only
    rw [hY t le_rfl, (hx n).2 t]
    congr 2
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le t.coe_nonneg] at hr
    have hrt := Real.toNNReal_le_iff_le_coe.mpr hr.2
    dsimp only
    rw [hY r.toNNReal hrt, max_eq_right (hn r.toNNReal hrt).le]


/-- Positive scalar solution for an adapted compression vanishing at zero,
monotone in the gap, and uniformly Lipschitz on each compact time interval
with path-dependent constants. The process is adapted to the given
filtration, and compact-prefix agreement removes the deterministic caps. -/
theorem exists_tsai_forcedGap (hB : BrownianFamily P F B) (i : ℤ)
    (β : ℝ) (hβ : 1 ≤ β) (a : ℝ) (ha : 0 < a)
    (C : Ω → Time × ℝ → ℝ)
    (hCa : ∀ Y : Time → Ω → ℝ, StronglyAdapted F Y →
      StronglyAdapted F (fun t ω => C ω (t,Y t ω)))
    (hCc : ∀ᵐ ω ∂P, Continuous (C ω))
    (hLip : ∀ᵐ ω ∂P, ∀ T : Time, ∃ K : ℝ≥0, ∀ t ≤ T,
      LipschitzWith K (fun x => C ω (t,x)))
    (hMono : ∀ᵐ ω ∂P, ∀ t, Monotone (fun x => C ω (t,x)))
    (hZero : ∀ᵐ ω ∂P, ∀ t, C ω (t,0) = 0) :
    ∃ Y : Time → Ω → ℝ, StronglyAdapted F Y ∧
      ∀ᵐ ω ∂P, Continuous (fun t => Y t ω) ∧ (∀ t, 0 < Y t ω) ∧
        TsaiForcedGapEquation β a (fun t => B (i+1) t ω - B i t ω)
          (fun t => Y t ω) (fun y t => C ω (t,y)) := by
  classical
  let D (n : ℕ) (ω : Ω) (p : Time × ℝ) :=
    min (C ω (p.1,max p.2 0)) ((n : ℝ) * max p.2 0)
  have hpospart (Y : Time → Ω → ℝ) (hY : StronglyAdapted F Y) :
      StronglyAdapted F (fun t ω => max (Y t ω) 0) :=
    fun t => ((hY t).measurable.max measurable_const).stronglyMeasurable
  have hDa (n : ℕ) (Y : Time → Ω → ℝ) (hY : StronglyAdapted F Y) :
      StronglyAdapted F (fun t ω => D n ω (t,Y t ω)) := fun t =>
    ((hCa _ (hpospart Y hY) t).measurable.min
      ((hpospart Y hY t).measurable.const_mul _)).stronglyMeasurable
  have hDc (n : ℕ) : ∀ᵐ ω ∂P, Continuous (D n ω) := by
    filter_upwards [hCc] with ω h
    exact (h.comp (continuous_fst.prodMk (continuous_snd.max continuous_const))).min
      ((continuous_snd.max continuous_const).const_mul _)
  have hDL (n : ℕ) : ∀ᵐ ω ∂P, ∀ T : Time, ∃ K : ℝ≥0, ∀ t ≤ T,
      LipschitzWith K (fun x => D n ω (t,x)) := by
    filter_upwards [hLip] with ω h
    intro T
    obtain ⟨K,hK⟩ := h T
    have hp : LipschitzWith 1 (fun x : ℝ => max x 0) := LipschitzWith.id.max_const 0
    have hscale : LipschitzWith (n : ℝ≥0) (fun x : ℝ => (n : ℝ)*x) := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
      rfl
    refine ⟨max (K*1) ((n : ℝ≥0)*1), fun t ht => ?_⟩
    exact ((hK t ht).comp hp).min (hscale.comp hp)
  have hDm (n : ℕ) : ∀ᵐ ω ∂P, ∀ t, Monotone (fun x => D n ω (t,x)) := by
    filter_upwards [hMono] with ω h
    intro t x y hxy
    exact min_le_min (h t (max_le_max_right 0 hxy))
      (mul_le_mul_of_nonneg_left (max_le_max_right 0 hxy) (Nat.cast_nonneg n))
  have hcap (n : ℕ) : ∀ᵐ ω ∂P, ∀ (t : Time) (y : ℝ), 0 ≤ y →
      0 ≤ D n ω (t,y) ∧ D n ω (t,y) ≤ (n : ℝ)*y := by
    filter_upwards [hMono,hZero] with ω hm hz
    intro t y hy
    simp only [D,max_eq_left hy]
    have hc : 0 ≤ C ω (t,y) := by rw [← hz t]; exact hm t hy
    exact ⟨le_min hc (mul_nonneg (Nat.cast_nonneg n) hy), min_le_right _ _⟩
  have hex (n : ℕ) := exists_tsai_forcedGap_of_linear_bound hB i β hβ a ha
    n (Nat.cast_nonneg n) (D n) (hDa n) (hDc n) (hDL n) (hDm n) (hcap n)
  choose X hXa hX using hex
  let Y : Time → Ω → ℝ := fun t ω => limsup (fun n => X n t ω) atTop
  refine ⟨Y, fun t => (Measurable.limsup (fun n => (hXa n t).measurable)).stronglyMeasurable, ?_⟩
  filter_upwards [ae_all_iff.mpr hX,hCc,hLip,hMono,hZero] with ω hx hc hl hm hz
  let W : Time → ℝ := fun t => B (i+1) t ω - B i t ω
  have hprefix (T : Time) : ∃ k, (∀ t ≤ T, Y t ω = X k t ω) ∧
      ∀ t ≤ T, X k t ω = a + W t + β * ∫ r in (0 : ℝ)..(t : ℝ),
        (X k r.toNNReal ω)⁻¹ - C ω (r.toNNReal,X k r.toNNReal ω) := by
    obtain ⟨K,hK⟩ := hl T
    obtain ⟨k,hk⟩ := exists_nat_ge K
    have heq (n : ℕ) (hn : k ≤ n) (t : Time) (ht : t ≤ T) (x : ℝ) (hx0 : 0 ≤ x) :
        D n ω (t,x) = C ω (t,x) := by
      have hb := (hK t ht).dist_le_mul x 0
      rw [Real.dist_eq, Real.dist_eq, hz t, sub_zero, sub_zero, abs_of_nonneg hx0] at hb
      have hkn : (K : ℝ) ≤ (n : ℝ) :=
        (show (K : ℝ) ≤ (k : ℝ) by exact_mod_cast hk).trans (by exact_mod_cast hn)
      have hc0 := (le_abs_self _).trans (hb.trans (mul_le_mul_of_nonneg_right hkn hx0))
      simp only [D,max_eq_left hx0, min_eq_left hc0]
    have hsol (n : ℕ) (hn : k ≤ n) (t : Time) (ht : t ≤ T) :
        X n t ω = a + W t + β * ∫ r in (0 : ℝ)..(t : ℝ),
          (X n r.toNNReal ω)⁻¹ - C ω (r.toNNReal, X n r.toNNReal ω) := by
      have h := (hx n).2.2 t
      change X n t ω = a + W t + β * ∫ r in (0 : ℝ)..(t : ℝ),
        (X n r.toNNReal ω)⁻¹ - D n ω (r.toNNReal, X n r.toNNReal ω) at h
      rw [h]
      congr 2
      apply intervalIntegral.integral_congr
      intro r hr
      rw [uIcc_of_le t.coe_nonneg] at hr
      dsimp only
      rw [heq n hn r.toNNReal ((Real.toNNReal_le_iff_le_coe.mpr hr.2).trans ht) _ ((hx n).2.1 _).le]
    have hle (n m : ℕ) (hn : k ≤ n) (hm' : k ≤ m) : ∀ t ≤ T, X n t ω ≤ X m t ω := by
      have hd (j : ℕ) : Continuous (fun t => (X j t ω)⁻¹ - C ω (t,X j t ω)) :=
        (((hx j).1.inv₀ fun t => ((hx j).2.1 t).ne')).sub
          (hc.comp (continuous_id.prodMk (hx j).1))
      apply tsai_same_driver_order_on_of_drift (zero_le_one.trans hβ) (a := a) (b := a) le_rfl
        (W := W) (hd n).continuousOn (hd m).continuousOn (hsol n hn) (hsol m hm')
      intro t _ hlt
      exact sub_le_sub (inv_anti₀ ((hx m).2.1 t) hlt.le) (hm t hlt.le)
    refine ⟨k,fun t ht => ?_, hsol k le_rfl⟩
    have hstable : ∀ᶠ n in atTop, X k t ω = X n t ω :=
      (eventually_ge_atTop k).mono fun n hn =>
        le_antisymm (hle k n le_rfl hn t ht) (hle n k hn le_rfl t ht)
    exact (tendsto_const_nhds.congr' hstable).limsup_eq
  refine ⟨?_,fun t => ?_,fun t => ?_⟩
  · rw [continuous_iff_continuousAt]
    intro t
    obtain ⟨k,hk,_⟩ := hprefix (t+1)
    have hnear : Iic (t+1) ∈ 𝓝 t := Iic_mem_nhds (lt_add_of_pos_right t zero_lt_one)
    exact (hx k).1.continuousAt.congr (eventually_of_mem hnear fun s hs => (hk s hs).symm)
  · obtain ⟨k,hk,_⟩ := hprefix t
    rw [hk t le_rfl]
    exact (hx k).2.1 t
  · obtain ⟨k,hk,hs⟩ := hprefix t
    change Y t ω = a + W t + β * ∫ r in (0 : ℝ)..(t : ℝ),
      (Y r.toNNReal ω)⁻¹ - C ω (r.toNNReal,Y r.toNNReal ω)
    rw [hk t le_rfl, hs t le_rfl]
    congr 2
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le t.coe_nonneg] at hr
    dsimp only
    rw [hk r.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hr.2)]


end
end InfiniteDyson
