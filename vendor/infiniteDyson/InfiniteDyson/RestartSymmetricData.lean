module

public import InfiniteDyson.SymmetricNaturalData
public import InfiniteDyson.ConfigurationSimple
public import InfiniteDyson.RelaxationEmpiricalMeasure
public import Mathlib.Data.Finset.Sort
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics





@[expose] public section

set_option autoImplicit false

open Filter Set MeasureTheory
open scoped Topology ENNReal NNReal BigOperators

namespace InfiniteDyson
noncomputable section

/-- Reflection symmetry survives restriction to any reflection-invariant Borel set. -/
theorem Configuration.symmetric_restrict (ξ : Configuration)
    (hξ : ξ.mass.map (fun x : ℝ => -x) = ξ.mass) {A : Set ℝ}
    (hA : MeasurableSet A) (hInv : (fun x : ℝ => -x) ⁻¹' A = A) :
    (ξ.restrict A hA).mass.map (fun x : ℝ => -x) = (ξ.restrict A hA).mass := by
  change (ξ.mass.restrict A).map (fun x : ℝ => -x) = ξ.mass.restrict A
  rw [← hInv, ← Measure.restrict_map measurable_neg hA, hξ, hInv]

theorem Configuration.symmetric_restrict_abs_le (ξ : Configuration)
    (hξ : ξ.mass.map (fun x : ℝ => -x) = ξ.mass) (L : ℝ) :
    (ξ.restrict {x : ℝ | |x| ≤ L} (measurableSet_le continuous_abs.measurable measurable_const)).mass.map
      (fun x : ℝ => -x) =
    (ξ.restrict {x : ℝ | |x| ≤ L} (measurableSet_le continuous_abs.measurable measurable_const)).mass := by
  apply ξ.symmetric_restrict hξ
  ext x
  simp

theorem reciprocalPartial_restrict_abs_le_eq_zero (ξ : Configuration)
    (hξ : ξ.mass.map (fun x : ℝ => -x) = ξ.mass) (L b : ℝ) (R : ℕ) :
    reciprocalPartial (ξ.restrict {x : ℝ | |x| ≤ L}
      (measurableSet_le continuous_abs.measurable measurable_const)) b R = 0 :=
  reciprocalPartial_eq_zero_of_symmetric _ (ξ.symmetric_restrict_abs_le hξ L) b R

/-- Removing particles cannot increase the reciprocal-square tail. -/
theorem squareTail_restrict_le (ξ : Configuration) {A : Set ℝ} (hA : MeasurableSet A) (b : ℝ) :
    squareTail (ξ.restrict A hA) b ≤ squareTail ξ b := by
  exact lintegral_mono' (Measure.restrict_mono (Subset.rfl) Measure.restrict_le_self) le_rfl

/-- The elementary packing estimate on the real line, including an empty interval. -/
theorem finset_card_le_one_add_length_div_spacing (X : Finset ℝ) {a b d : ℝ}
    (hd : 0 < d) (hX : ∀ x ∈ X, a ≤ x ∧ x ≤ b)
    (hsep : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → d ≤ |x - y|) (hab : a ≤ b) :
    (X.card : ℝ) ≤ 1 + (b - a) / d := by
  let f : Fin X.card ↪o ℝ := X.orderEmbOfFin rfl
  have hposition : ∀ n (hn : n < X.card), a + (n : ℝ) * d ≤ f ⟨n, hn⟩ := by
    intro n
    induction n with
    | zero =>
      intro hn
      simpa using (hX _ (X.orderEmbOfFin_mem rfl ⟨0, hn⟩)).1
    | succ n ih =>
      intro hn
      have hn' : n < X.card := Nat.lt_of_succ_lt hn
      have hlt : f ⟨n, hn'⟩ < f ⟨n + 1, hn⟩ := f.strictMono (by simp)
      have hs := hsep _ (X.orderEmbOfFin_mem rfl ⟨n, hn'⟩)
        _ (X.orderEmbOfFin_mem rfl ⟨n + 1, hn⟩) (ne_of_lt hlt)
      rw [abs_of_nonpos (sub_nonpos.mpr hlt.le)] at hs
      have hp := ih hn'
      push_cast
      linarith
  by_cases hcard : X.card = 0
  · rw [hcard, Nat.cast_zero]
    positivity
  · have hn : X.card - 1 < X.card := Nat.sub_lt (Nat.pos_of_ne_zero hcard) zero_lt_one
    have hp := hposition _ hn
    have hu := (hX _ (X.orderEmbOfFin_mem rfl ⟨X.card - 1, hn⟩)).2
    have hcast : ((X.card - 1 : ℕ) : ℝ) = (X.card : ℝ) - 1 := by
      rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hcard), Nat.cast_one]
    rw [hcast] at hp
    have hbound : (X.card : ℝ) - 1 ≤ (b - a) / d := (le_div_iff₀ hd).mpr (by
      change a + ((X.card : ℝ) - 1) * d ≤ f ⟨X.card - 1, hn⟩ at hp
      change f ⟨X.card - 1, hn⟩ ≤ b at hu
      linarith)
    linarith

/-- Uniform spacing bounds actual configuration mass on every finite interval. -/
theorem Configuration.mass_Icc_le_of_spacing (ξ : Configuration) (hSimple : ξ.Simple)
    {d : ℝ} (hd : 0 < d)
    (hsep : ∀ x y, ξ.HasAtom x → ξ.HasAtom y → x ≠ y → d ≤ |x - y|)
    {a b : ℝ} (hab : a ≤ b) :
    (ξ.mass (Icc a b)).toReal ≤ 1 + (b - a) / d := by
  let η := ξ.restrict (Icc a b) measurableSet_Icc
  obtain ⟨X, hX, hOne, hRep⟩ := η.exists_finset_sum_dirac_of_inside measurableSet_Icc
    (ξ.restrict_inside measurableSet_Icc) (ξ.restrict_fibre measurableSet_Icc (Metric.isBounded_Icc _ _)).2
    (Configuration.restrict_simple hSimple measurableSet_Icc)
  have hAtom (x : ℝ) (hx : x ∈ X) : ξ.HasAtom x := by
    have hle : η.mass {x} ≤ ξ.mass {x} := Measure.restrict_apply_le _ _
    rw [hOne x hx] at hle
    exact zero_lt_one.trans_le hle
  have hm : ξ.mass (Icc a b) = (X.card : ℝ≥0∞) := by
    have he := congrArg (fun μ : Measure ℝ => μ (Icc a b)) hRep
    change ξ.mass.restrict (Icc a b) (Icc a b) = _ at he
    rw [Measure.restrict_apply_self, Measure.finsetSum_apply] at he
    calc
      ξ.mass (Icc a b) = ∑ x ∈ X, Measure.dirac x (Icc a b) := he
      _ = ∑ _x ∈ X, (1 : ℝ≥0∞) := Finset.sum_congr rfl fun x hx =>
        Measure.dirac_apply_of_mem (hX hx)
      _ = _ := by simp
  rw [hm, ENNReal.toReal_natCast]
  exact finset_card_le_one_add_length_div_spacing X hd (fun x hx => hX hx)
    (fun x hx y hy hxy => hsep x y (hAtom x hx) (hAtom y hy) hxy) hab

theorem SymmetricSpaced.mass_Icc_le {ξ : Configuration} (h : SymmetricSpaced ξ) :
    ∃ d : ℝ, 0 < d ∧ ∀ a b : ℝ, a ≤ b →
      (ξ.mass (Icc a b)).toReal ≤ 1 + (b - a) / d := by
  obtain ⟨d, hd, hsep⟩ := h.2.2
  exact ⟨d, hd, fun a b hab => ξ.mass_Icc_le_of_spacing h.1 hd hsep hab⟩


/-- A radial count-growth bound of exponent below two controls the actual
reciprocal-square tail. This uses only the existing dyadic integral estimate. -/
theorem squareTail_le_of_radial_count_growth (ξ : Configuration) {q C : ℝ}
    (hq : q < 2) (hC : 0 < C)
    (hcount : ∀ r : ℝ, 1 ≤ r → (ξ.mass (Icc (-r) r)).toReal ≤ C * r ^ q)
    {b : ℝ} (hb : 1 ≤ b) :
    squareTail ξ b ≤ ENNReal.ofReal
      (((C * (2 : ℝ) ^ q) / (1 - (2 : ℝ) ^ (q - 2 : ℝ))) * b ^ (q - 2 : ℝ)) := by
  let A : Set ℝ := {x | 1 ≤ |x|}
  have hA : MeasurableSet A := measurableSet_le measurable_const continuous_abs.measurable
  let μ : Measure ℝ := (ξ.mass.restrict A).map abs
  have hμ (r : ℝ) (hr : 0 < r) : μ (Ioc 0 r) ≤ ENNReal.ofReal (C * r ^ q) := by
    rw [show μ = (ξ.mass.restrict A).map abs from rfl,
      Measure.map_apply continuous_abs.measurable measurableSet_Ioc,
      Measure.restrict_apply (continuous_abs.measurable measurableSet_Ioc)]
    by_cases hr1 : 1 ≤ r
    · have hsub : abs ⁻¹' Ioc (0 : ℝ) r ∩ A ⊆ Icc (-r) r := by
        intro x hx
        exact abs_le.mp hx.1.2
      obtain ⟨n, hn⟩ := ξ.naturalMass (Icc (-r) r) measurableSet_Icc (Metric.isBounded_Icc _ _)
      apply (measure_mono hsub).trans
      rw [← ENNReal.ofReal_toReal (show ξ.mass (Icc (-r) r) ≠ ⊤ by simp [hn])]
      exact ENNReal.ofReal_le_ofReal (hcount r hr1)
    · have he : abs ⁻¹' Ioc (0 : ℝ) r ∩ A = ∅ := by
        ext x
        simp only [mem_inter_iff, mem_preimage, mem_Ioc, A, mem_ofPred_eq, mem_empty_iff_false,
          iff_false, not_and]
        intro hx
        exact not_le.mpr ((lt_of_not_ge hr1).trans_le' hx.2)
      rw [he, measure_empty]
      exact bot_le
  have hb0 : 0 < b := zero_lt_one.trans_le hb
  have htail := lintegral_inverseSquare_tail_le_of_power_count μ hq hC hμ hb0
  apply le_trans ?_ htail
  rw [← lintegral_indicator measurableSet_Ici,
    lintegral_map ((measurable_inv.pow_const 2).ennreal_ofReal.indicator measurableSet_Ici)
      continuous_abs.measurable]
  change squareTail ξ b ≤ ∫⁻ x in A,
    (Ici b).indicator (fun u : ℝ => ENNReal.ofReal (u⁻¹ ^ 2)) |x| ∂ξ.mass
  rw [← lintegral_indicator hA]
  unfold squareTail
  rw [← lintegral_indicator (measurableSet_lt measurable_const continuous_abs.measurable)]
  apply lintegral_mono
  intro x
  by_cases hx : b < |x|
  · have hx' : x ∈ {a : ℝ | b < |a|} := hx
    have hxA : x ∈ A := hb.trans hx.le
    have hxb : |x| ∈ Ici b := hx.le
    simp only [Set.indicator_of_mem hx', Set.indicator_of_mem hxA, Set.indicator_of_mem hxb]
    simp [inv_pow, sq_abs]
  · have hx' : x ∉ {a : ℝ | b < |a|} := hx
    rw [Set.indicator_of_notMem hx']
    exact bot_le

/-- In particular the tail is finite, without an extra tail-integrability premise. -/
theorem squareTail_lt_top_of_radial_count_growth (ξ : Configuration) {q C : ℝ}
    (hq : q < 2) (hC : 0 < C)
    (hcount : ∀ r : ℝ, 1 ≤ r → (ξ.mass (Icc (-r) r)).toReal ≤ C * r ^ q)
    {b : ℝ} (hb : 1 ≤ b) : squareTail ξ b < ⊤ :=
  (squareTail_le_of_radial_count_growth ξ hq hC hcount hb).trans_lt ENNReal.ofReal_lt_top

/-- Uniformly spaced symmetric data have a finite reciprocal-square tail. -/
theorem SymmetricSpaced.squareTail_lt_top_of_one_le {ξ : Configuration} (h : SymmetricSpaced ξ)
    {b : ℝ} (hb : 1 ≤ b) : squareTail ξ b < ⊤ := by
  obtain ⟨d, hd, hmass⟩ := h.mass_Icc_le
  let C : ℝ := 1 + 2 / d
  have hC : 0 < C := by dsimp [C]; positivity
  apply squareTail_lt_top_of_radial_count_growth ξ (q := 1) (C := C) (by norm_num) hC _ hb
  intro r hr
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  have hbound := hmass (-r) r (by linarith)
  rw [Real.rpow_one]
  dsimp [C]
  have he : (r - -r) / d = (2 / d) * r := by ring
  rw [he] at hbound
  nlinarith

/-- The upper local-count assumption (1.6), at center zero, supplies the radial
subquadratic growth needed for the restart reciprocal-square statistic. -/
theorem SymmetricLocalCounts.squareTail_lt_top_of_one_le {ξ : Configuration} (h : SymmetricLocalCounts ξ)
    {b : ℝ} (hb : 1 ≤ b) : squareTail ξ b < ⊤ := by
  obtain ⟨ε, a, q, C, c, D, U, ha, hξ, hq, hq2, hC, hc, hD, hU, hupper, hlower⟩ := h
  apply squareTail_lt_top_of_radial_count_growth ξ hq2 (mul_pos (by norm_num : (0 : ℝ) < 3) hC) _ hb
  intro r hr
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hbound := hupper 0 r le_rfl hr0
  simp only [zero_sub, zero_add, add_zero] at hbound
  have hone : Real.rpow (1 : ℝ) (q - 1) = 1 := Real.one_rpow _
  rw [hone, mul_one] at hbound
  have hrq : r ≤ r ^ q := by
    simpa using (Real.rpow_le_rpow_of_exponent_le hr hq.le : r ^ (1 : ℝ) ≤ r ^ q)
  have h1q : 1 ≤ r ^ q := Real.one_le_rpow hr (zero_lt_one.trans hq).le
  change (ξ.mass (Icc (-r) r)).toReal ≤ C * (1 + r + r ^ q) at hbound
  have hC1 := mul_le_mul_of_nonneg_left h1q hC.le
  have hCr := mul_le_mul_of_nonneg_left hrq hC.le
  nlinarith only [hbound, hC1, hCr]


/-- Local finiteness makes the square-tail condition independent of the positive cutoff. -/
theorem squareTail_lt_top_of_squareTail_one (ξ : Configuration) (h1 : squareTail ξ 1 < ⊤)
    {b : ℝ} (hb : 0 < b) : squareTail ξ b < ⊤ := by
  let A : Set ℝ := {x | b < |x| ∧ |x| ≤ 1}
  have hA : MeasurableSet A :=
    (measurableSet_lt measurable_const continuous_abs.measurable).inter
      (measurableSet_le continuous_abs.measurable measurable_const)
  have hAb : Bornology.IsBounded A := (Metric.isBounded_Icc (-1 : ℝ) 1).subset
    (fun x hx => abs_le.mp hx.2)
  obtain ⟨n, hn⟩ := ξ.naturalMass A hA hAb
  have hcompact : (∫⁻ x in A, ENNReal.ofReal (x ^ 2)⁻¹ ∂ξ.mass) < ⊤ := by
    apply setLIntegral_lt_top_of_le_nnreal (by simp [hn])
    let B : ℝ≥0 := ⟨b⁻¹ ^ 2, sq_nonneg _⟩
    refine ⟨B, ?_⟩
    intro x hx
    have hB : (B : ℝ≥0∞) = ENNReal.ofReal (b⁻¹ ^ 2) :=
      (show ENNReal.ofReal (B : ℝ) = (B : ℝ≥0∞) from ENNReal.ofReal_coe_nnreal).symm
    rw [hB]
    apply ENNReal.ofReal_le_ofReal
    have hi : |x|⁻¹ ≤ b⁻¹ := (inv_le_inv₀ (hb.trans hx.1) hb).mpr hx.1.le
    have hsq := pow_le_pow_left₀ (inv_nonneg.mpr (abs_nonneg x)) hi 2
    simpa only [inv_pow, sq_abs] using hsq
  have hsub : {x : ℝ | b < |x|} ⊆ A ∪ {x : ℝ | 1 < |x|} := by
    intro x hx
    by_cases hle : |x| ≤ 1
    · exact Or.inl ⟨hx, hle⟩
    · exact Or.inr (lt_of_not_ge hle)
  exact (lintegral_mono_set hsub).trans_lt
    ((lintegral_union_le _ _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨hcompact, h1⟩))

theorem SymmetricSpaced.squareTail_lt_top {ξ : Configuration} (h : SymmetricSpaced ξ)
    {b : ℝ} (hb : 0 < b) : squareTail ξ b < ⊤ :=
  squareTail_lt_top_of_squareTail_one ξ (h.squareTail_lt_top_of_one_le le_rfl) hb

theorem SymmetricLocalCounts.squareTail_lt_top {ξ : Configuration} (h : SymmetricLocalCounts ξ)
    {b : ℝ} (hb : 0 < b) : squareTail ξ b < ⊤ :=
  squareTail_lt_top_of_squareTail_one ξ (h.squareTail_lt_top_of_one_le le_rfl) hb

/-- The deterministic tail bound vanishes at infinity. -/
theorem squareTail_tendsto_zero_of_radial_count_growth (ξ : Configuration) {q C : ℝ}
    (hq : q < 2) (hC : 0 < C)
    (hcount : ∀ r : ℝ, 1 ≤ r → (ξ.mass (Icc (-r) r)).toReal ≤ C * r ^ q) :
    Tendsto (squareTail ξ) atTop (𝓝 0) := by
  have hr : Tendsto (fun b : ℝ => b ^ (q - 2 : ℝ)) atTop (𝓝 0) := by
    have he : q - 2 = -(2 - q) := by ring
    rw [he]
    exact tendsto_rpow_neg_atTop (sub_pos.mpr hq)
  let D : ℝ := (C * (2 : ℝ) ^ q) / (1 - (2 : ℝ) ^ (q - 2 : ℝ))
  have hlim : Tendsto (fun b : ℝ => ENNReal.ofReal (D * b ^ (q - 2 : ℝ))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (hr.const_mul D)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => bot_le)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with b hb
  exact squareTail_le_of_radial_count_growth ξ hq hC hcount hb

/-- Symmetric finite spatial cutoffs share one vanishing reciprocal-square bound. -/
theorem squareTail_restrictions_uniformly_small_of_radial_count_growth (ξ : Configuration)
    {q C : ℝ} (hq : q < 2) (hC : 0 < C)
    (hcount : ∀ r : ℝ, 1 ≤ r → (ξ.mass (Icc (-r) r)).toReal ≤ C * r ^ q)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∀ᶠ b : ℝ in atTop, ∀ A : Set ℝ, ∀ hA : MeasurableSet A,
      squareTail (ξ.restrict A hA) b < ε := by
  filter_upwards [(squareTail_tendsto_zero_of_radial_count_growth ξ hq hC hcount).eventually
    (gt_mem_nhds hε)] with b hb
  exact fun A hA => (squareTail_restrict_le ξ hA b).trans_lt hb


/-- Finite square tail of an actual symmetric row gives square summability of
its labelled positive roots; no summability hypothesis is silently added. -/
theorem summable_inv_square_of_symmetricRootMeasure {ξ : Configuration} {ε : Bool}
    {a : ℕ → ℝ} (ha : PositiveRootSequence a) (hξ : ξ.mass = symmetricRootMeasure ε a)
    {b : ℝ} (hb1 : b < a 1) (hfinite : squareTail ξ b < ⊤) :
    Summable (fun j : ℕ => (a (j + 1))⁻¹ ^ 2) := by
  have hroot (j : ℕ) : squareTailWeight b (a (j + 1)) =
      ENNReal.ofReal ((a (j + 1))⁻¹ ^ 2) := by
    have ha1 : a 1 ≤ a (j + 1) := ha.2.1.monotoneOn (by simp) (by simp) (by omega)
    have hab : b < |a (j + 1)| := by
      rw [abs_of_pos (ha.1 _ (Nat.succ_pos j))]
      exact hb1.trans_le ha1
    have hm : a (j + 1) ∈ {y : ℝ | b < |y|} := hab
    simp only [squareTailWeight, Set.indicator_of_mem hm, inv_pow]
  have hdom : (∑' j : ℕ, ENNReal.ofReal ((a (j + 1))⁻¹ ^ 2)) ≤ squareTail ξ b := by
    rw [squareTail_eq_lintegral_weight, hξ, symmetricRootMeasure, lintegral_add_measure,
      lintegral_sum_measure]
    apply le_trans ?_ (le_add_of_nonneg_left bot_le)
    apply ENNReal.tsum_le_tsum
    intro j
    rw [lintegral_add_measure, lintegral_dirac, lintegral_dirac, hroot]
    exact le_add_of_nonneg_right bot_le
  have hs := ENNReal.summable_toReal (ne_of_lt (hdom.trans_lt hfinite))
  simpa only [ENNReal.toReal_ofReal (sq_nonneg _)] using hs

/-- A symmetric row with finite square tail has the exact natural parameter
with zero linear and excess quadratic data. -/
theorem exists_symmetric_naturalData_of_squareTail {ξ : Configuration} {ε : Bool}
    {a : ℕ → ℝ} (ha : PositiveRootSequence a) (hξ : ξ.mass = symmetricRootMeasure ε a)
    (hfinite : squareTail ξ (a 1 / 2) < ⊤) :
    ∃ v : ExtendedInitial (a 1 / 2), NaturalData ξ v ∧ v.gamma1 = 0 ∧ v.gamma2 = 0 := by
  let b := a 1 / 2
  have ha1 := ha.1 1 le_rfl
  have hb : 0 < b := half_pos ha1
  have hb1 : b < a 1 := half_lt_self ha1
  have hs := summable_inv_square_of_symmetricRootMeasure ha hξ hb1 hfinite
  let v := symmetricNaturalParameter ha hs ε hb hb1
  have hv : v.rootMeasure = ξ.mass :=
    (symmetricNaturalParameter_rootMeasure ha hs ε hb hb1).trans hξ.symm
  have hConfig : v.rootConfiguration = ξ := Configuration.ext_mass (v.rootConfiguration_mass.trans hv)
  have hSym : ξ.mass.map (fun x : ℝ => -x) = ξ.mass := by
    rw [hξ, symmetricRootMeasure_map_neg]
  have hGamma : v.gamma2 = 0 := symmetricNaturalParameter_gamma2 ha hs ε hb hb1
  refine ⟨v, ⟨?_, hfinite, ⟨hv, rfl, hGamma⟩, ?_⟩, rfl, hGamma⟩
  · rw [← hConfig]
    exact v.rootConfiguration_cutoff hb
  · change Tendsto (reciprocalPartial ξ b) atTop (𝓝 (0 : ℝ))
    exact (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)).congr
      (fun R => (reciprocalPartial_eq_zero_of_symmetric ξ hSym b R).symm)

/-- Dense symmetric local-count data belong to the actual natural restart state
space, with the reciprocal integrability and principal value proved internally. -/
theorem SymmetricLocalCounts.naturalConfiguration {ξ : Configuration}
    (h : SymmetricLocalCounts ξ) : NaturalConfiguration ξ := by
  have htails : ∀ {b : ℝ}, 0 < b → squareTail ξ b < ⊤ := fun hb => h.squareTail_lt_top hb
  obtain ⟨ε, a, q, C, c, D, U, ha, hξ, _⟩ := h
  obtain ⟨v, hv, _, _⟩ := exists_symmetric_naturalData_of_squareTail ha hξ
    (htails (half_pos (ha.1 1 le_rfl)))
  exact ⟨a 1 / 2, v, hv⟩


/-- Symmetric finite spatial cutoffs preserve the exact original spacing constant. -/
theorem SymmetricSpaced.restrict {ξ : Configuration} (h : SymmetricSpaced ξ)
    {A : Set ℝ} (hA : MeasurableSet A) (hInv : (fun x : ℝ => -x) ⁻¹' A = A) :
    SymmetricSpaced (ξ.restrict A hA) := by
  obtain ⟨hSimple, hSym, d, hd, hsep⟩ := h
  refine ⟨Configuration.restrict_simple hSimple hA, ξ.symmetric_restrict hSym hA hInv, d, hd, ?_⟩
  intro x y hx hy hxy
  apply hsep x y _ _ hxy
  · exact hx.trans_le (Measure.restrict_apply_le _ _)
  · exact hy.trans_le (Measure.restrict_apply_le _ _)

/-- Exact reciprocal-square statistic for a closed spatial truncation. -/
theorem squareTail_restrict_abs_le (ξ : Configuration) (L b : ℝ) :
    squareTail (ξ.restrict {x : ℝ | |x| ≤ L}
      (measurableSet_le continuous_abs.measurable measurable_const)) b =
      ∫⁻ x in {x : ℝ | b < |x| ∧ |x| ≤ L}, ENNReal.ofReal (x ^ 2)⁻¹ ∂ξ.mass := by
  unfold squareTail Configuration.restrict
  rw [Measure.restrict_restrict (measurableSet_lt measurable_const continuous_abs.measurable)]
  rfl

/-- The square statistics of finite spatial cutoffs increase to the full statistic,
exactly the monotone statement used in Lemma 6.2. No integrability is needed. -/
theorem squareTail_spatialCutoffs_iSup (ξ : Configuration) (b : ℝ) :
    (⨆ N : ℕ, squareTail (ξ.restrict {x : ℝ | |x| ≤ (N : ℝ)}
      (measurableSet_le continuous_abs.measurable measurable_const)) b) = squareTail ξ b := by
  let W (N : ℕ) : Set ℝ := {x | b < |x| ∧ |x| ≤ (N : ℝ)}
  have hmono : Monotone W := by
    intro n m hnm x hx
    exact ⟨hx.1, hx.2.trans (Nat.cast_le.mpr hnm)⟩
  have hUnion : (⋃ N, W N) = {x : ℝ | b < |x|} := by
    ext x
    constructor
    · intro hx
      obtain ⟨N, hN⟩ := mem_iUnion.mp hx
      exact hN.1
    · intro hx
      obtain ⟨N, hN⟩ := exists_nat_gt |x|
      exact mem_iUnion.mpr ⟨N, hx, hN.le⟩
  simp_rw [squareTail_restrict_abs_le]
  rw [← setLIntegral_iUnion_of_directed (μ := ξ.mass)
    (fun x : ℝ => ENNReal.ofReal (x ^ 2)⁻¹) hmono.directed_le, hUnion]
  rfl

theorem squareTail_spatialCutoffs_tendsto (ξ : Configuration) (b : ℝ) :
    Tendsto (fun N : ℕ => squareTail (ξ.restrict {x : ℝ | |x| ≤ (N : ℝ)}
      (measurableSet_le continuous_abs.measurable measurable_const)) b)
      atTop (𝓝 (squareTail ξ b)) := by
  rw [← squareTail_spatialCutoffs_iSup ξ b]
  apply tendsto_atTop_iSup
  intro n m hnm
  simp_rw [squareTail_restrict_abs_le]
  exact lintegral_mono_set (fun x hx => ⟨hx.1, hx.2.trans (Nat.cast_le.mpr hnm)⟩)

end
end InfiniteDyson
