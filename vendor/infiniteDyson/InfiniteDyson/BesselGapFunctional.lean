module

public import InfiniteDyson.BesselGapConstruction
public import InfiniteDyson.BesselGapComparison
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-! Dependence of the zero-start reciprocal equation on its driving path.
The accumulator difference cannot leave the noise-error strip; this gives
a compact-prefix 2-Lipschitz estimate and a common Borel path functional.
The proof uses only the checked a.e. positivity of reciprocal-integrable paths. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal Topology

namespace InfiniteDyson

noncomputable section

/-- A continuous path cannot cross a barrier if every interval lying above
that barrier has nonpositive net increment. This integral version needs no
pointwise differentiability assumption at exceptional times. -/
theorem continuous_upper_barrier_of_interval_decrease
    (D : ℝ → ℝ) (hDc : Continuous D) (M T : ℝ) (_hT : 0 ≤ T) (hzero : D 0 ≤ M)
    (hdec : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T →
      (∀ r ∈ Ioc s t, M < D r) → D t ≤ D s) :
    ∀ t ∈ Icc (0 : ℝ) T, D t ≤ M := by
  intro t ht
  by_contra hbad
  have hgt : M < D t := lt_of_not_ge hbad
  let S := Icc (0 : ℝ) t ∩ {r | D r = M}
  have hS : IsCompact S := isCompact_Icc.inter_right (isClosed_eq hDc continuous_const)
  have hne : S.Nonempty := by
    obtain ⟨r, hr, he⟩ := intermediate_value_Icc ht.1 hDc.continuousOn
      (show M ∈ Icc (D 0) (D t) from ⟨hzero, hgt.le⟩)
    exact ⟨r, hr, he⟩
  obtain ⟨s, hs, hmax⟩ := hS.exists_isMaxOn hne continuous_id.continuousOn
  have hDs : D s = M := hs.2
  have habove : ∀ r ∈ Ioc s t, M < D r := by
    intro r hr
    by_contra hn
    have hr0 : 0 ≤ r := hs.1.1.trans hr.1.le
    obtain ⟨u, hu, he⟩ := intermediate_value_Icc hr.2 hDc.continuousOn
      (show M ∈ Icc (D r) (D t) from ⟨le_of_not_gt hn, hgt.le⟩)
    have hus : u ≤ s := hmax ⟨⟨hr0.trans hu.1, hu.2⟩, he⟩
    exact not_lt_of_ge hus (hr.1.trans_le hu.1)
  have hh := hdec s t hs.1.1 hs.1.2 ht.2 habove
  exact not_lt_of_ge (hDs ▸ hh) hgt

/-- The difference of reciprocal-drift accumulators stays below the
supremum error of the two noise paths. A.e. positivity suffices for the
integral sign, including the zero-start endpoint. -/
theorem NonnegativeReciprocalPath.accumulator_sub_le
    {β : ℝ} {G H Q R : Time → ℝ}
    (hQ : NonnegativeReciprocalPath β G Q) (hR : NonnegativeReciprocalPath β H R)
    (hβ : 0 ≤ β) (hGc : Continuous G) (hHc : Continuous H)
    (T : Time) (M : ℝ) (hM : 0 ≤ M)
    (hnoise : ∀ t ≤ T, |G t - H t| ≤ M) :
    ∀ t ≤ T, (Q t - G t) - (R t - H t) ≤ M := by
  let D := fun r : ℝ => (Q r.toNNReal - G r.toNNReal) - (R r.toNNReal - H r.toNNReal)
  let f := fun r : ℝ => (Q r.toNNReal)⁻¹ - (R r.toNNReal)⁻¹
  have hDc : Continuous D := ((hQ.1.sub hGc).sub (hR.1.sub hHc)).comp continuous_real_toNNReal
  have hiQ (r : ℝ) (hr : 0 ≤ r) : IntervalIntegrable (fun u : ℝ => (Q u.toNNReal)⁻¹) volume 0 r := by
    convert! (hQ.2.2.2 r.toNNReal).1 using 1
    rw [Real.coe_toNNReal r hr]
  have hiR (r : ℝ) (hr : 0 ≤ r) : IntervalIntegrable (fun u : ℝ => (R u.toNNReal)⁻¹) volume 0 r := by
    convert! (hR.2.2.2 r.toNNReal).1 using 1
    rw [Real.coe_toNNReal r hr]
  have hfi (r : ℝ) (hr : 0 ≤ r) : IntervalIntegrable f volume 0 r := (hiQ r hr).sub (hiR r hr)
  have hDint (r : ℝ) (hr : 0 ≤ r) : D r = β * ∫ u in (0 : ℝ)..r, f u := by
    have hq := (hQ.2.2.2 r.toNNReal).2.1
    have hr' := (hR.2.2.2 r.toNNReal).2.1
    rw [Real.coe_toNNReal r hr] at hq hr'
    dsimp only [D, f]
    rw [intervalIntegral.integral_sub (hiQ r hr) (hiR r hr)]
    linarith
  have hbar := continuous_upper_barrier_of_interval_decrease D hDc M (T : ℝ) T.coe_nonneg
    (by rw [hDint 0 le_rfl]; simpa using hM) ?_
  · intro t ht
    have hh := hbar (t : ℝ) ⟨t.coe_nonneg, ht⟩
    simpa only [D, Real.toNNReal_coe] using hh
  · intro s t hs hst htT habove
    have ht : 0 ≤ t := hs.trans hst
    have hsubset : Ioc s t ⊆ Ioc (0 : ℝ) (T : ℝ) :=
      fun r hr => ⟨hs.trans_lt hr.1, hr.2.trans htT⟩
    have hpR : ∀ᵐ r ∂volume.restrict (Ioc s t), 0 < R r.toNNReal :=
      ae_restrict_of_ae_restrict_of_subset hsubset (hR.2.2.2 T).2.2
    have hsign : ∀ᵐ r ∂volume.restrict (Ioc s t), f r ≤ 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hpR] with r hr hRp
      have hr0 : 0 ≤ r := hs.trans hr.1.le
      have hrT : r.toNNReal ≤ T := by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal r hr0]
        exact hr.2.trans htT
      have hn := (abs_le.mp (hnoise r.toNNReal hrT)).1
      have hd := habove r hr
      have hRQ : R r.toNNReal ≤ Q r.toNNReal := by dsimp only [D] at hd; linarith
      exact sub_nonpos.mpr (inv_anti₀ hRp hRQ)
    have hnonpos : (∫ r in s..t, f r) ≤ 0 := by
      rw [intervalIntegral.integral_of_le hst]
      exact integral_nonpos_of_ae hsign
    have hcancel : D t - D s = β * ∫ r in s..t, f r := by
      rw [hDint t ht, hDint s hs, ← mul_sub,
        intervalIntegral.integral_interval_sub_left (hfi t ht) (hfi s hs)]
    have hb := mul_nonpos_of_nonneg_of_nonpos hβ hnonpos
    linarith

/-- Compact-prefix 2-Lipschitz dependence of the actual zero-start
reciprocal equation on its noise path. No strict positivity premise is needed. -/
theorem NonnegativeReciprocalPath.noise_stability
    {β : ℝ} {G H Q R : Time → ℝ}
    (hQ : NonnegativeReciprocalPath β G Q) (hR : NonnegativeReciprocalPath β H R)
    (hβ : 0 ≤ β) (hGc : Continuous G) (hHc : Continuous H)
    (T : Time) (M : ℝ) (hM : 0 ≤ M)
    (hnoise : ∀ t ≤ T, |G t - H t| ≤ M) :
    ∀ t ≤ T, |Q t - R t| ≤ 2 * M := by
  have hu := hQ.accumulator_sub_le hR hβ hGc hHc T M hM hnoise
  have hl := hR.accumulator_sub_le hQ hβ hHc hGc T M hM
    (fun t ht => by simpa only [abs_sub_comm] using hnoise t ht)
  intro t ht
  have hn := abs_le.mp (hnoise t ht)
  exact abs_le.mpr ⟨by linarith [hl t ht], by linarith [hu t ht]⟩

/-- Restriction of a continuous driver to a fixed compact time prefix. -/
def besselNoisePrefix (G : Time → ℝ) (hG : Continuous G) (T : Time) :
    C(Icc (0 : Time) T, ℝ) :=
  ⟨fun t => G t, hG.comp continuous_subtype_val⟩

/-- The supremum in Lemma 8.17 is stable under a uniform perturbation of
its noise, with the same constant as the pathwise equation. -/
theorem NonnegativeReciprocalPath.prefixSup_noise_stability
    {β : ℝ} {G H Q R : Time → ℝ}
    (hQ : NonnegativeReciprocalPath β G Q) (hR : NonnegativeReciprocalPath β H R)
    (hβ : 0 ≤ β) (hGc : Continuous G) (hHc : Continuous H)
    (T : Time) (M : ℝ) (hM : 0 ≤ M)
    (hnoise : ∀ t ≤ T, |G t - H t| ≤ M) :
    |besselPrefixSup Q 0 T - besselPrefixSup R 0 T| ≤ 2 * M := by
  have hp := hQ.noise_stability hR hβ hGc hHc T M hM hnoise
  have hne : (Icc (0 : Time) T).Nonempty := nonempty_Icc.mpr zero_le
  have hbQ : BddAbove (Q '' Icc (0 : Time) T) := isCompact_Icc.bddAbove_image hQ.1.continuousOn
  have hbR : BddAbove (R '' Icc (0 : Time) T) := isCompact_Icc.bddAbove_image hR.1.continuousOn
  have hu : besselPrefixSup Q 0 T ≤ besselPrefixSup R 0 T + 2 * M := by
    apply csSup_le (hne.image Q)
    rintro y ⟨t, ht, rfl⟩
    have hh := (abs_le.mp (hp t ht.2)).2
    have hl : R t ≤ besselPrefixSup R 0 T := le_csSup hbR ⟨t, ht, rfl⟩
    linarith
  have hl : besselPrefixSup R 0 T ≤ besselPrefixSup Q 0 T + 2 * M := by
    apply csSup_le (hne.image R)
    rintro y ⟨t, ht, rfl⟩
    have hh := (abs_le.mp (hp t ht.2)).1
    have hl : Q t ≤ besselPrefixSup Q 0 T := le_csSup hbQ ⟨t, ht, rfl⟩
    linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- A single continuous Borel functional of the compact noise path gives
the actual Bessel supremum in Lemma 8.17. It is defined by a real-valued
McShane extension from the set of drivers admitting the checked reciprocal
path equation. Its value on every such driver is forced by path stability;
no measurable solution graph or choice depending on the particle label is
needed. -/
theorem exists_bessel_prefix_functional (β : ℝ) (hβ : 0 ≤ β) (T : Time) :
    ∃ f : C(Icc (0 : Time) T, ℝ) → ℝ,
      LipschitzWith 2 f ∧ Measurable f ∧
      ∀ (G Q : Time → ℝ) (hG : Continuous G),
        NonnegativeReciprocalPath β G Q →
        f (besselNoisePrefix G hG T) = besselPrefixSup Q 0 T := by
  classical
  let A : C(Icc (0 : Time) T, ℝ) → ℝ → Prop := fun w r =>
    ∃ (G Q : Time → ℝ) (hG : Continuous G),
      NonnegativeReciprocalPath β G Q ∧ besselNoisePrefix G hG T = w ∧
        besselPrefixSup Q 0 T = r
  let S : Set C(Icc (0 : Time) T, ℝ) := {w | ∃ r, A w r}
  let v : C(Icc (0 : Time) T, ℝ) → ℝ := fun w =>
    if hw : w ∈ S then Classical.choose hw else 0
  have hv (w) (hw : w ∈ S) : A w (v w) := by
    simpa only [v, dite_eq_left hw] using Classical.choose_spec hw
  have hstable {w u : C(Icc (0 : Time) T, ℝ)} {r s : ℝ}
      (hr : A w r) (hs : A u s) : |r - s| ≤ 2 * dist w u := by
    obtain ⟨G, Q, hG, hQ, hw, hr⟩ := hr
    obtain ⟨H, R, hH, hR, hu, hs⟩ := hs
    rw [← hr, ← hs]
    apply hQ.prefixSup_noise_stability hR hβ hG hH T (dist w u) dist_nonneg
    intro t ht
    have hd := ContinuousMap.dist_apply_le_dist (f := w) (g := u) ⟨t, zero_le, ht⟩
    have he : |G t - H t| = dist (w ⟨t, zero_le, ht⟩) (u ⟨t, zero_le, ht⟩) := by
      rw [← hw, ← hu]
      rfl
    exact he.trans_le hd
  have hvl : LipschitzOnWith 2 v S := by
    apply LipschitzOnWith.of_dist_le_mul
    intro w hw u hu
    simpa only [Real.dist_eq, NNReal.coe_ofNat] using hstable (hv w hw) (hv u hu)
  obtain ⟨f, hf, heq⟩ := hvl.extend_real
  refine ⟨f, hf, hf.continuous.measurable, ?_⟩
  intro G Q hG hQ
  let w := besselNoisePrefix G hG T
  have hA : A w (besselPrefixSup Q 0 T) := ⟨G, Q, hG, hQ, rfl, rfl⟩
  have hw : w ∈ S := ⟨_, hA⟩
  have hz := hstable (hv w hw) hA
  have hvEq : v w = besselPrefixSup Q 0 T := by
    have hz0 : |v w - besselPrefixSup Q 0 T| ≤ 0 := by simpa only [dist_self, mul_zero] using! hz
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hz0 (abs_nonneg _)))
  exact (heq hw).symm.trans hvEq

end
end InfiniteDyson
