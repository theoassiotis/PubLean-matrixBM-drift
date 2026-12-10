module

public import InfiniteDyson.RestartReciprocalDiscrepancy
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.HasLaw

/-! The stochastic truncation step in Assiotis–Li v1, Lemma 6.17,
lines 2071–2081. A coupling and convergence of its compact truncations
are inputs. The probability estimates are transported along actual laws;
no Skorokhod representation or concentration theorem is postulated. -/

@[expose] public section
open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal

namespace InfiniteDyson
noncomputable section

/-- Compact approximation plus uniform small errors implies convergence in
probability. `none` denotes the limiting random variable. -/
theorem tendstoInMeasure_of_uniform_truncation
    {Ω E R : Type*} [MeasurableSpace Ω] [PseudoMetricSpace E]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (X : Option ℕ → Ω → E) (cap : R → Option ℕ → Ω → E)
    (hcap : ∀ r, TendstoInMeasure μ (fun n => cap r (some n)) atTop (cap r none))
    (htail : ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ → ∃ r, ∀ j,
      μ.real {ω | ε ≤ dist (X j ω) (cap r j ω)} ≤ δ) :
    TendstoInMeasure μ (fun n => X (some n)) atTop (X none) := by
  rw [tendstoInMeasure_iff_measureReal_dist]
  intro ε hε
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    exact Eventually.of_forall fun n => ha.trans_le measureReal_nonneg
  · intro δ hδ
    obtain ⟨r, hr⟩ := htail (ε/3) (by linarith) (δ/4) (by linarith)
    have hm := (tendstoInMeasure_iff_measureReal_dist.mp (hcap r)) (ε/3) (by linarith)
    filter_upwards [hm.eventually (gt_mem_nhds (show (0:ℝ) < δ/4 by linarith))] with n hn
    have hs : {ω | ε ≤ dist (X (some n) ω) (X none ω)} ⊆
        ({ω | ε/3 ≤ dist (X (some n) ω) (cap r (some n) ω)} ∪
         {ω | ε/3 ≤ dist (cap r (some n) ω) (cap r none ω)}) ∪
         {ω | ε/3 ≤ dist (X none ω) (cap r none ω)} := by
      intro ω hω
      change ε ≤ dist (X (some n) ω) (X none ω) at hω
      by_contra hh
      simp only [mem_union, mem_ofPred_eq, not_or, not_le] at hh
      have hd := (dist_triangle (X (some n) ω) (cap r (some n) ω) (X none ω)).trans
        (add_le_add le_rfl (dist_triangle (cap r (some n) ω) (cap r none ω) (X none ω)))
      rw [dist_comm (cap r none ω) (X none ω)] at hd
      linarith [hh.1.1, hh.1.2, hh.2]
    have hb := (measureReal_mono (μ := μ) hs).trans
      ((measureReal_union_le (μ := μ) _ _).trans
        (add_le_add (measureReal_union_le (μ := μ) _ _) le_rfl))
    have h₁ := hr (some n)
    have h₂ := hr none
    linarith

/-- Two statistics converging in probability admit one common almost-sure
subsequence, the extraction used before Lemma 6.16 in the proof of 6.17. -/
theorem exists_common_subsequence_tendsto_ae
    {Ω E F : Type*} [MeasurableSpace Ω] [PseudoEMetricSpace E] [PseudoEMetricSpace F]
    (μ : Measure Ω) {f : ℕ → Ω → E} {g : Ω → E}
    {p : ℕ → Ω → F} {q : Ω → F}
    (hf : TendstoInMeasure μ f atTop g) (hp : TendstoInMeasure μ p atTop q) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ ω ∂μ,
      Tendsto (fun n => f (ns n) ω) atTop (𝓝 (g ω)) ∧
      Tendsto (fun n => p (ns n) ω) atTop (𝓝 (q ω)) := by
  obtain ⟨a, ha, hfa⟩ := hf.exists_seq_tendsto_ae
  obtain ⟨b, hb, hpb⟩ := (hp.comp ha.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨a ∘ b, ha.comp hb, ?_⟩
  filter_upwards [hfa, hpb] with ω hω hpω
  exact ⟨hω.comp hb.tendsto_atTop, hpω⟩

/-- The reciprocal-square mass between two cutoffs, represented as the
nonnegative difference of the two actual square tails. -/
def restartSquareTruncation (ξ : Configuration) (b L : ℝ) : ℝ :=
  (squareTail ξ b - squareTail ξ L).toReal

theorem restart_squareTail_antitone (ξ : Configuration) : Antitone (squareTail ξ) := by
  intro b L hbL
  exact lintegral_mono_set (fun x hx => hbL.trans_lt hx)

/-- This truncation is exactly the integral on the compact annulus from the
source, provided the full square mass is finite. -/
theorem restartSquareTruncation_eq_annulus (ξ : Configuration) {b L : ℝ}
    (hbL : b ≤ L) (hfin : squareTail ξ b ≠ ⊤) :
    restartSquareTruncation ξ b L =
      (∫⁻ x in {x : ℝ | b < |x| ∧ |x| ≤ L}, ENNReal.ofReal (x^2)⁻¹ ∂ξ.mass).toReal := by
  have hs : {x : ℝ | b < |x|} =
      {x : ℝ | b < |x| ∧ |x| ≤ L} ∪ {x : ℝ | L < |x|} := by
    ext x
    simp only [mem_union, mem_ofPred_eq]
    constructor
    · intro hx
      by_cases h : |x| ≤ L
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr (lt_of_not_ge h)
    · rintro (h | h)
      · exact h.1
      · exact hbL.trans_lt h
  have hd : Disjoint {x : ℝ | b < |x| ∧ |x| ≤ L} {x : ℝ | L < |x|} := by
    rw [disjoint_left]
    intro x hx hy
    exact not_lt_of_ge hx.2 hy
  have he : squareTail ξ b =
      (∫⁻ x in {x : ℝ | b < |x| ∧ |x| ≤ L}, ENNReal.ofReal (x^2)⁻¹ ∂ξ.mass) +
      squareTail ξ L := by
    unfold squareTail
    rw [hs, lintegral_union (measurableSet_lt measurable_const continuous_abs.measurable) hd]
  have ht : squareTail ξ L ≠ ⊤ := ne_top_of_le_ne_top hfin (restart_squareTail_antitone ξ hbL)
  unfold restartSquareTruncation
  rw [he, add_comm _ (squareTail ξ L), ENNReal.add_sub_cancel_left ht]

theorem dist_restartSquareTruncation (ξ : Configuration) {b L : ℝ}
    (hbL : b ≤ L) (hfin : squareTail ξ b ≠ ⊤) :
    dist (squareTail ξ b).toReal (restartSquareTruncation ξ b L) =
      (squareTail ξ L).toReal := by
  rw [restartSquareTruncation,
    ENNReal.toReal_sub_of_le (restart_squareTail_antitone ξ hbL) hfin, Real.dist_eq]
  have : (squareTail ξ b).toReal -
      ((squareTail ξ b).toReal - (squareTail ξ L).toReal) = (squareTail ξ L).toReal := by ring
  rw [this, abs_of_nonneg ENNReal.toReal_nonneg]

/-- Lemma 6.15 transported to arbitrary copies with the specified actual
configuration laws. The cutoff and bound are uniform in all copies,
including the limiting one. -/
theorem uniform_coupled_squareTail_small
    {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {S : Set ℝ} (P : ι → ConfigurationLaw) (K : ι → CorrelationKernel)
    (h : ∀ i, Determinantal S (P i) (K i)) {t : ℝ} (ht : t ∈ S)
    {α C : ℝ} (hα : 0 ≤ α) (hα1 : α < 1) (hC : 0 < C)
    (hρ : ∀ i x, (K i t x t x).re ≤ C * (1 + |x| ^ α))
    (Z : ι → Ω → ℝ → Configuration) (hZ : ∀ i, HasLaw (Z i) (P i) μ) :
    ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ → ∀ᶠ L : ℝ in atTop, ∀ i,
      μ.real {ω | ε ≤ (squareTail (Z i ω t) L).toReal} ≤ δ := by
  let κ : ℝ := (1-α)/2
  have hκ : 0 < κ := by dsimp [κ]; linarith
  have hκα : κ < 1-α := by dsimp [κ]; linarith
  obtain ⟨hr, hprob⟩ := uniform_squareTail_bad_probabilities_small
    P K h ht hα hα1 hC hρ hκ hκα
  intro ε hε δ hδ
  filter_upwards [hr.eventually (gt_mem_nhds hε), hprob δ hδ] with L hL hp
  intro i
  have hs : {ω | ε ≤ (squareTail (Z i ω t) L).toReal} ⊆
      {ω | ENNReal.ofReal (L^(-κ)) ≤ squareTail (Z i ω t) L} := by
    intro ω hω
    exact (ENNReal.ofReal_le_ofReal (hL.le.trans hω)).trans ENNReal.ofReal_toReal_le
  have hm : MeasurableSet {x : ℝ → Configuration |
      ENNReal.ofReal (L^(-κ)) ≤ squareTail (x t) L} :=
    measurableSet_le measurable_const ((measurable_squareTail L).comp (measurable_pi_apply t))
  have hb : μ {ω | ENNReal.ofReal (L^(-κ)) ≤ squareTail (Z i ω t) L} ≤ ENNReal.ofReal δ := by
    rw [(hZ i).measure_eq hm]
    exact hp i
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono hs).trans hb)).trans_eq
    (ENNReal.toReal_ofReal hδ.le)


theorem measurable_restartSquareTruncation (b L : ℝ) :
    Measurable (fun ξ : Configuration => restartSquareTruncation ξ b L) := by
  exact ((measurable_squareTail b).sub (measurable_squareTail L)).ennreal_toReal

/-- The square-statistic convergence-in-probability step of Lemma 6.17.
Only convergence of compact annuli is supplied by the coupling. All tail
and finiteness inputs follow from the original uniform density bound (6.2). -/
theorem tendstoInMeasure_coupled_squareTail
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {S : Set ℝ} (P : Option ℕ → ConfigurationLaw) (K : Option ℕ → CorrelationKernel)
    (h : ∀ i, Determinantal S (P i) (K i)) {t : ℝ} (ht : t ∈ S)
    {α C b : ℝ} (hα : 0 ≤ α) (hα1 : α < 1) (hC : 0 < C) (hb : 0 < b)
    (hρ : ∀ i x, (K i t x t x).re ≤ C * (1 + |x| ^ α))
    (Z : Option ℕ → Ω → ℝ → Configuration) (hZ : ∀ i, HasLaw (Z i) (P i) μ)
    (hcap : ∀ L : ℝ, max 1 b ≤ L → TendstoInMeasure μ
      (fun n ω => restartSquareTruncation (Z (some n) ω t) b L) atTop
      (fun ω => restartSquareTruncation (Z none ω t) b L)) :
    TendstoInMeasure μ (fun n ω => (squareTail (Z (some n) ω t) b).toReal) atTop
      (fun ω => (squareTail (Z none ω t) b).toReal) := by
  apply tendstoInMeasure_of_uniform_truncation μ
    (fun j ω => (squareTail (Z j ω t) b).toReal)
    (fun L : {L : ℝ // max 1 b ≤ L} =>
      fun j ω => restartSquareTruncation (Z j ω t) b L)
  · exact fun L => hcap L L.property
  · intro ε hε δ hδ
    have hp := uniform_coupled_squareTail_small μ P K h ht hα hα1 hC hρ Z hZ ε hε δ hδ
    obtain ⟨L, hL, hprob⟩ := (eventually_ge_atTop (max 1 b) |>.and hp).exists
    refine ⟨⟨L, hL⟩, fun j => ?_⟩
    have hbase : ∀ᵐ x ∂P j, squareTail (x t) b < ⊤ :=
      ((h j).ae_squareTail_finite ht hα hα1 hC (hρ j)).mono (fun x hx => hx b hb)
    have hm : MeasurableSet {x : ℝ → Configuration | squareTail (x t) b < ⊤} :=
      measurableSet_lt ((measurable_squareTail b).comp (measurable_pi_apply t)) measurable_const
    have hf : ∀ᵐ ω ∂μ, squareTail (Z j ω t) b < ⊤ := (hZ j).ae_iff (measurableSet_setOfPred.1 hm) |>.mpr hbase
    have he : {ω | ε ≤ dist (squareTail (Z j ω t) b).toReal
        (restartSquareTruncation (Z j ω t) b L)} =ᵐ[μ]
        {ω | ε ≤ (squareTail (Z j ω t) L).toReal} := by
      filter_upwards [hf] with ω hω
      simp only [dist_restartSquareTruncation (Z j ω t)
        ((le_max_right 1 b).trans hL) hω.ne]
    rw [measureReal_congr he]
    exact hprob j

/-- The same result with precisely the almost-sure compact-annulus
convergence supplied after a Skorokhod coupling in the source. -/
theorem tendstoInMeasure_coupled_squareTail_of_ae
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {S : Set ℝ} (P : Option ℕ → ConfigurationLaw) (K : Option ℕ → CorrelationKernel)
    (h : ∀ i, Determinantal S (P i) (K i)) {t : ℝ} (ht : t ∈ S)
    {α C b : ℝ} (hα : 0 ≤ α) (hα1 : α < 1) (hC : 0 < C) (hb : 0 < b)
    (hρ : ∀ i x, (K i t x t x).re ≤ C * (1 + |x| ^ α))
    (Z : Option ℕ → Ω → ℝ → Configuration) (hZ : ∀ i, HasLaw (Z i) (P i) μ)
    (hcap : ∀ L : ℝ, max 1 b ≤ L → ∀ᵐ ω ∂μ,
      Tendsto (fun n => restartSquareTruncation (Z (some n) ω t) b L) atTop
        (𝓝 (restartSquareTruncation (Z none ω t) b L))) :
    TendstoInMeasure μ (fun n ω => (squareTail (Z (some n) ω t) b).toReal) atTop
      (fun ω => (squareTail (Z none ω t) b).toReal) := by
  apply tendstoInMeasure_coupled_squareTail μ P K h ht hα hα1 hC hb hρ Z hZ
  intro L hL
  apply tendstoInMeasure_of_tendsto_ae _ (hcap L hL)
  intro n
  exact (((measurable_restartSquareTruncation b L).comp (measurable_pi_apply t)).comp_aemeasurable
    (hZ (some n)).aemeasurable).aestronglyMeasurable


/-- Local finiteness makes the actual reciprocal statistic integrable on
its bounded annulus. No principal-value existence is needed. -/
theorem integrableOn_reciprocalPartial_annulus (ξ : Configuration) {b : ℝ}
    (hb : 0 < b) (L : ℕ) :
    IntegrableOn (fun x : ℝ => x⁻¹) {x : ℝ | b < |x| ∧ |x| ≤ L} ξ.mass := by
  let A : Set ℝ := {x : ℝ | b < |x| ∧ |x| ≤ L}
  let : IsLocallyFiniteMeasure ξ.mass := ξ.locallyFinite
  have hA : MeasurableSet A :=
    (measurableSet_lt measurable_const continuous_abs.measurable).inter
      (measurableSet_le continuous_abs.measurable measurable_const)
  let : IsFiniteMeasure (ξ.mass.restrict A) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono (show A ⊆ Icc (-(L:ℝ)) L from
      fun x hx => abs_le.mp hx.2)).trans_lt measure_Icc_lt_top⟩
  apply Integrable.of_bound measurable_inv.aestronglyMeasurable b⁻¹
  filter_upwards [ae_restrict_mem hA] with x hx
  rw [norm_inv, Real.norm_eq_abs]
  exact (inv_le_inv₀ (hb.trans hx.1) hb).mpr hx.1.le

/-- The compact principal-value truncations used in Lemma 6.17 are Borel
statistics of the actual configuration mass. -/
theorem measurable_reciprocalPartial {b : ℝ} (hb : 0 < b) (L : ℕ) :
    Measurable (fun ξ : Configuration => reciprocalPartial ξ b L) := by
  let A : Set ℝ := {x : ℝ | b < |x| ∧ |x| ≤ L}
  have hA : MeasurableSet A :=
    (measurableSet_lt measurable_const continuous_abs.measurable).inter
      (measurableSet_le continuous_abs.measurable measurable_const)
  let f : ℝ → ℝ := A.indicator (fun x => x⁻¹)
  have hf : Measurable f := measurable_inv.indicator hA
  have hi (ξ : Configuration) : Integrable f ξ.mass :=
    (integrableOn_reciprocalPartial_annulus ξ hb L).integrable_indicator hA
  have he (ξ : Configuration) : reciprocalPartial ξ b L = ∫ x, f x ∂ξ.mass := by
    exact (integral_indicator hA).symm
  simp_rw [he, integral_eq_lintegral_pos_part_sub_lintegral_neg_part (hi _)]
  exact ((Measure.measurable_lintegral hf.ennreal_ofReal).comp
    measurable_configuration_mass).ennreal_toReal.sub
      ((Measure.measurable_lintegral hf.neg.ennreal_ofReal).comp
        measurable_configuration_mass).ennreal_toReal

/-- A total Borel representative for the principal value. Its defining
limit is only asserted where the sequence actually converges. -/
def restartPrincipalValue (ξ : Configuration) (b : ℝ) : ℝ :=
  limUnder atTop (reciprocalPartial ξ b)

theorem measurable_restartPrincipalValue {b : ℝ} (hb : 0 < b) :
    Measurable (fun ξ : Configuration => restartPrincipalValue ξ b) := by
  exact (StronglyMeasurable.limUnder
    (fun N => (measurable_reciprocalPartial hb N).stronglyMeasurable)).measurable

/-- Exact finite-cutoff decomposition, with the same half-open radial
annuli as the source. -/
theorem reciprocalPartial_add_annulus (ξ : Configuration) {b : ℝ} (hb : 0 < b)
    {L N : ℕ} (hbL : b ≤ L) (hLN : L ≤ N) :
    reciprocalPartial ξ b N = reciprocalPartial ξ b L + reciprocalPartial ξ (L:ℝ) N := by
  let A : Set ℝ := {x : ℝ | b < |x| ∧ |x| ≤ L}
  let B : Set ℝ := {x : ℝ | (L:ℝ) < |x| ∧ |x| ≤ N}
  have hB : MeasurableSet B :=
    (measurableSet_lt measurable_const continuous_abs.measurable).inter
      (measurableSet_le continuous_abs.measurable measurable_const)
  have hs : {x : ℝ | b < |x| ∧ |x| ≤ N} = A ∪ B := by
    ext x
    simp only [A, B, mem_union, mem_ofPred_eq]
    constructor
    · rintro ⟨hbx, hxN⟩
      by_cases hxL : |x| ≤ L
      · exact Or.inl ⟨hbx, hxL⟩
      · exact Or.inr ⟨lt_of_not_ge hxL, hxN⟩
    · rintro (hx | hx)
      · exact ⟨hx.1, hx.2.trans (by exact_mod_cast hLN)⟩
      · exact ⟨hbL.trans_lt hx.1, hx.2⟩
  have hd : Disjoint A B := by
    rw [disjoint_left]
    exact fun x hx hy => not_lt_of_ge hx.2 hy.1
  exact (congrArg (fun D : Set ℝ => ∫ x in D, x⁻¹ ∂ξ.mass) hs).trans
    (setIntegral_union hd hB (integrableOn_reciprocalPartial_annulus ξ hb L)
      (integrableOn_reciprocalPartial_annulus ξ (hb.trans_le hbL) N))

/-- A genuine tail principal value determines the full principal value and
its exact truncation error. -/
theorem restartPrincipalValue_sub_partial_of_tail_limit (ξ : Configuration)
    {b p : ℝ} (hb : 0 < b) {L : ℕ} (hbL : b ≤ L)
    (hp : Tendsto (reciprocalPartial ξ (L:ℝ)) atTop (𝓝 p)) :
    Tendsto (reciprocalPartial ξ b) atTop (𝓝 (restartPrincipalValue ξ b)) ∧
      restartPrincipalValue ξ b - reciprocalPartial ξ b L = p := by
  have hfull : Tendsto (reciprocalPartial ξ b) atTop (𝓝 (reciprocalPartial ξ b L + p)) := by
    apply Tendsto.congr' _ (tendsto_const_nhds.add hp)
    filter_upwards [eventually_ge_atTop L] with N hN
    exact (reciprocalPartial_add_annulus ξ hb hbL hN).symm
  have he : restartPrincipalValue ξ b = reciprocalPartial ξ b L + p := hfull.limUnder_eq
  exact ⟨he ▸ hfull, by rw [he]; ring⟩

/-- The two actual one-sided count discrepancies used by Lemmas 6.13–6.14. -/
def RestartCountDiscrepancies (ξ : Configuration) (density : ℝ → ℝ)
    (δ A L : ℝ) : Prop :=
  (∀ r ≥ L, |(ξ.mass (Ioc 0 r)).toReal - (∫ x in (0:ℝ)..r, density x)| ≤ A*r^δ) ∧
  (∀ r ≥ L, |(ξ.mass (Ico (-r) 0)).toReal - (∫ x in (-r)..(0:ℝ), density x)| ≤ A*r^δ)

/-- Transport measurable high-probability count events from the original
laws to arbitrary coupled copies. The potentially uncountable definition
of the good discrepancy set need not itself be shown measurable: the
supplied measurable events are contained in it. -/
theorem coupled_count_control_of_hasLaw
    {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (P : ι → ConfigurationLaw) (Z : ι → Ω → ℝ → Configuration)
    (hZ : ∀ j, HasLaw (Z j) (P j) μ) (t : ℝ)
    (density : ι → ℝ → ℝ) (δ : ℝ)
    (hcount : ∀ η : ℝ, 0 < η → ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ L : ℝ in atTop,
      ∀ j, ∃ E : Set (ℝ → Configuration), MeasurableSet E ∧
        (∀ x ∈ E, RestartCountDiscrepancies (x t) (density j) δ A L) ∧
        (P j).real Eᶜ ≤ η) :
    ∀ η : ℝ, 0 < η → ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ L : ℝ in atTop, ∀ j,
      μ.real {ω | ¬RestartCountDiscrepancies (Z j ω t) (density j) δ A L} ≤ η := by
  intro η hη
  obtain ⟨A, hA, hE⟩ := hcount η hη
  refine ⟨A, hA, ?_⟩
  filter_upwards [hE] with L hL
  intro j
  obtain ⟨E, hm, hgood, hbad⟩ := hL j
  have hs : {ω | ¬RestartCountDiscrepancies (Z j ω t) (density j) δ A L} ⊆
      {ω | Z j ω ∈ Eᶜ} := by
    intro ω hω
    exact fun hmem => hω (hgood _ hmem)
  apply (measureReal_mono (μ := μ) hs).trans
  change μ.real {ω | Z j ω ∉ E} ≤ η
  rw [(hZ j).measureReal_eq hm.compl]
  exact hbad

/-- Lemma 6.13 makes the exact principal-value truncation error uniformly
small in probability once the count-discrepancy events have uniformly high
probability. The latter is the precise concentration input in Lemma 6.14;
it is explicit here. The reference-density principal-value assumption is
exactly the uniformly decaying bound (6.3). -/
theorem uniform_principalValue_truncation_of_count_events
    {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (Z : ι → Ω → Configuration) (density : ι → ℝ → ℝ)
    (hdensity : ∀ j, LocallyIntegrable (density j) volume)
    (hpos : ∀ j x, 0 ≤ density j x)
    {δ ν C₂ Lref b : ℝ} (hδ : δ < 1) (hν : 0 < ν) (hb : 0 < b)
    (hbar : ∀ j L, Lref ≤ L → ∃ q : ℝ,
      Tendsto (densityReciprocalPartial (density j) L) atTop (𝓝 q) ∧ |q| ≤ C₂*L^(-ν))
    (hcount : ∀ η : ℝ, 0 < η → ∃ A : ℝ, 0 ≤ A ∧
      ∀ᶠ L : ℝ in atTop, ∀ j,
        μ.real {ω | ¬RestartCountDiscrepancies (Z j ω) (density j) δ A L} ≤ η) :
    ∀ ε : ℝ, 0 < ε → ∀ η : ℝ, 0 < η → ∃ L : ℕ, ∀ j,
      μ.real {ω | ε ≤ |restartPrincipalValue (Z j ω) b - reciprocalPartial (Z j ω) b L|} ≤ η := by
  intro ε hε η hη
  obtain ⟨A, hA, hprob⟩ := hcount η hη
  have hr : Tendsto (fun L : ℝ => C₂*L^(-ν) +
      (2*A*(2-δ)/(1-δ))*L^(δ-1)) atTop (𝓝 0) := by
    have he : δ-1 = -(1-δ) := by ring
    simpa only [he, mul_zero, add_zero] using
      ((tendsto_rpow_neg_atTop hν).const_mul C₂).add
        ((tendsto_rpow_neg_atTop (show 0 < 1-δ by linarith)).const_mul (2*A*(2-δ)/(1-δ)))
  have hreal : ∀ᶠ L : ℝ in atTop,
      max (max 1 b) Lref ≤ L ∧
      (∀ j, μ.real {ω | ¬RestartCountDiscrepancies (Z j ω) (density j) δ A L} ≤ η) ∧
      C₂*L^(-ν)+(2*A*(2-δ)/(1-δ))*L^(δ-1) < ε := by
    filter_upwards [eventually_ge_atTop (max (max 1 b) Lref), hprob,
      hr.eventually (gt_mem_nhds hε)] with L hL hp he
    exact ⟨hL, hp, he⟩
  obtain ⟨L, hL, hp, he⟩ := (tendsto_natCast_atTop_atTop.eventually hreal).exists
  refine ⟨L, fun j => ?_⟩
  have hbL : b ≤ (L:ℝ) := (le_max_right 1 b).trans ((le_max_left (max 1 b) Lref).trans hL)
  have hLpos : 0 < (L:ℝ) := zero_lt_one.trans_le
    ((le_max_left 1 b).trans ((le_max_left (max 1 b) Lref).trans hL))
  have hs : {ω | ε ≤ |restartPrincipalValue (Z j ω) b - reciprocalPartial (Z j ω) b L|} ⊆
      {ω | ¬RestartCountDiscrepancies (Z j ω) (density j) δ A L} := by
    intro ω hω hg
    obtain ⟨q, hq, hqb⟩ := hbar j L ((le_max_right (max 1 b) Lref).trans hL)
    obtain ⟨p, hpt, hpb⟩ := (Z j ω).reciprocal_tail_bound_integerOuter_of_count_discrepancy
      (hdensity j) (hpos j) hδ hA hLpos hg.1 hg.2 hq hqb
    have hdecomp := (restartPrincipalValue_sub_partial_of_tail_limit (Z j ω) hb hbL hpt).2
    change ε ≤ |restartPrincipalValue (Z j ω) b - reciprocalPartial (Z j ω) b L| at hω
    rw [hdecomp] at hω
    exact (not_lt_of_ge (hω.trans hpb)) he
  exact (measureReal_mono (μ := μ) hs).trans (hp j)

/-- Uniform high-probability count control also proves that the canonical
representative is almost surely a genuine principal-value limit. -/
theorem ae_restartPrincipalValue_tendsto_of_count_events
    {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (Z : ι → Ω → Configuration) (density : ι → ℝ → ℝ)
    (hdensity : ∀ j, LocallyIntegrable (density j) volume)
    (hpos : ∀ j x, 0 ≤ density j x)
    {δ Lref b : ℝ} (hδ : δ < 1) (hb : 0 < b)
    (hbar : ∀ j L, Lref ≤ L → ∃ q : ℝ,
      Tendsto (densityReciprocalPartial (density j) L) atTop (𝓝 q))
    (hcount : ∀ η : ℝ, 0 < η → ∃ A : ℝ, 0 ≤ A ∧
      ∀ᶠ L : ℝ in atTop, ∀ j,
        μ.real {ω | ¬RestartCountDiscrepancies (Z j ω) (density j) δ A L} ≤ η) (j : ι) :
    ∀ᵐ ω ∂μ, Tendsto (reciprocalPartial (Z j ω) b) atTop
      (𝓝 (restartPrincipalValue (Z j ω) b)) := by
  rw [ae_iff]
  apply (measureReal_eq_zero_iff (μ := μ)).mp
  apply le_antisymm _ measureReal_nonneg
  apply le_of_forall_pos_le_add
  intro η hη
  simp only [zero_add]
  obtain ⟨A, hA, hprob⟩ := hcount η hη
  obtain ⟨L, hL, hp⟩ := (tendsto_natCast_atTop_atTop.eventually
    ((eventually_ge_atTop (max (max 1 b) Lref)).and hprob)).exists
  have hbL : b ≤ (L:ℝ) := (le_max_right 1 b).trans ((le_max_left (max 1 b) Lref).trans hL)
  have hLpos : 0 < (L:ℝ) := hb.trans_le hbL
  have hs : {ω | ¬Tendsto (reciprocalPartial (Z j ω) b) atTop
        (𝓝 (restartPrincipalValue (Z j ω) b))} ⊆
      {ω | ¬RestartCountDiscrepancies (Z j ω) (density j) δ A L} := by
    intro ω hω hg
    obtain ⟨q, hq⟩ := hbar j L ((le_max_right (max 1 b) Lref).trans hL)
    obtain ⟨p, hpt, _⟩ := (Z j ω).reciprocal_tail_limit_integerOuter_of_count_discrepancy
      (hdensity j) (hpos j) hδ hA hLpos hg.1 hg.2 hq
    exact hω (restartPrincipalValue_sub_partial_of_tail_limit (Z j ω) hb hbL hpt).1
  exact (measureReal_mono (μ := μ) hs).trans (hp j)

/-- The principal-value half of the stochastic truncation argument in
Lemma 6.17. The uniform error estimate is the explicit Lemma 6.14 input;
this statement does not assume or assert the missing count concentration. -/
theorem tendstoInMeasure_coupled_reciprocal_of_uniform_tail
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (Z : Option ℕ → Ω → Configuration) (p : Option ℕ → Ω → ℝ) (b : ℝ)
    (hcap : ∀ L : ℕ, TendstoInMeasure μ
      (fun n ω => reciprocalPartial (Z (some n) ω) b L) atTop
      (fun ω => reciprocalPartial (Z none ω) b L))
    (htail : ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ → ∃ L : ℕ, ∀ j,
      μ.real {ω | ε ≤ |p j ω - reciprocalPartial (Z j ω) b L|} ≤ δ) :
    TendstoInMeasure μ (fun n => p (some n)) atTop (p none) := by
  apply tendstoInMeasure_of_uniform_truncation μ p
    (fun L j ω => reciprocalPartial (Z j ω) b L) hcap
  simpa only [Real.dist_eq] using htail

/-- The two scalar inputs to source Lemma 6.16 can be made to converge on
one full event. The square-statistic part follows from (6.2); the
principal-value tail estimate from Lemma 6.14 remains explicit. The
Skorokhod coupling and its compact-truncation convergence are supplied,
not inferred from the laws in this theorem. -/
theorem exists_subsequence_coupled_reciprocal_square_ae
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {S : Set ℝ} (P : Option ℕ → ConfigurationLaw) (K : Option ℕ → CorrelationKernel)
    (h : ∀ i, Determinantal S (P i) (K i)) {t : ℝ} (ht : t ∈ S)
    {α C b : ℝ} (hα : 0 ≤ α) (hα1 : α < 1) (hC : 0 < C) (hb : 0 < b)
    (hρ : ∀ i x, (K i t x t x).re ≤ C * (1 + |x| ^ α))
    (Z : Option ℕ → Ω → ℝ → Configuration) (hZ : ∀ i, HasLaw (Z i) (P i) μ)
    (p : Option ℕ → Ω → ℝ)
    (hsquare : ∀ L : ℝ, max 1 b ≤ L → ∀ᵐ ω ∂μ,
      Tendsto (fun n => restartSquareTruncation (Z (some n) ω t) b L) atTop
        (𝓝 (restartSquareTruncation (Z none ω t) b L)))
    (hrecip : ∀ L : ℕ, TendstoInMeasure μ
      (fun n ω => reciprocalPartial (Z (some n) ω t) b L) atTop
      (fun ω => reciprocalPartial (Z none ω t) b L))
    (htail : ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ → ∃ L : ℕ, ∀ j,
      μ.real {ω | ε ≤ |p j ω - reciprocalPartial (Z j ω t) b L|} ≤ δ) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ ω ∂μ,
      Tendsto (fun n => p (some (ns n)) ω) atTop (𝓝 (p none ω)) ∧
      Tendsto (fun n => (squareTail (Z (some (ns n)) ω t) b).toReal) atTop
        (𝓝 (squareTail (Z none ω t) b).toReal) := by
  exact exists_common_subsequence_tendsto_ae μ
    (tendstoInMeasure_coupled_reciprocal_of_uniform_tail μ (fun j ω => Z j ω t) p b hrecip htail)
    (tendstoInMeasure_coupled_squareTail_of_ae μ P K h ht hα hα1 hC hb hρ Z hZ hsquare)


/-- Almost-sure convergence of the literal reciprocal annuli is sufficient
for the principal-value truncation step; measurability is proved above. -/
theorem tendstoInMeasure_coupled_reciprocal_of_ae
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (Z : Option ℕ → Ω → Configuration) (hZ : ∀ j, AEMeasurable (Z j) μ)
    (p : Option ℕ → Ω → ℝ) {b : ℝ} (hb : 0 < b)
    (hcap : ∀ L : ℕ, ∀ᵐ ω ∂μ,
      Tendsto (fun n => reciprocalPartial (Z (some n) ω) b L) atTop
        (𝓝 (reciprocalPartial (Z none ω) b L)))
    (htail : ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ → ∃ L : ℕ, ∀ j,
      μ.real {ω | ε ≤ |p j ω - reciprocalPartial (Z j ω) b L|} ≤ δ) :
    TendstoInMeasure μ (fun n => p (some n)) atTop (p none) := by
  apply tendstoInMeasure_coupled_reciprocal_of_uniform_tail μ Z p b _ htail
  intro L
  exact tendstoInMeasure_of_tendsto_ae
    (fun n => ((measurable_reciprocalPartial hb L).comp_aemeasurable
      (hZ (some n))).aestronglyMeasurable) (hcap L)


/-- The stochastic scalar-input assembly in Lemma 6.17, with the actual
principal value and actual reciprocal-square mass. Uniform density (6.2)
proves the square-tail control. Lemma 6.13 and the explicitly supplied
count-event estimate prove the principal-value control. The coupling,
compact-annulus convergence, reference-density bound (6.3), and
concentration/count-event estimate remain visible inputs. -/
theorem exists_subsequence_coupled_principalValue_square_of_count_events
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {S : Set ℝ} (P : Option ℕ → ConfigurationLaw) (K : Option ℕ → CorrelationKernel)
    (h : ∀ j, Determinantal S (P j) (K j)) {t : ℝ} (ht : t ∈ S)
    {α C b : ℝ} (hα : 0 ≤ α) (hα1 : α < 1) (hC : 0 < C) (hb : 0 < b)
    (hρ : ∀ j x, (K j t x t x).re ≤ C * (1 + |x| ^ α))
    (Z : Option ℕ → Ω → ℝ → Configuration) (hZ : ∀ j, HasLaw (Z j) (P j) μ)
    (density : Option ℕ → ℝ → ℝ)
    (hdensity : ∀ j, LocallyIntegrable (density j) volume) (hpos : ∀ j x, 0 ≤ density j x)
    {δ ν C₂ Lref : ℝ} (hδ : δ < 1) (hν : 0 < ν)
    (hbar : ∀ j L, Lref ≤ L → ∃ q : ℝ,
      Tendsto (densityReciprocalPartial (density j) L) atTop (𝓝 q) ∧ |q| ≤ C₂*L^(-ν))
    (hcount : ∀ η : ℝ, 0 < η → ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ L : ℝ in atTop, ∀ j,
      μ.real {ω | ¬RestartCountDiscrepancies (Z j ω t) (density j) δ A L} ≤ η)
    (hsquare : ∀ L : ℝ, max 1 b ≤ L → ∀ᵐ ω ∂μ,
      Tendsto (fun n => restartSquareTruncation (Z (some n) ω t) b L) atTop
        (𝓝 (restartSquareTruncation (Z none ω t) b L)))
    (hrecip : ∀ L : ℕ, ∀ᵐ ω ∂μ,
      Tendsto (fun n => reciprocalPartial (Z (some n) ω t) b L) atTop
        (𝓝 (reciprocalPartial (Z none ω t) b L))) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ ω ∂μ,
      (∀ j, Tendsto (reciprocalPartial (Z j ω t) b) atTop
        (𝓝 (restartPrincipalValue (Z j ω t) b))) ∧
      Tendsto (fun n => restartPrincipalValue (Z (some (ns n)) ω t) b) atTop
        (𝓝 (restartPrincipalValue (Z none ω t) b)) ∧
      Tendsto (fun n => (squareTail (Z (some (ns n)) ω t) b).toReal) atTop
        (𝓝 (squareTail (Z none ω t) b).toReal) := by
  have hp : TendstoInMeasure μ
      (fun n ω => restartPrincipalValue (Z (some n) ω t) b) atTop
      (fun ω => restartPrincipalValue (Z none ω t) b) :=
    tendstoInMeasure_coupled_reciprocal_of_ae μ (fun j ω => Z j ω t)
      (fun j => (measurable_pi_apply t).comp_aemeasurable (hZ j).aemeasurable)
      (fun j ω => restartPrincipalValue (Z j ω t) b) hb hrecip
      (uniform_principalValue_truncation_of_count_events μ (fun j ω => Z j ω t)
        density hdensity hpos hδ hν hb hbar hcount)
  have hs := tendstoInMeasure_coupled_squareTail_of_ae μ P K h ht hα hα1 hC hb hρ Z hZ hsquare
  obtain ⟨ns, hns, hboth⟩ := exists_common_subsequence_tendsto_ae μ hp hs
  have hlimits : ∀ᵐ ω ∂μ, ∀ j, Tendsto (reciprocalPartial (Z j ω t) b) atTop
      (𝓝 (restartPrincipalValue (Z j ω t) b)) := ae_all_iff.mpr fun j =>
    ae_restartPrincipalValue_tendsto_of_count_events μ (fun j ω => Z j ω t)
      density hdensity hpos hδ hb (fun j L hL => (hbar j L hL).imp
        (fun q hq => hq.1)) hcount j
  refine ⟨ns, hns, ?_⟩
  filter_upwards [hlimits, hboth] with ω hl hh
  exact ⟨hl, hh⟩

end
end InfiniteDyson
