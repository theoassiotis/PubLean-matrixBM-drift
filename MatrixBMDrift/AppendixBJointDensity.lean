module

public import MatrixBMDrift.AppendixBDeterminantalSource
public import MatrixBMDrift.Section4GeneralEqualInputs
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualLifetimeRegularDensityComposition

/-! A joint version of the base transition density for the continuous
Eynard–Mehta calculation, selected from the actual scalar lifetime law. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw

namespace MatrixBMDrift.AppendixB

/-- The scalar composition identity with its real integrability requirement. -/
def ChapmanKolmogorovOn (I : Set ℝ) (p : Time → ℝ → ℝ → ℝ) : Prop :=
  ∀ s t x y, 0 < s → 0 < t → x ∈ I → y ∈ I →
    Integrable (fun z => p s x z * p t z y) (volume.restrict I) ∧
      p (s+t) x y = ∫ z in I, p s x z * p t z y

/-- The rate-zero path law has the supplied base density, since its
eigenfunction is a strictly positive constant on the actual interval. -/
theorem baseTransition_hasDensityOn (D : DiffusionFamily) (hD : D.IsAdmissible)
    {x : ℝ} (hx : x ∈ D.interval) {t : Time} (ht : 0 < t) :
    HasDensityOn ((D.transitions 0).kernel t x) volume D.interval (D.p t x) := by
  have h₀ := hD.2 0 le_rfl
  obtain ⟨c, hc, hφ⟩ := h₀.1 rfl
  apply ((h₀.2.2.2 x hx).2.2.2 t ht).congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) D.isOpen_interval.measurableSet] with y hy
  simp [hφ x hx, hφ y hy, hc.ne']

/-- For each interior start, the original density has a jointly measurable
representative which is strictly positive on the interior and satisfies
pointwise Chapman–Kolmogorov. This uses the identified lifetime kernel,
rather than a choice of independent rowwise Borel representatives. -/
theorem exists_jointDensityVersion (D : DiffusionFamily) (hD : D.IsAdmissible) :
    ∃ p : Time → ℝ → ℝ → ℝ,
      (∀ t, Measurable (Function.uncurry (p t))) ∧
      (∀ t x, 0 < t → x ∈ D.interval → D.p t x =ᵐ[volume.restrict D.interval] p t x) ∧
      (∀ t x y, 0 < t → x ∈ D.interval → y ∈ D.interval → 0 < p t x y) ∧
      ChapmanKolmogorovOn D.interval p := by
  classical
  obtain ⟨c,hc⟩ := hD.1.1
  let R := hD.scalarRegularOn
  let := constructedScalarMeasure_probability
  obtain ⟨E,⟨F⟩⟩ := exists_constructed_lifetimeScalarKernelFamily_of_regular R hc
  let hNull := constructedScalarFiltration_null_initial
  have hIdent := hD.baseLifetimeKernelIdentification F R hc (fun N _ hN => hNull N hN)
  let q := actualLifetimeRegularDensity F R hNull hc (k := 1) zero_lt_one
  let p (t : Time) (x y : ℝ) := if 0 < t ∧ x ∈ D.interval then q t x y else 0
  have hq_zero (t : Time) {x y : ℝ} (hy : y ∉ D.interval) : q t x y = 0 := by
    simp [q, actualLifetimeRegularDensity, lifetimeHalfTimeLebesgueDensity, scalarSpeedWeight, hy]
  have hq_meas (t : Time) (ht : 0 < t) :
      Measurable (fun xy : D.interval × ℝ => q t xy.1.val xy.2) := by
    exact (actualLifetimeRegularDensity_measurable F R hNull hc zero_lt_one).comp
      ((measurable_fst.prodMk (measurable_const (a := (⟨t,ht⟩ : ScalarPositiveTime)))).prodMk
        measurable_snd)
  refine ⟨p, ?_, ?_, ?_, ?_⟩
  · intro t
    by_cases ht : 0 < t
    · let label (x : ℝ) : D.interval :=
        ⟨if x ∈ D.interval then x else c, by split_ifs with hx; exact hx; exact hc⟩
      have hlabel : Measurable label :=
        (measurable_id.ite D.isOpen_interval.measurableSet measurable_const).subtype_mk
      have h := (hq_meas t ht).comp ((hlabel.comp measurable_fst).prodMk measurable_snd)
      convert h.indicator (D.isOpen_interval.measurableSet.preimage measurable_fst) using 1
      funext xy
      by_cases hx : xy.1 ∈ D.interval
      · simp [Function.uncurry, p, ht, hx, label, Function.comp_def]
      · simp [Function.uncurry, p, ht, hx, label, Function.comp_def]
    · simpa only [Function.uncurry_def, p, ht, false_and, ite_false] using
        (measurable_const (a := (0 : ℝ)) : Measurable (fun _ : ℝ × ℝ => (0 : ℝ)))
  · intro t x ht hx
    have hprops := actualLifetimeRegularDensity_properties F R hNull hc (k := 1) zero_lt_one ht
    have hm : Measurable (q t x) :=
      (hq_meas t ht).comp ((measurable_const (a := (⟨x,hx⟩ : D.interval))).prodMk measurable_id)
    have hmeasure : (D.transitions 0).kernel t x = densityOn volume D.interval (q t x) := by
      rw [hIdent t ⟨x,hx⟩]
      conv_lhs => rw [← Measure.restrict_eq_self_of_ae_mem
        (μ := F.kernel R ((⟨x,hx⟩ : D.interval),t))
        (by rw [ae_iff]; exact F.kernel_compl_eq_zero R ⟨x,hx⟩ t)]
      rw [(hprops.1 ⟨x,hx⟩).2, restrict_withDensity D.isOpen_interval.measurableSet]
      rfl
    have hd : HasDensityOn ((D.transitions 0).kernel t x) volume D.interval (q t x) :=
      ⟨hm.aemeasurable, ae_of_all _ (hprops.2.1 ⟨x,hx⟩), hmeasure⟩
    simpa only [p, ht, hx, and_self, ite_true] using (baseTransition_hasDensityOn D hD hx ht).ae_eq hd
  · intro t x y ht hx hy
    simpa only [p, ht, hx, and_self, ite_true] using
      (actualLifetimeRegularDensity_properties F R hNull hc (k := 1) zero_lt_one ht).2.2.1
        (⟨x,hx⟩ : D.interval) ⟨y,hy⟩
  · intro s t x y hs ht hx hy
    obtain ⟨hint, heq⟩ :=
      actualLifetimeRegularDensity_chapman_kolmogorov F R hNull hc (k := 1) zero_lt_one hs ht
        (⟨x,hx⟩ : D.interval) ⟨y,hy⟩
    change Integrable (fun z => q s x z * q t z y) volume at hint
    change q (s+t) x y = ∫ z, q s x z * q t z y at heq
    have hsame : (fun z => q s x z * q t z y) =ᵐ[volume.restrict D.interval]
        (fun z => p s x z * p t z y) := by
      filter_upwards [ae_restrict_mem (μ := volume) D.isOpen_interval.measurableSet] with z hz
      simp [p, hs, ht, hx, hz]
    refine ⟨hint.integrableOn.congr hsame, ?_⟩
    rw [show p (s+t) x y = q (s+t) x y by simp [p, add_pos hs ht, hx], heq,
      ← integral_congr_ae hsame, ← integral_indicator D.isOpen_interval.measurableSet]
    apply integral_congr_ae
    filter_upwards with z
    by_cases hz : z ∈ D.interval
    · simp [hz]
    · simp [hz, hq_zero s hz]

/-- Changing only the base density representative preserves all admissible
tilted transition identities on the exact original path and kernel data. -/
theorem replaceBaseDensity_admissible (D : DiffusionFamily) (hD : D.IsAdmissible)
    (p : Time → ℝ → ℝ → ℝ)
    (hp : ∀ t x, 0 < t → x ∈ D.interval → D.p t x =ᵐ[volume.restrict D.interval] p t x) :
    ({ D with p := p } : DiffusionFamily).IsAdmissible := by
  refine ⟨hD.1, fun rate hr => ?_⟩
  have h := hD.2 rate hr
  refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
  intro x hx
  have hs := h.2.2.2 x hx
  refine ⟨hs.1, hs.2.1, hs.2.2.1, fun t ht => ?_⟩
  apply (hs.2.2.2 t ht).congr_ae
  filter_upwards [hp t x ht hx] with y hy
  rw [hy]

end MatrixBMDrift.AppendixB
