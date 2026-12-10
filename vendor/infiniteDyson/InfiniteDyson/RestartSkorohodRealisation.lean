module

public import InfiniteDyson.ConfigurationTightness
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import Mathlib.Probability.Kernel.Representation
public import Mathlib.Probability.HasLaw
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! Common-limit realisation of countably many pair couplings.
The topology in the convergence theorem is the supplied metric topology;
standard Borel structure is used only for conditional sampling. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal Topology

namespace InfiniteDyson
noncomputable section

/-- Sampling a conditional kernel on a product with one uniform variable
realises a specified pair law, while preserving its first coordinate exactly. -/
theorem exists_common_first_realisation
    {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    [Nonempty F] [StandardBorelSpace F]
    (μ : Measure E) [IsProbabilityMeasure μ]
    (ρ : ℕ → Measure (E × F)) [∀ n, IsFiniteMeasure (ρ n)]
    (hfst : ∀ n, (ρ n).fst = μ) :
    ∃ Y : ℕ → E × unitInterval → F,
      (∀ n, Measurable (Y n)) ∧
      ∀ n, HasLaw (fun z : E × unitInterval => (z.1, Y n z)) (ρ n)
        (μ.prod volume) := by
  have hs (n : ℕ) := Kernel.exists_measurable_map_eq_unitInterval (ρ n).condKernel
  choose f hf hmap using hs
  refine ⟨fun n z => f n z.1 z.2, hf, fun n => ?_⟩
  have hmeas : Measurable (fun z : E × unitInterval => (z.1, f n z.1 z.2)) :=
    measurable_fst.prodMk (hf n)
  refine ⟨hmeas.aemeasurable, ?_⟩
  rw [← Measure.disintegrate (ρ n) (ρ n).condKernel, hfst]
  ext s hs
  rw [Measure.map_apply hmeas hs, Measure.prod_apply (hs.preimage hmeas),
    Measure.compProd_apply hs]
  apply lintegral_congr
  intro x
  rw [← hmap n x, Measure.map_apply (hf n).of_uncurry_left
    (hs.preimage measurable_prodMk_left)]
  rfl

/-- Pair couplings with summable errors admit a common-limit almost-sure
realisation. No completeness of the metric is required. -/
theorem exists_ae_tendsto_realisation_of_pair_couplings
    {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [Nonempty E] [StandardBorelSpace E] [SecondCountableTopology E]
    (μ : Measure E) [IsProbabilityMeasure μ]
    (ν : ℕ → Measure E)
    (ρ : ℕ → Measure (E × E)) [∀ n, IsFiniteMeasure (ρ n)]
    (hfst : ∀ n, (ρ n).fst = μ) (hsnd : ∀ n, (ρ n).snd = ν n)
    (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0))
    (herr : (∑' n, ρ n {p | r n ≤ dist p.2 p.1}) ≠ ⊤) :
    ∃ Y : ℕ → E × unitInterval → E,
      (∀ n, Measurable (Y n)) ∧
      (∀ n, HasLaw (Y n) (ν n) (μ.prod volume)) ∧
      HasLaw Prod.fst μ (μ.prod (volume : Measure unitInterval)) ∧
      ∀ᵐ z ∂μ.prod (volume : Measure unitInterval),
        Tendsto (fun n => Y n z) atTop (𝓝 z.1) := by
  obtain ⟨Y, hY, hpair⟩ := exists_common_first_realisation μ ρ hfst
  have hbad (n : ℕ) : MeasurableSet {p : E × E | r n ≤ dist p.2 p.1} :=
    measurableSet_le measurable_const (measurable_snd.dist measurable_fst)
  have heq (n : ℕ) : (μ.prod (volume : Measure unitInterval))
      {z | r n ≤ dist (Y n z) z.1} = ρ n {p | r n ≤ dist p.2 p.1} :=
    (hpair n).measure_eq (hbad n)
  have hbc : ∀ᵐ z ∂μ.prod (volume : Measure unitInterval),
      ∀ᶠ n in atTop, ¬ r n ≤ dist (Y n z) z.1 :=
    ae_eventually_notMem (s := fun n => {z | r n ≤ dist (Y n z) z.1})
      (by simpa only [heq] using herr)
  refine ⟨Y, hY, ?_, ⟨measurable_fst.aemeasurable, by simp⟩, ?_⟩
  · intro n
    refine ⟨(hY n).aemeasurable, ?_⟩
    have h := congrArg Measure.snd (hpair n).map_eq
    rw [Measure.snd_map_prodMk measurable_fst (hY n), hsnd] at h
    exact h
  · filter_upwards [hbc] with z hz
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun n => dist_nonneg) ?_ hr
    exact hz.mono fun n hn => (lt_of_not_ge hn).le

end
end InfiniteDyson
