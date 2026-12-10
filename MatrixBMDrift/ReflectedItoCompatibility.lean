module

public import MatrixBMDrift.TwoLevel
public import MatrixBougerol.CanonicalItoLeftSum

/-! The receiving paper statement uses literal uniform Itô sums. The
pinned stochastic theory uses a genuine continuous local Itô integral.
These agree on a single event whenever the supplied compensator is
continuous. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal BigOperators Topology
open LaguerreGeneral.Internal
open MatrixBougerol.InitiallyKnownItoReversal MatrixBougerol.CanonicalItoLeftSum

namespace MatrixBMDrift

/-- The receiving sums use exactly the pinned uniform left-point grid. -/
theorem itoSum_eq_randomLeftSum {Ω : Type*} (K B : Time → Ω → ℝ) (T : Time) :
    itoSum K B T = randomLeftSum B K T := by
  funext n ω
  simp only [itoSum, randomLeftSum, simpleItoSum, gridTime, uniformItoTime, mul_comm T,
    Nat.cast_add, Nat.cast_one]

/-- Uniqueness of the convergence-in-measure limit, followed by continuity
on a countable dense time set, identifies the actual local integral at all
times on one probability-one event. -/
theorem ae_eq_continuousLocalIto_of_itoSum {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B K D : Time → Ω → ℝ}
    (hB : IsBrownianReal B P) (ℱ : Filtration Time mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (hKa : StronglyAdapted ℱ K)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω))
    (hDc : ∀ᵐ ω ∂P, Continuous (fun t => D t ω))
    (hD : ∀ t, TendstoInMeasure P (itoSum K B t) atTop (D t)) :
    ∀ᵐ ω ∂P, ∀ t, D t ω = continuousLocalIto hB ℱ hBa hind K hKa hKc t ω := by
  let J := continuousLocalIto hB ℱ hBa hind K hKa hKc
  have hEq (t : Time) : D t =ᵐ[P] J t := by
    have hIto := continuousLocalIto_leftSum_tendstoInMeasure hB ℱ hBa hind K hKa hKc t
    rw [← itoSum_eq_randomLeftSum K B t] at hIto
    exact tendstoInMeasure_ae_unique (hD t) hIto
  have hJc := (continuousLocalIto_spec hB ℱ hBa hind K hKa hKc).2.1
  filter_upwards [ae_all_iff.mpr (fun n : ℕ => hEq (denseSeq Time n)), hDc, hJc] with ω hω hc hj
  have he := (denseRange_denseSeq Time).equalizer hc hj (funext hω)
  exact fun t => congrFun he t

/-- Convergence in measure of a measurable path functional can be read on
the law of the full path record. -/
theorem tendstoInMeasure_map_of_comp {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} [IsFiniteMeasure P] {V : Ω → E} (hV : Measurable V)
    {F : ℕ → E → ℝ} {f : E → ℝ} (hF : ∀ n, Measurable (F n)) (hf : Measurable f)
    (h : TendstoInMeasure P (fun n => F n ∘ V) atTop (f ∘ V)) :
    TendstoInMeasure (P.map V) F atTop f := by
  rw [tendstoInMeasure_iff_measureReal_dist] at h ⊢
  intro ε hε
  have he (n : ℕ) : (P.map V).real {y | ε ≤ dist (F n y) (f y)} =
      P.real {ω | ε ≤ dist ((F n ∘ V) ω) ((f ∘ V) ω)} := by
    rw [measureReal_def, measureReal_def,
      Measure.map_apply hV (measurableSet_le measurable_const ((hF n).dist hf))]
    rfl
  simp_rw [he]
  exact h ε hε

end MatrixBMDrift
