module

public import MatrixBMDrift.KernelLaw

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace MatrixBMDrift

theorem naturalPast_le {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (X : Time → Ω → E) (hX : ∀ t, Measurable (X t)) (s : Time) :
    naturalPast X s ≤ (inferInstance : MeasurableSpace Ω) :=
  iSup_le fun t => (hX t.val).comap_le

theorem measurable_naturalPast {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (X : Time → Ω → E) {s t : Time} (hst : s ≤ t) :
    Measurable[naturalPast X t] (X s) :=
  Measurable.of_comap_le <| le_iSup
    (fun r : Set.Iic t => MeasurableSpace.comap (X r.val) inferInstance) ⟨s, hst⟩

theorem naturalPast_eq_comap_restriction {Ω E : Type*} [MeasurableSpace E]
    (X : Time → Ω → E) (s : Time) :
    naturalPast X s =
      MeasurableSpace.comap (fun ω (u : Iic s) => X u ω) inferInstance := by
  apply le_antisymm
  · apply iSup_le
    intro u
    exact MeasurableSpace.comap_le_comap_of_eq_comp _ (measurable_pi_apply u) rfl
  · let _ : MeasurableSpace Ω := naturalPast X s
    exact (Measurable.of_eval (fun u : Iic s => measurable_naturalPast X u.property)).comap_le


/-- The set-tested Markov law determines the complete restricted terminal law. -/
theorem HasMarkovLaw.restrict_map_eq_bind {Ω E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} {X : Time → Ω → E} {Q : MarkovSemigroup E}
    (h : HasMarkovLaw P X Q) {s t : Time} (hst : s ≤ t)
    (A : Set Ω) (hA : MeasurableSet[naturalPast X s] A) :
    (P.restrict A).map (X t) = ((P.restrict A).map (X s)).bind (Q.kernel (t-s)) := by
  let _ := Q.isMarkov (t-s)
  ext B hB
  rw [Measure.map_apply (h.2.1 t) hB, Measure.restrict_apply ((h.2.1 t) hB),
    Measure.bind_apply hB (Kernel.aemeasurable _),
    lintegral_map ((Q.kernel (t-s)).measurable_coe hB) (h.2.1 s)]
  have hm := h.2.2 s (t-s) A B hA hB
  rw [add_tsub_cancel_of_le hst] at hm
  simpa only [Set.inter_comm] using hm


/-- The time marginal is the supplied initial marginal followed by the
actual transition kernel. -/
theorem HasMarkovLaw.map_eq_bind_initial {Ω E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} {X : Time → Ω → E} {Q : MarkovSemigroup E}
    (h : HasMarkovLaw P X Q) (t : Time) :
    P.map (X t) = (P.map (X 0)).bind (Q.kernel t) := by
  simpa only [Measure.restrict_univ, tsub_zero] using
    h.restrict_map_eq_bind (show (0 : Time) ≤ t from zero_le) Set.univ MeasurableSet.univ

theorem HasMarkovLaw.map_eq_kernel {Ω E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} {X : Time → Ω → E} {Q : MarkovSemigroup E}
    (h : HasMarkovLaw P X Q) {x : E} (hinit : ∀ᵐ ω ∂P, X 0 ω = x) (t : Time) :
    P.map (X t) = Q.kernel t x := by
  let _ := h.1
  have hi : P.map (X 0) = Measure.dirac x := by
    rw [Measure.map_congr hinit, Measure.map_const, measure_univ, one_smul]
  have ht := h.map_eq_bind_initial t
  rw [hi, Measure.dirac_bind (Kernel.measurable _)] at ht
  exact ht


end MatrixBMDrift
