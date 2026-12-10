module

public import MatrixBMDrift.ConditionedRestart
public import MatrixBMDrift.TwoLevel
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelPairReadout

/-! Read the pinned two-level path laws on the literal ambient rows used by
the receiving statements. The arbitrary continuation outside the strict
chamber preserves the required identity at time zero. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open InterlacingDiffusions
open scoped ENNReal NNReal ProbabilityTheory

namespace MatrixBMDrift

/-- Lift a semigroup through a measurable inclusion with a measurable
retraction. At positive times the transitions are supported on the image. -/
def MarkovSemigroup.extendThrough {A E : Type*} [MeasurableSpace A] [MeasurableSpace E]
    (Q : MarkovSemigroup A) (e : A → E) (r : E → A) (he : Measurable e)
    (hr : Measurable r) (hLeft : Function.LeftInverse r e) : MarkovSemigroup E where
  kernel t := if t = 0 then Kernel.id else ((Q.kernel t).map e).comap r hr
  isMarkov t := by
    by_cases ht : t = 0
    · rw [ite_eq_left ht]
      infer_instance
    · simp only [ite_eq_right ht]
      let := Q.isMarkov t
      let := Kernel.IsMarkovKernel.map (Q.kernel t) he
      infer_instance
  zero := by simp
  add s t := by
    rcases eq_or_ne s 0 with rfl | hs
    · simp
    rcases eq_or_ne t 0 with rfl | ht
    · simp
    have hst : s + t ≠ 0 := fun hst => hs (add_eq_zero.mp hst).1
    simp only [ite_eq_right hs, ite_eq_right ht, ite_eq_right hst]
    ext x U hU
    rw [Kernel.comap_apply, Kernel.map_apply' _ he _ hU,
      Kernel.comp_apply' _ _ _ hU, Kernel.comap_apply, Kernel.lintegral_map _ he _
        (((Q.kernel t).map e).comap r hr |>.measurable_coe hU),
      Q.add, Kernel.comp_apply' _ _ _ (he hU)]
    congr 1
    funext a
    rw [Kernel.comap_apply, hLeft a, Kernel.map_apply' _ he _ hU]

theorem MarkovSemigroup.extendThrough_apply {A E : Type*}
    [MeasurableSpace A] [MeasurableSpace E]
    (Q : MarkovSemigroup A) (e : A → E) (r : E → A) (he : Measurable e)
    (hr : Measurable r) (hLeft : Function.LeftInverse r e) {t : Time} (ht : 0 < t) (x : E) :
    (Q.extendThrough e r he hr hLeft).kernel t x = (Q.kernel t (r x)).map e := by
  simp [MarkovSemigroup.extendThrough, ht.ne', Kernel.comap_apply, Kernel.map_apply _ he]

/-- The bounded-test form from the pinned theory yields the receiving
set-tested transition identity for every event in the same raw past. -/
theorem hasMarkovLaw_of_naturalMarkov
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [TopologicalSpace E] [MetrizableSpace E] [BorelSpace E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Time → Ω → E)
    (hX : ∀ t, StronglyMeasurable (X t)) (Q : MarkovSemigroup E)
    (hMarkov : HasNaturalMarkovProperty μ X hX Q.transitionFamily) :
    HasMarkovLaw μ X Q := by
  refine ⟨inferInstance, fun t => (hX t).measurable, ?_⟩
  intro s t C D hC hD
  have hNat : naturalPast X s = Filtration.natural X hX s := by
    rw [naturalPast_eq_comap_restriction, Filtration.natural_eq_comap]
  have hTrans := natural_markov_future_law μ Q.transitionFamily X hX hMarkov
    s (s+t) (by simp) C (hNat ▸ hC)
  have he := congrArg (fun ν : Measure E => ν D) hTrans
  change ((μ.restrict C).map (X (s+t))) D =
    (Q.kernel (s+t-s) ∘ₘ (μ.restrict C).map (X s)) D at he
  rw [add_tsub_cancel_left, Measure.map_apply (hX (s+t)).measurable hD,
    Measure.restrict_apply ((hX (s+t)).measurable hD),
    Measure.bind_apply hD (Q.kernel t).aemeasurable,
    lintegral_map ((Q.kernel t).measurable_coe hD) (hX s).measurable,
    inter_comm] at he
  exact he

/-- The actual ambient observation retains the natural-filtration Markov
law when the typed observation agrees at each deterministic time. -/
theorem hasMarkovLaw_extendThrough
    {Ω A E : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace E]
    [TopologicalSpace A] [MetrizableSpace A] [BorelSpace A]
    [TopologicalSpace E] [MetrizableSpace E] [BorelSpace E]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Time → Ω → E) (hX : ∀ t, StronglyMeasurable (X t))
    (Z : Time → Ω → A) (hZ : ∀ t, StronglyMeasurable (Z t))
    (Q : MarkovSemigroup A) (e : A → E) (r : E → A) (he : Measurable e)
    (hr : Measurable r) (hLeft : Function.LeftInverse r e)
    (hEq : ∀ t, e ∘ Z t =ᵐ[μ] X t)
    (hMarkov : HasNaturalMarkovProperty μ Z hZ Q.transitionFamily) :
    HasMarkovLaw μ X (Q.extendThrough e r he hr hLeft) := by
  apply hasMarkovLaw_of_naturalMarkov μ X hX
  intro s t hst f hf C hC
  rcases eq_or_lt_of_le hst with rfl | hst
  · have ha := ((Filtration.stronglyAdapted_natural hX s).measurable)
    have hi := markov_bounded_integrable μ _ (hf.comp (hX s).measurable) C (fun _ => hC _)
    have hc : μ[(fun ω => f (X s ω)) | Filtration.natural X hX s] =
        fun ω => f (X s ω) :=
      condExp_of_stronglyMeasurable ((Filtration.natural X hX).le s)
        (hf.comp ha).stronglyMeasurable hi
    simpa [MarkovSemigroup.transitionFamily, (Q.extendThrough e r he hr hLeft).zero, Kernel.id_apply]
      using EventuallyEq.of_eq hc
  · have h := ambient_markov_condExp_of_ae_observation μ X hX Z hZ e he r hr hLeft
      hEq Q.transitionFamily hMarkov s t hst.le f hf C hC
    apply h.trans
    exact Eventually.of_forall fun ω => by
      change _ = ∫ a, f a ∂(Q.extendThrough e r he hr hLeft).kernel (t-s) (X s ω)
      rw [Q.extendThrough_apply e r he hr hLeft (tsub_pos_of_lt hst),
        integral_map he.aemeasurable hf.aestronglyMeasurable]
      rfl

/-- A linked pair FDD gives the actual evolved pair measure at each time.
The argument uses the empty chronological observation schedule. -/
theorem linked_pair_marginal
    {Ω A B : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure Ω} {ν : Measure A} (Q : MarkovSemigroup A)
    (J : MarkovTransitionFamily B) (Λ : Kernel A B) [IsMarkovKernel Λ]
    (Z : Time → Ω → B)
    (hComm : ∀ t, Λ ∘ₖ Q.kernel t = J.kernel 0 t ∘ₖ Λ)
    (hFDD : HasMarkovFiniteDimensionalLaws μ Z (Λ ∘ₘ ν) J) (t : Time) :
    μ.map (Z t) = Λ ∘ₘ (Q.kernel t ∘ₘ ν) := by
  have ht := hFDD [] (by simp) t (by simp) (fun _ => univ) (fun _ => MeasurableSet.univ)
  have ht' : μ.map (Z t) = J.kernel 0 t ∘ₘ (Λ ∘ₘ ν) := by
    simpa [markovCylinder, markovFiniteObservationKernel, markovTimePairs, markovLastTime,
      observedChain] using ht
  rw [ht', Measure.comp_assoc, ← hComm, ← Measure.comp_assoc]


/-- Extending the semigroup commutes with starting it from an embedded
probability measure, including the identity transition at zero. -/
theorem MarkovSemigroup.extendThrough_map_comp {A E : Type*}
    [MeasurableSpace A] [MeasurableSpace E]
    (Q : MarkovSemigroup A) (e : A → E) (r : E → A) (he : Measurable e)
    (hr : Measurable r) (hLeft : Function.LeftInverse r e) (ν : Measure A) (t : Time) :
    (Q.kernel t ∘ₘ ν).map e =
      (Q.extendThrough e r he hr hLeft).kernel t ∘ₘ (ν.map e) := by
  by_cases ht : t = 0
  · subst t
    rw [Q.zero, (Q.extendThrough e r he hr hLeft).zero]
    simp
  rw [Measure.map_comp _ _ he, Measure.bind_map he.aemeasurable
    ((Q.extendThrough e r he hr hLeft).kernel t).aemeasurable]
  apply Measure.bind_congr_right
  exact ae_of_all _ fun a => by
    change ((Q.kernel t).map e) a = (Q.extendThrough e r he hr hLeft).kernel t (e a)
    rw [Kernel.map_apply _ he, Q.extendThrough_apply e r he hr hLeft (pos_of_ne_zero ht), hLeft a]

/-- Convert a proved linked pair path law into the receiving two-level
projection. The Markov property is on the actual upper row, and the
terminal pair law has the exact receiving lower/upper ordering. -/
theorem hasTwoLevelProjection_of_linked_pair
    {Ω A B : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
    [TopologicalSpace A] [MetrizableSpace A] [SecondCountableTopology A] [BorelSpace A]
    {m n : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure A)
    [IsProbabilityMeasure ν] (Q : MarkovSemigroup A) (J : MarkovTransitionFamily B)
    (Λ : Kernel A B) [IsMarkovKernel Λ]
    (e : A → Row m) (he : MeasurableEmbedding e) (r : Row m → A)
    (hr : Measurable r) (hLeft : Function.LeftInverse r e)
    (upper : B → A) (hUpper : Measurable upper) (read : B → Row n × Row m)
    (hRead : Measurable read)
    (hSupport : ∀ a, ∀ᵐ z ∂Λ a, upper z = a)
    (hComm : ∀ s t, s ≤ t → Λ ∘ₖ Q.kernel (t-s) = J.kernel s t ∘ₖ Λ)
    (Z : Time → Ω → B) (hZ : ∀ t, Measurable (Z t))
    (hFDD : HasMarkovFiniteDimensionalLaws μ Z (Λ ∘ₘ ν) J)
    (X : Time → Ω → Row n) (Y : Time → Ω → Row m) (hY : ∀ t, Measurable (Y t))
    (hYi : ∀ᵐ ω ∂μ, ∀ t, Y t ω ∈ positiveChamber m)
    (hActual : ∀ t, read ∘ Z t =ᵐ[μ] fun ω => (X t ω, Y t ω))
    (hUpperActual : ∀ t, e ∘ upper ∘ Z t =ᵐ[μ] Y t)
    (link : Row m → Measure (Row n))
    (hLink : ∀ x, (Λ x).map read = (link (e x)).map (fun y => (y, e x)))
    (d : Time → Row m → Row m → ℝ)
    (hDensity : HasInteriorDensity (Q.extendThrough e r he.measurable hr hLeft) d) :
    HasTwoLevelProjection μ X Y (ν.map e) link d := by
  let Zupper : Time → Ω → A := fun t => upper ∘ Z t
  have hZupper (t : Time) : StronglyMeasurable (Zupper t) :=
    (hUpper.comp (hZ t)).stronglyMeasurable
  obtain ⟨hInitial, hMarkov, _⟩ :=
    linked_rows_markov_and_history_posterior μ ν Q.transitionFamily J Λ upper hUpper
      id measurable_id hSupport hComm Z hZ hZupper hFDD
  refine ⟨Q.extendThrough e r he.measurable hr hLeft, hDensity,
    hasMarkovLaw_extendThrough μ Y (fun t => (hY t).stronglyMeasurable) Zupper hZupper
      Q e r he.measurable hr hLeft hUpperActual hMarkov, ?_, hYi, ?_⟩
  · rw [← Measure.map_congr (hUpperActual 0),
      ← Measure.map_map he.measurable (hZupper 0).measurable, hInitial]
  intro t
  let νt := Q.kernel t ∘ₘ ν
  have hPair := linked_pair_marginal Q J Λ Z
    (fun t => by simpa only [tsub_zero] using hComm 0 t zero_le) hFDD t
  let lift (y : Row m) := (link y).map (fun x => (x, y))
  have hLift : AEMeasurable lift (νt.map e) :=
    he.aemeasurable_map_iff.mpr ((show Measurable (lift ∘ e) from
      (show lift ∘ e = (Λ.map read : A → Measure (Row n × Row m)) from
        funext fun x => (hLink x).symm.trans (Kernel.map_apply _ hRead x).symm) ▸
        (Λ.map read).measurable).aemeasurable)
  rw [← Measure.map_congr (hActual t), ← Measure.map_map hRead (hZ t), hPair,
    Measure.map_comp _ _ hRead, ← Q.extendThrough_map_comp e r he.measurable hr hLeft ν t]
  change (Λ.map read : A → Measure (Row n × Row m)) ∘ₘ νt = lift ∘ₘ νt.map e
  rw [Measure.bind_map he.measurable.aemeasurable hLift]
  apply Measure.bind_congr_right
  exact ae_of_all _ fun x => (Kernel.map_apply _ hRead x).trans (hLink x)


/-- The exact lower Gibbs link conditional on every upper observation
through the current time. The kernel is specified on the strict chamber. -/
def HasTwoLevelHistoryLaw {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    (μ : Measure Ω) (X : Time → Ω → Row n) (Y : Time → Ω → Row m)
    (link : Row m → Measure (Row n)) : Prop :=
  ∃ K : Kernel (Row m) (Row n), IsMarkovKernel K ∧
    (∀ y ∈ positiveChamber m, K y = link y) ∧
    ∀ t, HasCondDistrib (X t) (fun ω (s : Iic t) => Y s.val ω)
      (K.comap (fun p : Iic t → Row m => p ⟨t, le_rfl⟩) (measurable_pi_apply _)) μ

/-- The same linked pair law identifies the conditional lower row given
the original ambient upper history. The prescribed kernel agrees with the
typed link on the embedded states visited by that upper row. -/
theorem hasCondDistrib_ambientRows_of_linked_pair
    {Ω A B E G : Type*}
    [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace E] [MeasurableSpace G]
    [TopologicalSpace A] [MetrizableSpace A] [BorelSpace A]
    [TopologicalSpace E] [MetrizableSpace E] [BorelSpace E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure A) [IsProbabilityMeasure ν]
    (Q : MarkovSemigroup A) (J : MarkovTransitionFamily B)
    (Λ : Kernel A B) [IsMarkovKernel Λ]
    (e : A → E) (r : E → A) (he : Measurable e) (hr : Measurable r)
    (hLeft : Function.LeftInverse r e)
    (upper : B → A) (hUpper : Measurable upper) (lower : B → G) (hLower : Measurable lower)
    (hSupport : ∀ a, ∀ᵐ z ∂Λ a, upper z = a)
    (hComm : ∀ s t, s ≤ t → Λ ∘ₖ Q.kernel (t-s) = J.kernel s t ∘ₖ Λ)
    (Z : Time → Ω → B) (hZ : ∀ t, Measurable (Z t))
    (hFDD : HasMarkovFiniteDimensionalLaws μ Z (Λ ∘ₘ ν) J)
    (X : Time → Ω → G) (Y : Time → Ω → E) (hX : ∀ t, Measurable (X t))
    (hY : ∀ t, StronglyMeasurable (Y t))
    (hLowerActual : ∀ t, lower ∘ Z t =ᵐ[μ] X t)
    (hUpperActual : ∀ t, e ∘ upper ∘ Z t =ᵐ[μ] Y t)
    (K : Kernel E G) [IsMarkovKernel K]
    (hK : ∀ a, K (e a) = (Λ.map lower) a) (t : Time) :
    HasCondDistrib (X t) (fun ω (s : Iic t) => Y s.val ω)
      (K.comap (fun p : Iic t → E => p ⟨t, le_rfl⟩) (measurable_pi_apply _)) μ := by
  apply hasCondDistrib_of_natural_posterior μ Y hY t (X t) (hX t) K
  intro f hf C hBound
  have hPost := ambient_fibre_posterior_of_ae_observation μ ν Y hY Z hZ upper hUpper
    e he r hr hLeft hUpperActual Q.transitionFamily J Λ hSupport hComm hFDD
    t (f ∘ lower) (hf.comp hLower) C (fun z => hBound (lower z))
  have hComp : (fun ω => f (lower (Z t ω))) =ᵐ[μ] fun ω => f (X t ω) :=
    (hLowerActual t).mono fun _ h => congrArg f h
  have hCE := condExp_congr_ae (m := Filtration.natural Y hY t) hComp
  filter_upwards [hCE, hPost, hUpperActual t] with ω heq hPost hUp
  have hker : K (Y t ω) = (Λ.map lower) (r (Y t ω)) := by
    change e (upper (Z t ω)) = Y t ω at hUp
    rw [← hUp, hLeft]
    exact hK (upper (Z t ω))
  rw [hker, Kernel.map_apply _ hLower, integral_map hLower.aemeasurable hf.aestronglyMeasurable]
  exact heq.symm.trans hPost

end MatrixBMDrift
