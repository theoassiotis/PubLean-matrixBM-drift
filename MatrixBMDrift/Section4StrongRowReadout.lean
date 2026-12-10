module

public import MatrixBMDrift.Section4StrongRow
public import MatrixBMDrift.ReflectedItoCompatibility
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelOriginalRowCanonicalData
public import InterlacingDiffusions.Reflection.TwoWallUniqueness
import Mathlib.Tactic

/-! Original row prefixes imply the paper's literal regulator and uniform
left-sum formulations on the original probability space. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions InterlacingDiffusions.Analysis
open InterlacingDiffusions.Stochastic InterlacingDiffusions.Stochastic.ScalarStartLaw
open MatrixBougerol.InitiallyKnownItoReversal MatrixBougerol.CanonicalItoLeftSum

namespace MatrixBMDrift

/-- Literal Stieltjes support gives the interval-constancy regulator
condition, including a zero regulator at an absent wall. -/
theorem isWallRegulator_of_stieltjes_contact
    {κ : Type*} (index : Option κ) (position K : Time → ℝ) (wall : κ → Time → ℝ)
    (R : StieltjesFunction Time) (hC : Continuous (R : Time → ℝ)) (h0 : R 0=0)
    (hRead : ∀ t, R t=K t)
    (hContact : ∀ᵐ t ∂R.measure, ∃ r, index=some r ∧ position t=wall r t) :
    IsWallRegulator position (index.map wall) K := by
  have hKR : K=(R : Time → ℝ) := funext fun t => (hRead t).symm
  rw [hKR]
  refine ⟨h0,hC,R.mono,?_,?_⟩
  · intro hNone t
    have hIndex : index=none := by simpa only [Option.map_eq_none_iff] using hNone
    have hNo : R.measure univ=0 := by
      have hFalse : ∀ᵐ t ∂R.measure, False := hContact.mono fun _ ⟨r,hr,_⟩ => by simp [hIndex] at hr
      simpa only [ae_iff,not_false_eq_true,Set.ofPred_true] using hFalse
    have hI : R.measure (Ioc 0 t)=0 := measure_mono_null (subset_univ _) hNo
    exact (Reflection.stieltjes_eq_of_measure_Ioc_zero R bot_le hI).symm.trans h0
  · intro b hb s t hst hAway
    obtain ⟨r,hr,hb⟩ := Option.mem_map.mp hb
    have hIndex : index=some r := hr
    have hMeasure : R.measure (Ioc s t)=0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hContact] with u hu hIn
      obtain ⟨r',hr',he⟩ := hu
      have hrr : r'=r := Option.some.inj (hr'.symm.trans hIndex)
      subst r'
      exact hAway u ⟨hIn.1.le,hIn.2⟩ (he.trans (congrFun hb u))
    exact (Reflection.stieltjes_eq_of_measure_Ioc_zero R hst hMeasure).symm

private theorem ae_isWallRegulator_of_countable_prefixes
    {Ω κ : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (index : Option κ) (X K : Time → Ω → ℝ) (Y : Time → Ω → κ → ℝ)
    (R : ℕ → Ω → StieltjesFunction Time)
    (hContinuous : ∀ᵐ ω ∂P, Continuous (R 0 ω : Time → ℝ))
    (hZero : ∀ᵐ ω ∂P, R 0 ω 0=0)
    (hRead : ∀ j, ∀ᵐ ω ∂P, ∀ t, R j ω t=K t ω)
    (hContact : ∀ j, ∀ᵐ ω ∂P, ∀ᵐ t ∂(R j ω).measure.restrict (Iic (j : Time)),
      ∃ r, index=some r ∧ X t ω=Y t ω r) :
    ∀ᵐ ω ∂P, IsWallRegulator (fun t => X t ω)
      (index.map fun r t => Y t ω r) (fun t => K t ω) := by
  filter_upwards [hContinuous,hZero,ae_all_iff.mpr hRead,ae_all_iff.mpr hContact]
    with ω hc h0 hr hContact
  apply isWallRegulator_of_stieltjes_contact index _ _ _ (R 0 ω) hc h0 (hr 0)
  have hLocal (j : ℕ) : ∀ᵐ t ∂(R 0 ω).measure.restrict (Iic (j : Time)),
      ∃ r, index=some r ∧ X t ω=Y t ω r := by
    have hR : R j ω=R 0 ω := by
      ext t
      exact (hr j t).trans (hr 0 t).symm
    simpa only [hR] using hContact j
  have hAll : ∀ᵐ t ∂(R 0 ω).measure, ∀ j : ℕ, t ∈ Iic (j : Time) →
      ∃ r, index=some r ∧ X t ω=Y t ω r :=
    ae_all_iff.mpr fun j => (ae_restrict_iff' measurableSet_Iic).mp (hLocal j)
  filter_upwards [hAll] with t ht
  apply ht ⌈(t : ℝ)⌉₊
  exact_mod_cast Nat.le_ceil (t : ℝ)

variable {Ω ι : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ι → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
  {σ a b : ℝ → ℝ} {I : Set ℝ} {n : ℕ}
  {w : InterlacingWallIndices ι (Fin (n+1))} {ξ : Ω → ι → ℝ}
  {Y : ℝ≥0 → Ω → Fin (n+1) → ℝ}

namespace Section4StrongRow

/-- The two original named pushes satisfy the exact interval-contact
definition used in the paper, simultaneously at every coordinate. -/
theorem wallRegulators (U : Section4StrongRow P B hB ℱ hBa hind σ b I w ξ Y) :
    ∀ᵐ ω ∂P, ∀ i,
      IsWallRegulator (fun t => U.path t ω i)
        ((w.lower i).map fun r t => Y t ω r) (fun t => U.lowerPush t ω i) ∧
      IsWallRegulator (fun t => U.path t ω i)
        ((w.upper i).map fun r t => Y t ω r) (fun t => U.upperPush t ω i) := by
  choose Q hAdapt hRead using fun j : ℕ => U.originalPrefix (fun _ => (j : Time))
  have hL (i : ι) : ∀ᵐ ω ∂P, IsWallRegulator (fun t => U.path t ω i)
      ((w.lower i).map fun r t => Y t ω r) (fun t => U.lowerPush t ω i) := by
    apply ae_isWallRegulator_of_countable_prefixes P (w.lower i)
      (fun t ω => U.path t ω i) (fun t ω => U.lowerPush t ω i) Y
      (fun j ω => ((Q j).equation i).lowerPush ω)
      ((Q 0).equation i).continuous_lower ((Q 0).equation i).lower_zero
      (fun j => (hRead j).mono fun _ h t => (h t i).1)
    intro j
    exact ((Q j).lower_contact i).mono fun _ h => h.mono fun t ht => by
      rcases ht with hr | ⟨e,_,he,_⟩
      · exact hr
      · cases he
  have hU (i : ι) : ∀ᵐ ω ∂P, IsWallRegulator (fun t => U.path t ω i)
      ((w.upper i).map fun r t => Y t ω r) (fun t => U.upperPush t ω i) := by
    apply ae_isWallRegulator_of_countable_prefixes P (w.upper i)
      (fun t ω => U.path t ω i) (fun t ω => U.upperPush t ω i) Y
      (fun j ω => ((Q j).equation i).upperPush ω)
      ((Q 0).equation i).continuous_upper ((Q 0).equation i).upper_zero
      (fun j => (hRead j).mono fun _ h t => (h t i).2)
    intro j
    exact ((Q j).upper_contact i).mono fun _ h => h.mono fun t ht => by
      rcases ht with hr | ⟨e,_,he,_⟩
      · exact hr
      · cases he
  exact ae_all_iff.mpr fun i => (hL i).and (hU i)

/-- The original coefficient equation implies convergence of the paper's
literal uniform left sums to its literal drift/push compensator. -/
theorem itoSum_tendstoInMeasure
    (U : Section4StrongRow P B hB ℱ hBa hind (fun z => Real.sqrt (2*a z)) b I w ξ Y)
    (i : ι) (T : Time) :
    TendstoInMeasure P
      (itoSum (fun t ω => Real.sqrt (2*a (U.path t ω i))) (B i) T) atTop
      (fun ω => U.path T ω i-U.path 0 ω i-
        (∫ s in (0 : ℝ)..(T : ℝ), b (U.path (Real.toNNReal s) ω i))-
          U.lowerPush T ω i+U.upperPush T ω i) := by
  obtain ⟨Q⟩ := U.equation (fun _ => T)
  have hPhysical := Q.physical_equation i
  let E := Q.equation i
  have hLeft (m : ℕ) : randomLeftSum (B i) E.noise T m =ᵐ[P]
      itoSum (fun t ω => Real.sqrt (2*a (U.path t ω i))) (B i) T m := by
    rw [itoSum_eq_randomLeftSum]
    filter_upwards [hPhysical] with ω h
    simp only [randomLeftSum,simpleItoSum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [(h _ (uniformItoTime_le T m j (Nat.le_of_lt (Finset.mem_range.mp hj)))).1]
  have hRight : continuousLocalIto (hB i) ℱ (hBa i) (hind i)
      E.noise E.noise_adapted E.noise_continuous T =ᵐ[P]
      (fun ω => U.path T ω i-U.path 0 ω i-
        (∫ s in (0 : ℝ)..(T : ℝ), b (U.path (Real.toNNReal s) ω i))-
          U.lowerPush T ω i+U.upperPush T ω i) := by
    filter_upwards [hPhysical] with ω h
    rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ (T : ℝ))]
    have he := (h T le_rfl).2
    dsimp only [E]
    linarith
  exact (continuousLocalIto_leftSum_tendstoInMeasure (hB i) ℱ (hBa i) (hind i)
    E.noise E.noise_adapted E.noise_continuous T).congr hLeft hRight

end Section4StrongRow

/-- Once the finite-dimensional row geometry and literal raw causal
measurability have been supplied, the original bundle satisfies the full
paper definition on the same probability space and Brownian drivers. -/
theorem Section4StrongRow.isReflectedAbove
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {m n : ℕ} {B : Fin m → Time → Ω → ℝ}
    {hB : ∀ i, IsBrownianReal (B i) P} {ℱ : Filtration Time mΩ}
    {hBa : ∀ i, StronglyAdapted ℱ (B i)}
    {hind : ∀ i s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
    {a b : ℝ → ℝ} {I : Set ℝ} {w : InterlacingWallIndices (Fin m) (Fin (n+1))}
    {ξ : Ω → Fin m → ℝ} {Y : Time → Ω → Fin (n+1) → ℝ}
    (U : Section4StrongRow P B hB ℱ hBa hind (fun z => Real.sqrt (2*a z)) b I w ξ Y)
    (hYA : StronglyAdapted ℱ Y)
    (hDriverInd : iIndepFun (fun i ω t => B i t ω) P)
    (hFresh : IndepFun (fun ω => ((fun t => Y t ω),U.path 0 ω))
      (fun ω t i => B i t ω) P)
    (hRaw : ∀ t,
      let F := naturalPast Y t ⊔ naturalPast (fun t ω i => B i t ω) t ⊔
        MeasurableSpace.comap (U.path 0) inferInstance
      Measurable[F] (U.path t) ∧ Measurable[F] (U.lowerPush t) ∧ Measurable[F] (U.upperPush t))
    (hPositive : ∀ᵐ ω ∂P, ∀ t, weakPositiveRow (U.path t ω)) :
    IsReflectedAbove P Y U.path (fun t ω i => B i t ω) U.lowerPush U.upperPush
      a b w.lower w.upper := by
  have hInc := MultilevelOriginalRowPrefix.allTime_ranked_incidence
    (fun T => U.equation (fun _ => T))
  refine ⟨?_,((U.adapted 0).mono (ℱ.le 0)).measurable,hB,hDriverInd,hFresh,hRaw,?_,?_⟩
  · intro t
    exact ⟨((hYA t).mono (ℱ.le t)).measurable,
      Measurable.of_eval fun i => ((hBa i t).mono (ℱ.le t)).measurable⟩
  · filter_upwards [U.continuous,hPositive,U.wallRegulators,hInc] with ω hc hp hr hi
    refine ⟨hc,hp,fun i => ⟨?_,?_,(hr i).1,(hr i).2⟩⟩
    · intro j hj t
      exact (hi t).1 i j hj
    · intro j hj t
      exact (hi t).2 i j hj
  · intro i t
    exact U.itoSum_tendstoInMeasure i t

end MatrixBMDrift
