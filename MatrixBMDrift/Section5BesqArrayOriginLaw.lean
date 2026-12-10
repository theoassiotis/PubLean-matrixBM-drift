module

public import MatrixBMDrift.Section5BesqArrayOriginTails
public import MatrixBMDrift.Section5BesqArrayLaw

/-! Whole-path compatibility of the actual Gibbs-started full arrays and
their continuous extension through the all-zero state. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw PositiveTimePathLaw

namespace MatrixBMDrift

/-- The actual Gibbs start, reflected equation and continuous positions
on the original finite Brownian product space. -/
structure BesqGibbsArrayTail {n : ℕ} (hn : 0 < n) (δ : ℝ) (μ : ClosedChamber n)
    (a : PositiveTime) where
  measure : Measure (BesqGibbsArraySample n)
  position : Time → BesqGibbsArraySample n → HalfArray n
  driver : Time → BesqGibbsArraySample n → HalfArray n
  lowerPush : Time → BesqGibbsArraySample n → HalfArray n
  upperPush : Time → BesqGibbsArraySample n → HalfArray n
  initial_law : measure.map (position 0) = besqZeroEntranceGibbs hn δ μ a.val
  reflected : IsReflectedHalfArray measure position driver lowerPush upperPush (fun z => 2*z)
    (levelDrift (fun z => 2*z) (fun _ => δ) (besselPhi (δ/2-1)) (fun i => μ.val i/2))
  path : BesqGibbsArraySample n → C(Time,HalfArray n)
  measurable_path : Measurable path
  path_ae : ∀ᵐ z ∂measure, ∀ t, path z t = position t z

/-- Each positive Gibbs time has a concrete full array and a measurable
continuous record on the same probability basis. -/
theorem nonempty_besqGibbsArrayTail {n : ℕ} (hn : 0 < n)
    (δ : ℝ) (hδ : 2 ≤ δ) (μ : ClosedChamber n) (hμ : StrictMono μ.val) (a : PositiveTime) :
    Nonempty (BesqGibbsArrayTail hn δ μ a) := by
  obtain ⟨P,X,W,L,U,h0,hRef⟩ := exists_besq_gibbs_entrance_solution hn δ hδ μ hμ a
  have hX (t : Time) : Measurable (X t) := (hRef.2.2.2.2.2.2.1 t).1.mono
    (sup_le (naturalPast_le W hRef.2.1 t) hRef.2.2.1.comap_le) le_rfl
  obtain ⟨f,hf,hread⟩ := exists_measurable_continuous_path_of_eval P X hX
    (hRef.2.2.2.2.2.2.2.1.mono fun _ h => h.2.1)
  exact ⟨⟨P,X,W,L,U,h0,hRef,f,hf,hread⟩⟩

/-- Shift to a later Gibbs time by comparing the actual restarted
solution with the actual later strong solution. The input here is a
restart of the reflected equation, not an equality of path laws. -/
theorem BesqGibbsArrayTail.shift_law_of_restart {n : ℕ} {hn : 0 < n}
    {δ : ℝ} (hδ : 2 ≤ δ) {μ : ClosedChamber n} (hμ : StrictMono μ.val)
    {a b : PositiveTime} (hab : a.val ≤ b.val)
    (A : BesqGibbsArrayTail hn δ μ a) (B : BesqGibbsArrayTail hn δ μ b)
    {X W L U : Time → BesqGibbsArraySample n → HalfArray n}
    (hRef : IsReflectedHalfArray A.measure X W L U (fun z => 2*z)
      (levelDrift (fun z => 2*z) (fun _ => δ) (besselPhi (δ/2-1)) (fun i => μ.val i/2)))
    (hRestart : ∀ᵐ z ∂A.measure, ∀ t, X t z = A.position (b.val-a.val+t) z) :
    (A.measure.map A.path).map (shift (b.val-a.val)) = B.measure.map B.path := by
  have h0 : A.measure.map (X 0) = B.measure.map (B.position 0) := by
    have hAt := hRestart.mono fun z h => by simpa only [add_zero] using h 0
    rw [Measure.map_congr hAt, B.initial_law,
      proposition57_besq_zero hn δ hδ μ hμ A.measure A.position A.driver A.lowerPush A.upperPush
        a.val (b.val-a.val) a.property A.initial_law A.reflected,
      add_tsub_cancel_of_le hab]
    rfl
  have hRec : ∀ᵐ z ∂A.measure, ∀ t, shift (b.val-a.val) (A.path z) t = X t z := by
    filter_upwards [A.path_ae,hRestart] with z hp hx t
    exact (hp _).trans (hx t).symm
  rw [Measure.map_map (measurable_shift _) A.measurable_path]
  exact wideBesq_supplied_array_continuousPathLaw_eq hn δ hδ μ hRef B.reflected h0
    ((measurable_shift _).comp A.measurable_path) B.measurable_path hRec B.path_ae

/-- Compatible Gibbs tails retain their original reflected solutions and
their exact full path laws after the measurable attachment of zero. -/
theorem exists_besq_halfArray_origin_actual_tails_of_restart
    {n : ℕ} (hn : 0 < n) (δ : ℝ) (hδ : 2 ≤ δ) (μ : ClosedChamber n) (hμ : StrictMono μ.val)
    {S : Set (Row n)} {K : Kernel S C(Time,Row n)} {Q : MarkovSemigroup (Row n)}
    (origin : BesqOriginalOriginPathLaw (δ/2-1) μ S K Q)
    (hQ : HasInteriorDensity Q (driftSpectralDensity (δ/2-1) μ.val))
    (restart : ∀ (a : PositiveTime) (A : BesqGibbsArrayTail hn δ μ a) (s : Time),
      ∃ (X W L U : Time → BesqGibbsArraySample n → HalfArray n),
        IsReflectedHalfArray A.measure X W L U (fun z => 2*z)
          (levelDrift (fun z => 2*z) (fun _ => δ) (besselPhi (δ/2-1)) (fun i => μ.val i/2)) ∧
        (∀ᵐ z ∂A.measure, ∀ t, X t z = A.position (s+t) z)) :
    ∃ (P : Measure C(Time,HalfArray n)) (A : ∀ a : PositiveTime, BesqGibbsArrayTail hn δ μ a),
      IsProbabilityMeasure P ∧ (∀ᵐ p ∂P, p 0 = 0 ∧ ∀ t : PositiveTime, InHalfArray (p t.val)) ∧
      (∀ a, P.map (restrict a ∘ puncture) = (A a).measure.map (A a).path) ∧
      (∀ a : PositiveTime, P.map (fun p => p a.val) = besqZeroEntranceGibbs hn δ μ a.val) ∧
      P.map (fun q => (topRowContinuousMap hn).comp q) = origin.punctured.map origin.attach := by
  let A (a : PositiveTime) := Classical.choice (nonempty_besqGibbsArrayTail hn δ hδ μ hμ a)
  let M (a : PositiveTime) := (A a).measure.map (A a).path
  have hM (a : PositiveTime) := besq_gibbs_entrance_record_laws hn δ hδ μ hμ Q hQ a
    (A a).initial_law (A a).reflected (A a).path (A a).measurable_path (A a).path_ae
  have hCons (a b : PositiveTime) (hab : a.val ≤ b.val) :
      (M a).map (shift (b.val-a.val)) = M b := by
    obtain ⟨X,W,L,U,hEq,hPath⟩ := restart a (A a) (b.val-a.val)
    exact (A a).shift_law_of_restart hδ hμ hab (B := A b) hEq hPath
  obtain ⟨P,hP,hPath,hTails,hMarg,hTop⟩ := exists_besq_halfArray_origin_of_gibbs_tails hn δ μ
    origin M (fun a => (hM a).1) hCons (fun a => (hM a).2.1) (fun a => by
      simpa only [add_zero] using (hM a).2.2.1 0) (fun a => (hM a).2.2.2)
  exact ⟨P,A,hP,hPath,hTails,hMarg,hTop⟩

end MatrixBMDrift
