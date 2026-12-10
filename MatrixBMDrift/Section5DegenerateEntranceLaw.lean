module

public import MatrixBMDrift.Section5DegenerateEntrance
public import MatrixBMDrift.Section5DegenerateArrayStrongChainLaw

/-! The canonical law-level family in Remark 5.8, with exact probability,
top marginal, strict support, and actual strong supplied dynamics.
The singular top entrance law remains the source's explicit assumption (E). -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open InterlacingDiffusions InterlacingDiffusions.Stochastic
namespace MatrixBMDrift

/-- Canonical positive-time full-array laws obtained from the assumed
degenerate top entrance family by the actual normalized Gibbs kernel. -/
def degenerateGibbsEntranceLaw {a b : ℝ → ℝ}
    (R : ScalarDiffusionRegularOn a b (Ioi 0)) (hBoundary : EntranceZeroNaturalInfinity a b)
    (n : ℕ) (M : Time → Measure (Row (n+1))) (t : Time) : Measure (HalfArray (n+1)) :=
  degenerateArrayGibbsLaw R hBoundary (by omega) (M t)

/-- The full normalized Gibbs law has its literal prescribed strict top law. -/
theorem degenerateArrayGibbsLaw_top_marginal
    {a b : ℝ → ℝ} (R : ScalarDiffusionRegularOn a b (Ioi 0))
    (hBoundary : EntranceZeroNaturalInfinity a b) {n : ℕ} (hn : 0<n)
    (M : Measure (Row n)) (hM : M (positiveChamber n)ᶜ=0) :
    (degenerateArrayGibbsLaw R hBoundary hn M).map (topRow hn) = M := by
  change (M.bind (degenerateArrayGibbsKernel R hBoundary hn)).map (topRow hn) = M
  rw [Measure.map_bind (Kernel.aemeasurable _) (measurable_topRow hn).aemeasurable]
  have hK (z : Row n) (hz : z ∈ positiveChamber n) :
      (degenerateArrayGibbsKernel R hBoundary hn z).map (topRow hn) = Measure.dirac z := by
    rw [Measure.map_congr ((degenerateArrayGibbsKernel_support R hBoundary hn z hz).mono fun x hx => hx.2)]
    simp
  calc
    _ = M.bind (Measure.dirac : Row n → Measure (Row n)) := by
      apply Measure.bind_congr_right
      filter_upwards [show ∀ᵐ z ∂M, z∈positiveChamber n from ae_iff.mpr hM] with z hz
      exact hK z hz
    _ = M := Measure.bind_dirac

/-- The canonical entrance family is a probability with its exact top
entrance law and strict physical interlacing support at every positive time. -/
theorem degenerateGibbsEntranceLaw_probability_top_support
    {a b : ℝ → ℝ} (R : ScalarDiffusionRegularOn a b (Ioi 0))
    (hBoundary : EntranceZeroNaturalInfinity a b) (n : ℕ)
    (M : Time → Measure (Row (n+1)))
    (hE : IsStrictChamberEntranceLaw M (degenerateArrayPrimalSemigroup R hBoundary n))
    (t : Time) (ht : 0<t) :
    IsProbabilityMeasure (degenerateGibbsEntranceLaw R hBoundary n M t) ∧
    (degenerateGibbsEntranceLaw R hBoundary n M t).map (topRow (by omega)) = M t ∧
    ∀ᵐ z ∂degenerateGibbsEntranceLaw R hBoundary n M t, InHalfArray z := by
  obtain ⟨hProb,hSupp,_⟩ := hE t ht
  letI : IsProbabilityMeasure (M t) := hProb
  refine ⟨?_,degenerateArrayGibbsLaw_top_marginal R hBoundary (by omega) (M t) hSupp,?_⟩
  · unfold degenerateGibbsEntranceLaw degenerateArrayGibbsLaw
    infer_instance
  · exact degenerateArrayGibbsLaw_support R hBoundary (by omega) (M t) hSupp

/-- The canonical family satisfies precisely the fixed-time entrance
identity of Remark 5.8 for every actual supplied reflected realization. -/
theorem degenerateGibbsEntranceLaw_evolution
    {Ω : Type*} [MeasurableSpace Ω] (n : ℕ)
    {a b : ℝ → ℝ} (R : ScalarDiffusionRegularOn a b (Ioi 0))
    (hBoundary : EntranceZeroNaturalInfinity a b)
    (hYW : YamadaWatanabe a b) (hYWD : YamadaWatanabe a (fun z => deriv a z-b z))
    (M : Time → Measure (Row (n+1)))
    (hE : IsStrictChamberEntranceLaw M (degenerateArrayPrimalSemigroup R hBoundary n))
    (P : Measure Ω) (X W LP UP : Time → Ω → HalfArray (n+1))
    (t s : Time) (ht : 0<t)
    (hInit : P.map (X 0) = degenerateGibbsEntranceLaw R hBoundary n M t)
    (hRef : IsReflectedHalfArray P X W LP UP a (degenerateArrayDrift a b)) :
    P.map (X s) = degenerateGibbsEntranceLaw R hBoundary n M (t+s) :=
  remark58_degenerate n R hBoundary hYW hYWD M hE P X W LP UP t s ht hInit hRef

/-- A positive-time entrance law can be realized by the actual strong
array on every supplied Brownian basis carrying an independent initial
array with the canonical Gibbs distribution. No reflected-solution
existence premise is used. -/
theorem exists_degenerateGibbsEntrance_strong_array
    {Ω : Type*} [MeasurableSpace Ω] (n : ℕ)
    {a b : ℝ → ℝ} (R : ScalarDiffusionRegularOn a b (Ioi 0))
    (hBoundary : EntranceZeroNaturalInfinity a b)
    (hYW : YamadaWatanabe a b) (hYWD : YamadaWatanabe a (fun z => deriv a z-b z))
    (M : Time → Measure (Row (n+1)))
    (hE : IsStrictChamberEntranceLaw M (degenerateArrayPrimalSemigroup R hBoundary n))
    (t : Time) (ht : 0<t)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Ω → HalfArray (n+1)) (W : Time → Ω → HalfArray (n+1))
    (hZ : Measurable Z) (hW : ∀ s, Measurable (W s))
    (hB : ∀ j : Particle (n+1), IsBrownianReal (fun s ω => W s ω j.1 j.2) P)
    (hInd : iIndepFun (fun j : Particle (n+1) => fun ω s => W s ω j.1 j.2) P)
    (hFresh : IndepFun Z (fun ω s => W s ω) P)
    (hLaw : P.map Z = degenerateGibbsEntranceLaw R hBoundary n M t) :
    ∃ X LP UP : Time → Ω → HalfArray (n+1),
      X 0=Z ∧ IsReflectedHalfArray P X W LP UP a (degenerateArrayDrift a b) ∧
      HasMarkovLaw P (fun s ω => topRow (by omega) (X s ω))
        (degenerateArrayPrimalSemigroup R hBoundary n) ∧
      ∀ s, P.map (X s) = degenerateGibbsEntranceLaw R hBoundary n M (t+s) := by
  obtain ⟨hProb,hSupp,hCons⟩ := hE t ht
  letI : IsProbabilityMeasure (M t) := hProb
  obtain ⟨X,LP,UP,hX0,hRef,hTop,_hDensity,hFull⟩ :=
    exists_degenerateStrong_original_array_with_gibbs_law n R hBoundary hYW hYWD
      P Z W hZ hW hB hInd hFresh (M t) hSupp hLaw
  refine ⟨X,LP,UP,hX0,hRef,hTop,fun s => ?_⟩
  simpa only [hCons s,degenerateGibbsEntranceLaw] using hFull s

end MatrixBMDrift
