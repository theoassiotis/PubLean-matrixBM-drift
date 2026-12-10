module

public import MatrixBMDrift.Section4GeneralSuppliedLaws
public import MatrixBMDrift.Section5RightEdgeGibbs




@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology

namespace MatrixBMDrift

/-- On strict chamber-supported paths the actual interior density identifies
the entire natural Markov law, independently of its exterior completion. -/
theorem HasMarkovLaw.change_semigroup_of_same_interior_density {Ω : Type*}
    [MeasurableSpace Ω] {n : ℕ} {P : Measure Ω} {Z : Time → Ω → Row n}
    {Q Q' : MarkovSemigroup (Row n)} {d : Time → Row n → Row n → ℝ}
    (hZ : HasMarkovLaw P Z Q) (hQ : HasInteriorDensity Q d) (hQ' : HasInteriorDensity Q' d)
    (hSupport : ∀ t, ∀ᵐ ω ∂P, Z t ω ∈ positiveChamber n) : HasMarkovLaw P Z Q' := by
  refine ⟨hZ.1,hZ.2.1,fun s t A C hA hC => (hZ.2.2 s t A C hA hC).trans ?_⟩
  apply lintegral_congr_ae
  rcases eq_or_lt_of_le (show 0 ≤ t from bot_le) with ht | ht
  · subst t
    simpa only [Q.zero,Q'.zero] using Filter.EventuallyEq.rfl
  · filter_upwards [ae_mono (Measure.restrict_le_self (s := A)) (hSupport s)] with ω hω
    rw [(hQ (Z s ω) hω t ht).2.2,(hQ' (Z s ω) hω t ht).2.2]

/-- Proposition 5.10 for general coefficients and the original projected
edge process. Its initial law is the literal right-edge Gibbs pushforward.
Any comparison row with the prescribed interior density and initial mix has
the same full maximum path law; continuous versions also have equal Borel laws. -/
theorem section5RightEdge_general_proposition510 {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] {n : ℕ} (hn : 0 < n)
    (D : DiffusionFamily) (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    (hzero : D.IsAdmissibleAt 0) (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    (rate : Row n) (hr : StrictMono rate) (hr0 : ∀ i, 0 ≤ rate i)
    (hrD : ∀ i, D.IsAdmissibleAt (rate i))
    (hYW : ∀ i, let b := wideDrift D.a D.b (D.eigenfunction (rate i))
      YamadaWatanabe D.a b ∧ YamadaWatanabe D.a (fun x => deriv D.a x-b x))
    (dualP : ℝ → Time → ℝ → ℝ → ℝ)
    (hDual : ∀ i, IsKilledDualDensity D.a (wideDrift D.a D.b (D.eigenfunction (rate i)))
      (dualP (rate i)))
    (M : Measure (Row n)) [IsProbabilityMeasure M] (hM : M (positiveChamber n)ᶜ = 0)
    (P : Measure Ω) (X W Kplus Kminus : Time → Ω → HalfArray n)
    (hInit : P.map (X 0) = gibbsLaw hn D.a D.b D.eigenfunction rate M)
    (hRef : IsReflectedHalfArray P X W Kplus Kminus D.a
      (levelDrift D.a D.b D.eigenfunction rate)) :
    ∃ Q : MarkovSemigroup (Row n),
      P.map (fun ω => topRow hn (X 0 ω)) = M ∧
      HasMarkovLaw P (fun t ω => topRow hn (X t ω)) Q ∧
      HasInteriorDensity Q (generalConditionedDensity D.eigenfunction D.p rate) ∧
      P.map (fun ω => section5RightEdge (X 0 ω)) =
        (gibbsLaw hn D.a D.b D.eigenfunction rate M).map section5RightEdge ∧
      ∀ (R : Measure Ξ) (Y : Time → Ξ → Row n) (Q' : MarkovSemigroup (Row n)),
        HasMarkovLaw R Y Q' →
        HasInteriorDensity Q' (generalConditionedDensity D.eigenfunction D.p rate) →
        R.map (Y 0) = M →
        (P.map (fun ω t => section5RightEdge (X t ω) (topLevel hn)) =
          R.map (fun ω t => section5RowMaximum hn (Y t ω))) ∧
        ((∀ᵐ ω ∂R, Continuous (fun t => Y t ω)) →
          ∃ (F : Ω → C(Time,ℝ)) (G : Ξ → C(Time,ℝ)),
            Measurable F ∧ Measurable G ∧
            (∀ᵐ ω ∂P, ∀ t, F ω t = section5RightEdge (X t ω) (topLevel hn)) ∧
            (∀ᵐ ω ∂R, ∀ t, G ω t = section5RowMaximum hn (Y t ω)) ∧
            P.map F = R.map G) := by
  let : IsProbabilityMeasure P := hRef.1
  obtain ⟨Q,_,hTop,hDensity,_,_⟩ := section4General_supplied_array_law_of_rate
    hn D hI hcoef hzero hentrance rate hr hr0 hrD hYW dualP hDual
    P X W Kplus Kminus hRef M hM hInit
  have hTopInit := section5RightEdge_gibbs_top_initial hn D hI hcoef hzero hentrance
    rate hr hr0 hrD M hM hRef.2.2.1 hInit
  refine ⟨Q,hTopInit,hTop,hDensity,section5RightEdge_initial_map hRef.2.2.1 hInit,?_⟩
  intro R Y Q' hY hDensity' hYInit
  have hSameInit := hTopInit.trans hYInit.symm
  have hTop' := hTop.change_semigroup_of_same_interior_density hDensity hDensity' fun s =>
    hRef.2.2.2.2.2.2.2.1.mono fun _ hω => topRow_mem_positiveChamber hn (hω.1 s).1
  exact ⟨section5RightEdge_final_maximum_pathLaw_of_reflected hn hRef hTop' hY hSameInit,
    fun hYC => section5RightEdge_final_maximum_continuousPathLaw hn hRef hTop' hY hSameInit hYC⟩

end MatrixBMDrift
