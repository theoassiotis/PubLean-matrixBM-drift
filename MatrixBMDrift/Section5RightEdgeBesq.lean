module

public import MatrixBMDrift.Section5RightEdgeGibbs
public import MatrixBMDrift.BesqTheorem17

/-! End-to-end BESQ specialization of §5.3, Proposition 5.10. The common
top-row semigroup is obtained from the proved Theorem 1.7 on the supplied
reflected array, rather than assumed. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology

namespace MatrixBMDrift

private theorem HasMarkovLaw.of_same_interior_density {Ω : Type*}
    [MeasurableSpace Ω] {n : ℕ} {P : Measure Ω} {Z : Time → Ω → Row n}
    {Q Q' : MarkovSemigroup (Row n)} {d : Time → Row n → Row n → ℝ}
    (hZ : HasMarkovLaw P Z Q) (hQ : HasInteriorDensity Q d) (hQ' : HasInteriorDensity Q' d)
    (hSupport : ∀ t, ∀ᵐ ω ∂P, Z t ω ∈ positiveChamber n) : HasMarkovLaw P Z Q' := by
  refine ⟨hZ.1,hZ.2.1,fun s t A D hA hD => (hZ.2.2 s t A D hA hD).trans ?_⟩
  apply lintegral_congr_ae
  rcases eq_or_lt_of_le (show 0 ≤ t from bot_le) with ht | ht
  · subst t
    simpa only [Q.zero,Q'.zero] using Filter.EventuallyEq.rfl
  · filter_upwards [ae_mono (Measure.restrict_le_self (s := A)) (hSupport s)] with ω hω
    rw [(hQ (Z s ω) hω t ht).2.2,(hQ' (Z s ω) hω t ht).2.2]

/-- BESQ Proposition 5.10 for the original array. There exists the actual
spectral top-row semigroup from Theorem 1.7. Any comparison process with
that interior density and initial law `M` has maximum path equal in distribution
to the final coordinate of the actual right edge. For continuous comparison
paths the equality is on the Borel space of continuous paths as well. -/
theorem section5RightEdge_besq_proposition510 {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] {n : ℕ} (hn : 0 < n)
    (δ : ℝ) (μ : ClosedChamber n) (hδ : 2 ≤ δ) (hμ : StrictMono μ.val)
    (M : Measure (Row n)) [IsProbabilityMeasure M] (hM : M (positiveChamber n)ᶜ = 0)
    (P : Measure Ω) (X W Kplus Kminus : Time → Ω → HalfArray n)
    (hInit : P.map (X 0) = gibbsLaw hn (fun z => 2*z) (fun _ => δ)
      (besselPhi (δ/2-1)) (fun i => μ.val i/2) M)
    (hRef : IsReflectedHalfArray P X W Kplus Kminus (fun z => 2*z)
      (levelDrift (fun z => 2*z) (fun _ => δ) (besselPhi (δ/2-1)) (fun i => μ.val i/2))) :
    ∃ Q : MarkovSemigroup (Row n),
      P.map (fun ω => topRow hn (X 0 ω)) = M ∧
      HasMarkovLaw P (fun t ω => topRow hn (X t ω)) Q ∧
      HasInteriorDensity Q (driftSpectralDensity (δ/2-1) μ.val) ∧
      P.map (fun ω => section5RightEdge (X 0 ω)) =
        (gibbsLaw hn (fun z => 2*z) (fun _ => δ) (besselPhi (δ/2-1))
          (fun i => μ.val i/2) M).map section5RightEdge ∧
      ∀ (R : Measure Ξ) (Y : Time → Ξ → Row n) (Q' : MarkovSemigroup (Row n)),
        HasMarkovLaw R Y Q' → HasInteriorDensity Q' (driftSpectralDensity (δ/2-1) μ.val) →
        R.map (Y 0) = M →
        (P.map (fun ω t => section5RightEdge (X t ω) (topLevel hn)) =
          R.map (fun ω t => section5RowMaximum hn (Y t ω))) ∧
        ((∀ᵐ ω ∂R, Continuous (fun t => Y t ω)) →
          ∃ (F : Ω → C(Time,ℝ)) (G : Ξ → C(Time,ℝ)),
            Measurable F ∧ Measurable G ∧
            (∀ᵐ ω ∂P, ∀ t, F ω t = section5RightEdge (X t ω) (topLevel hn)) ∧
            (∀ᵐ ω ∂R, ∀ t, G ω t = section5RowMaximum hn (Y t ω)) ∧
            P.map F = R.map G) := by
  obtain ⟨Q,hTopInit,hTop,hDensity⟩ := theorem17 (Ω := Ω) n hn δ μ hδ hμ
    M P X W Kplus Kminus inferInstance hM hInit hRef
  refine ⟨Q,hTopInit,hTop,hDensity,section5RightEdge_initial_map hRef.2.2.1 hInit,?_⟩
  intro R Y Q' hY hDensity' hYInit
  have hSameInit := hTopInit.trans hYInit.symm
  have hTop' := hTop.of_same_interior_density hDensity hDensity' fun s =>
    hRef.2.2.2.2.2.2.2.1.mono fun _ hω => topRow_mem_positiveChamber hn (hω.1 s).1
  exact ⟨section5RightEdge_final_maximum_pathLaw_of_reflected hn hRef hTop' hY hSameInit,
    fun hYC => section5RightEdge_final_maximum_continuousPathLaw hn hRef hTop' hY hSameInit hYC⟩

end MatrixBMDrift
