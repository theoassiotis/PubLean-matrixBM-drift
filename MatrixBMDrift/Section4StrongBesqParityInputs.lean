module

public import MatrixBMDrift.Section4StrongBesqParityBasis

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory
open InterlacingDiffusions.Multilevel
open InterlacingDiffusions.Stochastic InterlacingDiffusions.Stochastic.ScalarStartLaw

namespace MatrixBMDrift

/-- The original initial array and independent drivers are enough for
the fresh-input and retained-label contracts of the next typed row. -/
theorem section4StrongBesq_adjacent_inputs
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n)
    (D : DiffusionFamily) (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    (hzero : D.IsAdmissibleAt 0) (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    (parameter : ℕ → ℝ) (hrate : StrictMono (gibbsRatePrefix parameter n))
    (hr0 : ∀ i : Fin n, 0 ≤ parameter i.val)
    (hrD : ∀ i : Fin n, D.IsAdmissibleAt (parameter i.val))
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Ω → HalfArray n) (W : Time → Ω → HalfArray n)
    (hZ : Measurable Z) (hW : ∀ t, Measurable (W t))
    (hInd : iIndepFun (fun j : Particle n => fun ω t => W t ω j.1 j.2) P)
    (hFresh : IndepFun Z (fun ω t => W t ω) P)
    (M : Measure (Row n)) [IsProbabilityMeasure M] (hM : M (positiveChamber n)ᶜ = 0)
    (hLaw : P.map Z = gibbsLaw hn D.a D.b D.eigenfunction (gibbsRatePrefix parameter n) M)
    (k : ℕ) (hk : k < 2*n-2) {l u : ℕ}
    (hl : (k+2)/2 = l) (hu : (k+1+2)/2 = u)
    (Y : Time → Ω → HalfArrayRow k) (Q : MarkovSemigroup (Row l))
    (hMarkov : HasMarkovLaw P (fun t ω => halfArrayRowEquiv hl (Y t ω)) Q)
    (hY0 : Y 0 = fun ω => halfArrayRow (Z ω) k)
    (hPath : ∃ read : (HalfArrayRow k × LowerRows HalfArrayRow k) ×
        DriverPrefix (fun j => Time → HalfArrayRow j) k → Time → HalfArrayRow k,
      Measurable read ∧ (fun ω => read ((halfArrayRow (Z ω) k,
        lowerRowsAt (halfArrayRowProcess (fun _ => Z)) 0 k ω),
        driverPrefixAt (halfArrayDriverPath W) k ω)) =ᵐ[P] (fun ω t => Y t ω)) :
    let low := fun t ω => halfArrayRowEquiv hl (Y t ω)
    let up0 := section4Row (fun _ => Z) (k+1) hu 0
    let driver := section4Row W (k+1) hu
    HasAutonomousLowerLaw P low up0 Q ∧
      IndepFun (fun ω => ((fun t => low t ω),up0 ω)) (fun ω t => driver t ω) P := by
  dsimp only
  let X : Time → Ω → HalfArray n := fun _ => Z
  let ξ (j : ℕ) := halfArrayRowProcess X j 0
  let ν₀ := M.map (halfArrayTopRowEquiv hn).symm
  let : IsProbabilityMeasure ν₀ := (Measure.isProbabilityMeasure_map_iff
    (halfArrayTopRowEquiv hn).symm.measurable.aemeasurable).mpr inferInstance
  let : ∀ j, IsMarkovKernel (finiteGibbsLink D parameter n j) :=
    finiteGibbsLink_isMarkovKernel D hI hcoef hzero hentrance parameter hrate hr0 hrD
  have hInit := finiteGibbs_initial_link_product hn D hI hcoef hzero hentrance parameter
    hrate hr0 hrD P X hZ M hM hLaw
  obtain ⟨hWM,hWI,hZW⟩ := halfArrayDriverPaths_contract hn P X W hW hInd hFresh
  obtain ⟨read,hRead,hReadPath⟩ := hPath
  let g := halfArrayRowEquiv hu
  let driverMap (p : Time → HalfArrayRow (k+1)) (t : Time) := g (p t)
  have hDriverMap : Measurable driverMap :=
    Measurable.of_eval fun t => g.measurable.comp (measurable_pi_apply t)
  obtain ⟨_,hAut,hF⟩ := initialGibbs_causal_lower_inputs_reindexed P ξ
    (fun j => (measurable_halfArrayRow j).comp hZ) (finiteGibbsLink D parameter n)
    (2*n-2) ν₀ hInit (halfArrayDriverPath W) (fun j => (hWM j).aemeasurable) hWI hZW
    k hk (halfArrayRowEquiv hl) g driverMap hDriverMap Y Q hMarkov read hRead hReadPath
    (Eventually.of_forall (congrFun hY0))
  exact ⟨hAut,hF.symm.comp measurable_swap measurable_id⟩

end MatrixBMDrift
