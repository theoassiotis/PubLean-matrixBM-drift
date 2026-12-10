module

public import MatrixBMDrift.Section5DegenerateArrayMain
public import MatrixBMDrift.Section5GeneralRightEdge

/-! The degenerate right-edge analogue of Proposition 5.10 (Remark 5.12).
The physical drift is the literal alternating unperturbed drift; no strict
spectral schedule or confluent determinant premise is introduced. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
open InterlacingDiffusions InterlacingDiffusions.Stochastic
namespace MatrixBMDrift

/-- Literal degenerate right-edge equation on the original supplied basis.
The predecessor is the true lower wall, the upper push vanishes, and the
selected motions are the original independent Brownian drivers. -/
theorem section5RightEdge_degenerate_dynamics
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {P : Measure Ω}
    {X W Kplus Kminus : Time → Ω → HalfArray n} {a b : ℝ → ℝ}
    (hRef : IsReflectedHalfArray P X W Kplus Kminus a (degenerateArrayDrift a b)) :
    ((∀ k, IsBrownianReal (fun t ω => section5RightEdge (W t ω) k) P) ∧
      iIndepFun (fun (k : Level n) ω t => section5RightEdge (W t ω) k) P ∧
      IndepFun (fun ω => section5RightEdge (X 0 ω))
        (fun ω t => section5RightEdge (W t ω)) P) ∧
    (∀ᵐ ω ∂P, Continuous (fun t => section5RightEdge (X t ω)) ∧
      (∀ t, section5RightEdge (X t ω)∈closedChamber (2*n-1)) ∧
      ∀ k : Level n,
        IsWallRegulator (fun t => section5RightEdge (X t ω) k)
          (section5RightEdgeWall (fun t => X t ω) k)
          (fun t => section5RightEdge (Kplus t ω) k) ∧
        (∀ t, section5RightEdge (Kminus t ω) k=0) ∧
        (k.val=0 → ∀ t, section5RightEdge (Kplus t ω) k=0)) ∧
    ∀ (k : Level n) (t : Time), TendstoInMeasure P
      (itoSum (fun s ω => Real.sqrt (2*a (section5RightEdge (X s ω) k)))
        (fun s ω => section5RightEdge (W s ω) k) t) atTop
      (fun ω => section5RightEdge (X t ω) k-section5RightEdge (X 0 ω) k-
        (∫ r in (0:ℝ)..(t:ℝ),
          if k.val%2=0 then b (section5RightEdge (X r.toNNReal ω) k)
          else deriv a (section5RightEdge (X r.toNNReal ω) k)-b (section5RightEdge (X r.toNNReal ω) k))-
        section5RightEdge (Kplus t ω) k) :=
  ⟨section5RightEdge_drivers hRef,section5RightEdge_regulators hRef,
    fun k t => section5RightEdge_equation48 hRef k t⟩

/-- Actual supplied-Gibbs degenerate Proposition 5.10. The top semigroup
and density are the proved unperturbed ones from Proposition 5.6. Any
comparison with the same density and initial law has the same entire
maximum path law, also on Borel continuous-path space when continuous. -/
theorem section5RightEdge_degenerate_proposition510 {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] (n : ℕ)
    {a b : ℝ → ℝ} (R : ScalarDiffusionRegularOn a b (Ioi 0))
    (hE : EntranceZeroNaturalInfinity a b)
    (hYW : YamadaWatanabe a b) (hYWD : YamadaWatanabe a (fun z => deriv a z-b z))
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X W Kplus Kminus : Time → Ω → HalfArray (n+1))
    (hRef : IsReflectedHalfArray P X W Kplus Kminus a (degenerateArrayDrift a b))
    (M : Measure (Row (n+1))) [IsProbabilityMeasure M]
    (hLaw : P.map (X 0)=degenerateArrayGibbsLaw R hE (by omega) M) :
    P.map (fun ω => topRow (by omega) (X 0 ω))=M ∧
    HasMarkovLaw P (fun t ω => topRow (by omega) (X t ω)) (degenerateArrayPrimalSemigroup R hE n) ∧
    HasInteriorDensity (degenerateArrayPrimalSemigroup R hE n) (degenerateArrayPrimalDensity R n) ∧
    P.map (fun ω => section5RightEdge (X 0 ω))=
      (degenerateArrayGibbsLaw R hE (by omega) M).map section5RightEdge ∧
    ∀ (Q : Measure Ξ) (Y : Time → Ξ → Row (n+1)) (K : MarkovSemigroup (Row (n+1))),
      HasMarkovLaw Q Y K → HasInteriorDensity K (degenerateArrayPrimalDensity R n) → Q.map (Y 0)=M →
      (P.map (fun ω t => section5RightEdge (X t ω) (topLevel (by omega)))=
        Q.map (fun ω t => section5RowMaximum (by omega) (Y t ω))) ∧
      ((∀ᵐ ω ∂Q, Continuous (fun t => Y t ω)) →
        ∃ (F : Ω → C(Time,ℝ)) (G : Ξ → C(Time,ℝ)), Measurable F ∧ Measurable G ∧
          (∀ᵐ ω ∂P, ∀ t, F ω t=section5RightEdge (X t ω) (topLevel (by omega))) ∧
          (∀ᵐ ω ∂Q, ∀ t, G ω t=section5RowMaximum (by omega) (Y t ω)) ∧ P.map F=Q.map G) := by
  have hn : 0<n+1 := by omega
  obtain ⟨hTop,hDensity,_⟩ := degenerateArray_physical_supplied_gibbs_law n R hE hYW hYWD
    P X W Kplus Kminus hRef M hLaw
  have hX (t : Time) : Measurable (X t) := by
    obtain ⟨_,hW,hX₀,_,_,_,hAdapt,_⟩ := hRef
    exact (hAdapt t).1.mono (sup_le (naturalPast_le W hW t) hX₀.comap_le) le_rfl
  have hTopInit := degenerateArray_initial_top_law hn R hE P X hX M hLaw
  refine ⟨hTopInit,hTop,hDensity,section5RightEdge_initial_map hRef.2.2.1 hLaw,?_⟩
  intro Q Y K hY hDensity' hInit
  have hTop' := hTop.change_semigroup_of_same_interior_density hDensity hDensity' fun s =>
    hRef.2.2.2.2.2.2.2.1.mono fun _ hω => topRow_mem_positiveChamber hn (hω.1 s).1
  have hSameInit := hTopInit.trans hInit.symm
  exact ⟨section5RightEdge_final_maximum_pathLaw_of_reflected hn hRef hTop' hY hSameInit,
    fun hc => section5RightEdge_final_maximum_continuousPathLaw hn hRef hTop' hY hSameInit hc⟩

/-- On every physical array the finite maximum over the entire right edge
is literally its final coordinate. -/
theorem section5RightEdge_whole_maximum_eq_top
    {n : ℕ} (hn : 0<n) {x : HalfArray n} (hx : InHalfArray x) :
    section5RowMaximum (by omega : 0<2*n-1) (section5RightEdge x)=
      section5RightEdge x (topLevel hn) := by
  rw [section5RowMaximum_eq_last _ (section5RightEdge_mem_closedChamber hx).2]
  congr 1

/-- Literal maximum-over-the-whole-edge path law for the supplied
unperturbed Gibbs array and the actual degenerate top semigroup. -/
theorem section5RightEdge_degenerate_whole_maximum_pathLaw {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] (n : ℕ)
    {a b : ℝ → ℝ} (R : ScalarDiffusionRegularOn a b (Ioi 0))
    (hE : EntranceZeroNaturalInfinity a b)
    (hYW : YamadaWatanabe a b) (hYWD : YamadaWatanabe a (fun z => deriv a z-b z))
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X W Kplus Kminus : Time → Ω → HalfArray (n+1))
    (hRef : IsReflectedHalfArray P X W Kplus Kminus a (degenerateArrayDrift a b))
    (M : Measure (Row (n+1))) [IsProbabilityMeasure M]
    (hLaw : P.map (X 0)=degenerateArrayGibbsLaw R hE (by omega) M)
    (Q : Measure Ξ) (Y : Time → Ξ → Row (n+1))
    (hY : HasMarkovLaw Q Y (degenerateArrayPrimalSemigroup R hE n))
    (hInit : Q.map (Y 0)=M) :
    P.map (fun ω t => section5RowMaximum (by omega : 0<2*(n+1)-1)
        (section5RightEdge (X t ω)))=
      Q.map (fun ω t => section5RowMaximum (by omega) (Y t ω)) := by
  obtain ⟨_,_,hDensity,_,hCompare⟩ := section5RightEdge_degenerate_proposition510
    (Ξ := Ξ) n R hE hYW hYWD P X W Kplus Kminus hRef M hLaw
  have h := (hCompare Q Y _ hY hDensity hInit).1
  apply Eq.trans (b := P.map (fun ω t => section5RightEdge (X t ω) (topLevel (by omega)))) _ h
  apply Measure.map_congr
  filter_upwards [hRef.2.2.2.2.2.2.2.1] with ω hg
  funext t
  exact section5RightEdge_whole_maximum_eq_top (by omega) (hg.1 t)

end MatrixBMDrift
