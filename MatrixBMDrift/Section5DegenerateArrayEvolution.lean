module

public import MatrixBMDrift.Section5DegenerateArraySupplied
public import MatrixBMDrift.Section5DegenerateArrayDensities

/-! Evolved full Gibbs measures for the unperturbed supplied array,
conditional on the explicitly recorded scalar/pair/causal inputs. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory
open InterlacingDiffusions InterlacingDiffusions.Stochastic InterlacingDiffusions.Multilevel
namespace MatrixBMDrift

/-- The normalized alternating product has the literal prescribed top law. -/
theorem degenerateArray_initial_top_law
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n)
    {a b : ℝ → ℝ} (R : ScalarDiffusionRegularOn a b (Ioi 0))
    (hE : EntranceZeroNaturalInfinity a b)
    (P : Measure Ω) (X : Time → Ω → HalfArray n) (hX : ∀ t, Measurable (X t))
    (M : Measure (Row n)) [IsProbabilityMeasure M]
    (hLaw : P.map (X 0) = degenerateArrayGibbsLaw R hE hn M) :
    P.map (fun ω => topRow hn (X 0 ω)) = M := by
  letI : ∀ m, IsMarkovKernel (degenerateArraySameLink a b m) := degenerateArraySameLink_markov R hE
  letI : ∀ m, IsMarkovKernel (degenerateArrayGrowLink a b m) := degenerateArrayGrowLink_markov R hE
  have hp := halfArray_initial_link_product_of_law hn P X (hX 0)
    (degenerateArraySameLink a b) (degenerateArrayGrowLink a b) M hLaw
  have hf := congrArg (Measure.map (Prod.fst : HalfArrayRow (2*n-2) ×
      LowerRows HalfArrayRow (2*n-2) → HalfArrayRow (2*n-2))) hp
  have hMeas := (measurable_halfArrayRowProcess X hX (2*n-2) 0).prodMk
    (measurable_lowerRowsAt (halfArrayRowProcess X)
      (measurable_halfArrayRowProcess X hX) 0 (2*n-2))
  rw [Measure.map_map measurable_fst hMeas] at hf
  change P.map (halfArrayRowProcess X (2*n-2) 0) =
    ((M.map (halfArrayTopRowEquiv hn).symm) ⊗ₘ
      lowerRowsLink (halfArrayAlternatingLink (degenerateArraySameLink a b)
        (degenerateArrayGrowLink a b)) (2*n-2)).fst at hf
  rw [Measure.fst_compProd] at hf
  have he : (fun ω => topRow hn (X 0 ω)) =
      halfArrayTopRowEquiv hn ∘ halfArrayRowProcess X (2*n-2) 0 := by
    funext ω
    exact (degenerateArray_top_readout hn X 0 ω).symm
  rw [he, ← Measure.map_map (halfArrayTopRowEquiv hn).measurable
    (measurable_halfArrayRowProcess X hX _ 0), hf,
    Measure.map_map (halfArrayTopRowEquiv hn).measurable (halfArrayTopRowEquiv hn).symm.measurable]
  simp

/-- Forgetting the complete top history yields the full Gibbs law with
its actual terminal top marginal. -/
theorem degenerateArray_map_eq_gibbs_of_posterior
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n)
    {a b : ℝ → ℝ} (R : ScalarDiffusionRegularOn a b (Ioi 0))
    (hE : EntranceZeroNaturalInfinity a b)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Time → Ω → HalfArray n) (hX : ∀ t, Measurable (X t))
    (t : Time)
    (hPost :
      letI : ∀ m, IsMarkovKernel (degenerateArraySameLink a b m) := degenerateArraySameLink_markov R hE
      letI : ∀ m, IsMarkovKernel (degenerateArrayGrowLink a b m) := degenerateArrayGrowLink_markov R hE
      HasCondDistrib (X t) (rowHistory (halfArrayRowProcess X) t (2*n-2))
        ((halfArrayGibbsKernel hn
          (halfArrayAlternatingLink (degenerateArraySameLink a b) (degenerateArrayGrowLink a b))).comap
          (fun p : Iic t → HalfArrayRow (2*n-2) => p ⟨t,le_rfl⟩) (measurable_pi_apply _)) P) :
    P.map (X t) = degenerateArrayGibbsLaw R hE hn (P.map (fun ω => topRow hn (X t ω))) := by
  letI : ∀ m, IsMarkovKernel (degenerateArraySameLink a b m) := degenerateArraySameLink_markov R hE
  letI : ∀ m, IsMarkovKernel (degenerateArrayGrowLink a b m) := degenerateArrayGrowLink_markov R hE
  have hp := halfArray_map_eq_of_history_posterior hn P X
    (halfArrayAlternatingLink (degenerateArraySameLink a b) (degenerateArrayGrowLink a b)) t hPost
  rw [hp]
  unfold degenerateArrayGibbsLaw degenerateArrayGibbsKernel alternatingHalfArrayKernel
  have he : (fun ω => topRow hn (X t ω)) =
      halfArrayTopRowEquiv hn ∘ halfArrayRowProcess X (2*n-2) t := by
    funext ω
    exact (degenerateArray_top_readout hn X t ω).symm
  rw [he, ← Measure.map_map (halfArrayTopRowEquiv hn).measurable
    (measurable_halfArrayRowProcess X hX _ t)]
  rw [Measure.bind_map (halfArrayTopRowEquiv hn).measurable.aemeasurable (Kernel.aemeasurable _)]
  apply Measure.bind_congr_right
  exact ae_of_all _ fun x => by simp [Kernel.comap_apply]

section Supplied
variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n)
    {a b : ℝ → ℝ} (R : ScalarDiffusionRegularOn a b (Ioi 0))
    (hE : EntranceZeroNaturalInfinity a b)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X W : Time → Ω → HalfArray n) (hX : ∀ t, Measurable (X t))
    (hW : ∀ t, Measurable (W t))
    (hInd : iIndepFun (fun (j : Particle n) ω t => W t ω j.1 j.2) P)
    (hFresh : IndepFun (X 0) (fun ω t => W t ω) P)
    (M : Measure (Row n)) [IsProbabilityMeasure M]
    (hLaw : P.map (X 0) = degenerateArrayGibbsLaw R hE hn M)
    (C : ∀ t, RowCausalMaps P (halfArrayRowProcess X) (halfArrayDriverPath W) t (2*n-2))
    (hBottom : HasMarkovLaw P (section4Row X 0 (halfArrayRow_width_even 0))
      (degenerateArrayPrimalSemigroup R hE 0))
    (hEqual : ∀ m, m+1 < n →
      HasMarkovLaw P (section4Row X (2*m) (halfArrayRow_width_even m))
        (degenerateArrayPrimalSemigroup R hE m) →
      Nonempty (DegenerateEqualArrayPairLaw R hE P m
        (section4Row X (2*m) (halfArrayRow_width_even m))
        (section4Row X (2*m+1) (halfArrayRow_width_odd m))))
    (hUnequal : ∀ m, m+1 < n →
      HasMarkovLaw P (section4Row X (2*m+1) (halfArrayRow_width_odd m))
        (degenerateArrayDualSemigroup R hE m) →
      Nonempty (DegenerateUnequalArrayPairLaw R hE P m
        (section4Row X (2*m+1) (halfArrayRow_width_odd m))
        (section4Row X (2*m+2) (halfArrayRow_width_even (m+1)))))


include hn R hE P X W hX hW hInd hFresh M hLaw C hBottom hEqual hUnequal in
/-- The top Markov law and the complete evolved Gibbs law, conditional
on the explicit scalar, pair and causal inputs. -/
theorem degenerateArray_supplied_top_and_gibbs_law :
    ∃ Q : MarkovSemigroup (Row n),
      HasMarkovLaw P (fun t ω => topRow hn (X t ω)) Q ∧
      ∀ t, P.map (X t) = degenerateArrayGibbsLaw R hE hn (M.bind (Q.kernel t)) := by
  have hTop : ∃ Q : MarkovSemigroup (Row n),
      HasMarkovLaw P (fun t ω => topRow hn (X t ω)) Q := by
    obtain ⟨m,rfl⟩ : ∃ m, n = m+1 := ⟨n-1,by omega⟩
    have hMkv := degenerateArray_supplied_even_row_law R hE P X hX
      hBottom hEqual hUnequal m (by omega)
    have hRow : section4Row X (2*m) (halfArrayRow_width_even m) =
        fun t ω => topRow hn (X t ω) := by
      funext t ω i
      rw [section4Row_eq_arrayAt X (by omega)]
      have hlevel : 2*m = 2*(m+1)-2 := by omega
      rw [hlevel]
      have hk : 2*(m+1)-2 < 2*(m+1)-1 := by omega
      have hi : i.val < rowWidth (⟨2*(m+1)-2,hk⟩ : Level (m+1)) := by
        change i.val < rowWidth (topLevel hn)
        rw [rowWidth_top]
        exact i.isLt
      simp only [arrayAt,dite_eq_left hk,dite_eq_left hi,topRow,topLevel]
      rfl
    exact ⟨degenerateArrayPrimalSemigroup R hE m,hRow ▸ hMkv⟩
  obtain ⟨Q,hQ⟩ := hTop
  have hTop0 := degenerateArray_initial_top_law hn R hE P X hX M hLaw
  refine ⟨Q,hQ,fun t => ?_⟩
  have hTopT : P.map (fun ω => topRow hn (X t ω)) = M.bind (Q.kernel t) := by
    rw [← hTop0]
    exact hQ.map_eq_bind_initial t
  rw [← hTopT]
  apply degenerateArray_map_eq_gibbs_of_posterior hn R hE P X hX t
  exact degenerateArray_supplied_history_posterior hn R hE P X W hX hW
    hInd hFresh M hLaw C hBottom hEqual hUnequal t

end Supplied
end MatrixBMDrift
