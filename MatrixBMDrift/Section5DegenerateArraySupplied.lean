module

public import MatrixBMDrift.Section5DegenerateArrayPairs
public import MatrixBMDrift.Section4ArrayDriverBlocks
public import MatrixBMDrift.Section4SuppliedCanonicalRow

/-! Conditional supplied-array assembly for Proposition 5.6. The two
adjacent pair-law inputs, scalar bottom law and causal maps remain explicit.
This file does not assert their construction from the degenerate SDE. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory
open InterlacingDiffusions InterlacingDiffusions.Stochastic InterlacingDiffusions.Multilevel

namespace MatrixBMDrift

/-- The actual row reindexing at the top retains every coordinate. -/
theorem degenerateArray_top_readout {Ω : Type*} {n : ℕ} (hn : 0 < n)
    (X : Time → Ω → HalfArray n) (t : Time) (ω : Ω) :
    halfArrayTopRowEquiv hn (halfArrayRowProcess X (2*n-2) t ω) = topRow hn (X t ω) := by
  funext i
  simp only [halfArrayTopRowEquiv, halfArrayRowProcess,
    halfArrayRow_of_lt _ _ (by omega : 2*n-2 < 2*n-1), halfArrayRowEquiv,
    topRow, topLevel]
  rfl

private theorem degenerate_reindexedSame_congr
    (same : ∀ m, Kernel (Row (m + 1)) (Row (m + 1)))
    (r s a b : ℕ) (h : a = b)
    (hr : (r + 2) / 2 = a + 1) (hs : (s + 2) / 2 = a + 1)
    (hr' : (r + 2) / 2 = b + 1) (hs' : (s + 2) / 2 = b + 1) :
    ((same a).map (halfArrayRowEquiv hr).symm).comap (halfArrayRowEquiv hs)
      (halfArrayRowEquiv hs).measurable =
    ((same b).map (halfArrayRowEquiv hr').symm).comap (halfArrayRowEquiv hs')
      (halfArrayRowEquiv hs').measurable := by
  subst b
  rfl

private theorem degenerate_reindexedGrow_congr
    (grow : ∀ m, Kernel (Row (m + 2)) (Row (m + 1)))
    (r s a b : ℕ) (h : a = b)
    (hr : (r + 2) / 2 = a + 1) (hs : (s + 2) / 2 = a + 2)
    (hr' : (r + 2) / 2 = b + 1) (hs' : (s + 2) / 2 = b + 2) :
    ((grow a).map (halfArrayRowEquiv hr).symm).comap (halfArrayRowEquiv hs)
      (halfArrayRowEquiv hs).measurable =
    ((grow b).map (halfArrayRowEquiv hr').symm).comap (halfArrayRowEquiv hs')
      (halfArrayRowEquiv hs').measurable := by
  subst b
  rfl

theorem degenerateArray_alternatingLink_even
    (same : ∀ m, Kernel (Row (m + 1)) (Row (m + 1)))
    (grow : ∀ m, Kernel (Row (m + 2)) (Row (m + 1))) (m : ℕ) :
    halfArrayAlternatingLink same grow (2 * m) =
      ((same m).map (halfArrayRowEquiv (halfArrayRow_width_even m)).symm).comap
        (halfArrayRowEquiv (show (2 * m + 1 + 2) / 2 = m + 1 by omega))
        (halfArrayRowEquiv (show (2 * m + 1 + 2) / 2 = m + 1 by omega)).measurable := by
  unfold halfArrayAlternatingLink
  have hmod : (2 * m) % 2 = 0 := by omega
  have hdiv : (2 * m) / 2 = m := by omega
  simp only [hmod, ↓reduceDIte]
  exact degenerate_reindexedSame_congr same _ _ _ _ hdiv _ _ _ _

theorem degenerateArray_alternatingLink_odd
    (same : ∀ m, Kernel (Row (m + 1)) (Row (m + 1)))
    (grow : ∀ m, Kernel (Row (m + 2)) (Row (m + 1))) (m : ℕ) :
    halfArrayAlternatingLink same grow (2 * m + 1) =
      ((grow m).map (halfArrayRowEquiv (halfArrayRow_width_odd m)).symm).comap
        (halfArrayRowEquiv (show (2 * m + 1 + 1 + 2) / 2 = m + 2 by omega))
        (halfArrayRowEquiv (show (2 * m + 1 + 1 + 2) / 2 = m + 2 by omega)).measurable := by
  unfold halfArrayAlternatingLink
  have hmod : ¬ (2 * m + 1) % 2 = 0 := by omega
  have hdiv : (2 * m + 1) / 2 = m := by omega
  simp only [hmod, ↓reduceDIte]
  exact degenerate_reindexedGrow_congr grow _ _ _ _ hdiv _ _ _ _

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

include R hE P X hX hBottom hEqual hUnequal in
/-- The complete primal family, recursively propagated through both
interlacing parities from the supplied scalar bottom law. -/
theorem degenerateArray_supplied_even_row_law (m : ℕ) (hm : m < n) :
    HasMarkovLaw P (section4Row X (2*m) (halfArrayRow_width_even m))
      (degenerateArrayPrimalSemigroup R hE m) := by
  induction m with
  | zero => exact hBottom
  | succ m ih =>
    have hLow := ih (by omega)
    let A := (hEqual m hm hLow).some
    have hOdd := (A.native_projection
      (fun t => measurable_section4Row X _ (hX t))
      (fun t => measurable_section4Row X _ (hX t))).1
    let B := (hUnequal m hm hOdd).some
    exact (B.native_projection
      (fun t => measurable_section4Row X _ (hX t))
      (fun t => measurable_section4Row X _ (hX t))).1

include R hE P X hX hBottom hEqual hUnequal in
/-- The complete dual family and both adjacent full-history posteriors. -/
theorem degenerateArray_supplied_adjacent_laws (m : ℕ) (hm : m+1 < n) :
    HasMarkovLaw P (section4Row X (2*m+1) (halfArrayRow_width_odd m))
      (degenerateArrayDualSemigroup R hE m) ∧
    (∀ t, HasCondDistrib (section4Row X (2*m) (halfArrayRow_width_even m) t)
      (fun ω (s : Iic t) => section4Row X (2*m+1) (halfArrayRow_width_odd m) s.val ω)
      ((degenerateArraySameLink a b m).comap
        (fun p : Iic t → Row (m+1) => p ⟨t,le_rfl⟩) (measurable_pi_apply _)) P) ∧
    ∀ t, HasCondDistrib (section4Row X (2*m+1) (halfArrayRow_width_odd m) t)
      (fun ω (s : Iic t) => section4Row X (2*m+2) (halfArrayRow_width_even (m+1)) s.val ω)
      ((degenerateArrayGrowLink a b m).comap
        (fun p : Iic t → Row (m+2) => p ⟨t,le_rfl⟩) (measurable_pi_apply _)) P := by
  have hLow := degenerateArray_supplied_even_row_law R hE P X hX hBottom hEqual hUnequal m (by omega)
  let A := (hEqual m hm hLow).some
  have hA := A.native_projection
    (fun t => measurable_section4Row X _ (hX t))
    (fun t => measurable_section4Row X _ (hX t))
  let B := (hUnequal m hm hA.1).some
  have hB := B.native_projection
    (fun t => measurable_section4Row X _ (hX t))
    (fun t => measurable_section4Row X _ (hX t))
  exact ⟨hA.1,hA.2.2,hB.2.2⟩

include R hE P X hX hBottom hEqual hUnequal in
/-- Supply every actual adjacent posterior, with the exact finite row
indexing required by the shared causal Gibbs induction. -/
theorem degenerateArray_supplied_adjacent_posterior (t : Time) (k : ℕ) (hk : k < 2*n-2) :
    letI : ∀ m, IsMarkovKernel (degenerateArraySameLink a b m) := degenerateArraySameLink_markov R hE
    letI : ∀ m, IsMarkovKernel (degenerateArrayGrowLink a b m) := degenerateArrayGrowLink_markov R hE
    HasCondDistrib (halfArrayRowProcess X k t) (rowHistory (halfArrayRowProcess X) t (k+1))
      ((halfArrayAlternatingLink (degenerateArraySameLink a b) (degenerateArrayGrowLink a b) k).comap
        (fun p : Iic t → HalfArrayRow (k+1) => p ⟨t,le_rfl⟩) (measurable_pi_apply _)) P := by
  letI : ∀ m, IsMarkovKernel (degenerateArraySameLink a b m) := degenerateArraySameLink_markov R hE
  letI : ∀ m, IsMarkovKernel (degenerateArrayGrowLink a b m) := degenerateArrayGrowLink_markov R hE
  by_cases he : k % 2 = 0
  · obtain ⟨m,rfl⟩ : ∃ m, k = 2*m := ⟨k/2,by omega⟩
    have hh := (degenerateArray_supplied_adjacent_laws R hE P X hX hBottom hEqual hUnequal m (by omega)).2.1 t
    have h := condDistrib_reindex_rows _ _
      (halfArrayRowEquiv (halfArrayRow_width_even m))
      (halfArrayRowEquiv (halfArrayRow_width_odd m)) (degenerateArraySameLink a b m) t hh
    have hXe : (halfArrayRowEquiv (halfArrayRow_width_even m)).symm ∘
        section4Row X (2*m) (halfArrayRow_width_even m) t = halfArrayRowProcess X (2*m) t :=
      funext fun ω => (halfArrayRowEquiv (halfArrayRow_width_even m)).symm_apply_apply _
    have hYe : (fun ω (s : Iic t) => (halfArrayRowEquiv (halfArrayRow_width_odd m)).symm
        (section4Row X (2*m+1) (halfArrayRow_width_odd m) s.val ω)) =
        rowHistory (halfArrayRowProcess X) t (2*m+1) :=
      funext fun ω => funext fun s => (halfArrayRowEquiv (halfArrayRow_width_odd m)).symm_apply_apply _
    rw [hXe,hYe] at h
    rw [degenerateArray_alternatingLink_even]
    exact h
  · obtain ⟨m,rfl⟩ : ∃ m, k = 2*m+1 := ⟨k/2,by omega⟩
    have hh := (degenerateArray_supplied_adjacent_laws R hE P X hX hBottom hEqual hUnequal m (by omega)).2.2 t
    have h := condDistrib_reindex_rows _ _
      (halfArrayRowEquiv (halfArrayRow_width_odd m))
      (halfArrayRowEquiv (halfArrayRow_width_even (m+1))) (degenerateArrayGrowLink a b m) t hh
    have hXe : (halfArrayRowEquiv (halfArrayRow_width_odd m)).symm ∘
        section4Row X (2*m+1) (halfArrayRow_width_odd m) t = halfArrayRowProcess X (2*m+1) t :=
      funext fun ω => (halfArrayRowEquiv (halfArrayRow_width_odd m)).symm_apply_apply _
    have hYe : (fun ω (s : Iic t) => (halfArrayRowEquiv (halfArrayRow_width_even (m+1))).symm
        (section4Row X (2*m+2) (halfArrayRow_width_even (m+1)) s.val ω)) =
        rowHistory (halfArrayRowProcess X) t (2*m+1+1) :=
      funext fun ω => funext fun s => (halfArrayRowEquiv (halfArrayRow_width_even (m+1))).symm_apply_apply _
    rw [hXe,hYe] at h
    rw [degenerateArray_alternatingLink_odd]
    exact h

include hn R hE P X W hX hW hInd hFresh M hLaw C hBottom hEqual hUnequal in
/-- The complete supplied array is conditionally Gibbs given the entire
top-row history, under the explicit scalar, pair and causal inputs. -/
theorem degenerateArray_supplied_history_posterior (t : Time) :
    letI : ∀ m, IsMarkovKernel (degenerateArraySameLink a b m) := degenerateArraySameLink_markov R hE
    letI : ∀ m, IsMarkovKernel (degenerateArrayGrowLink a b m) := degenerateArrayGrowLink_markov R hE
    HasCondDistrib (X t) (rowHistory (halfArrayRowProcess X) t (2*n-2))
      ((halfArrayGibbsKernel hn
        (halfArrayAlternatingLink (degenerateArraySameLink a b) (degenerateArrayGrowLink a b))).comap
        (fun p : Iic t → HalfArrayRow (2*n-2) => p ⟨t,le_rfl⟩) (measurable_pi_apply _)) P := by
  letI : ∀ m, IsMarkovKernel (degenerateArraySameLink a b m) := degenerateArraySameLink_markov R hE
  letI : ∀ m, IsMarkovKernel (degenerateArrayGrowLink a b m) := degenerateArrayGrowLink_markov R hE
  obtain ⟨hMeas,hRows,hInitial⟩ := halfArrayDriverPaths_contract hn P X W hW hInd hFresh
  let ν := M.map (halfArrayTopRowEquiv hn).symm
  letI : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff
    (halfArrayTopRowEquiv hn).symm.measurable.aemeasurable).mpr inferInstance
  have hProduct := halfArray_initial_link_product_of_law hn P X (hX 0)
    (degenerateArraySameLink a b) (degenerateArrayGrowLink a b) M hLaw
  apply halfArray_hasCondDistrib_of_lowerRows_posterior hn P X hX
    (halfArrayAlternatingLink (degenerateArraySameLink a b) (degenerateArrayGrowLink a b)) t
  exact lowerRows_hasCondDistrib_of_gibbs_and_rowCausalMaps P
    (halfArrayRowProcess X) (measurable_halfArrayRowProcess X hX)
    (halfArrayAlternatingLink (degenerateArraySameLink a b) (degenerateArrayGrowLink a b))
    t (2*n-2) ν hProduct (halfArrayDriverPath W) (C t)
    (fun i => (hMeas i).aemeasurable) hRows hInitial
    (degenerateArray_supplied_adjacent_posterior R hE P X hX hBottom hEqual hUnequal t)

end Supplied
end MatrixBMDrift
