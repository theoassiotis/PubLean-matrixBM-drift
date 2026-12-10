module

public import MatrixBMDrift.Interacting
public import InterlacingDiffusions.Kernel.MultilevelGibbsInduction

/-!
# All-history Gibbs posteriors for the alternating half-array

The row index here is the zero-based level of `HalfArray`: its dimensions
are `1, 1, 2, 2, ...`. The stochastic inputs to the upstream causal
induction remain explicit hypotheses. In particular this adapter does not
assert the adjacent two-level posterior or derive causal readouts from the
reflecting SDEs.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory

namespace MatrixBMDrift

/-- The actual alternating row carrier, indexed by zero-based level. -/
abbrev HalfArrayRow (k : ℕ) := Fin ((k + 2) / 2) → ℝ

theorem halfArrayRow_width_even (k : ℕ) : (2 * k + 2) / 2 = k + 1 := by omega

theorem halfArrayRow_width_odd (k : ℕ) : (2 * k + 1 + 2) / 2 = k + 1 := by omega

/-- Change only the finite coordinate indexing of one row. -/
def halfArrayRowEquiv {k m : ℕ} (h : (k + 2) / 2 = m) : HalfArrayRow k ≃ᵐ Row m :=
  MeasurableEquiv.piCongrLeft (fun _ : Fin m => ℝ) (finCongr h)

/-- Assemble the same-size and unequal-size adjacent links without
discarding either of the two alternating row types. At an even lower
level both rows have size `k / 2 + 1`; at an odd lower level the upper
row has one more coordinate. -/
def halfArrayAlternatingLink
    (same : ∀ m, Kernel (Row (m + 1)) (Row (m + 1)))
    (grow : ∀ m, Kernel (Row (m + 2)) (Row (m + 1)))
    (k : ℕ) : Kernel (HalfArrayRow (k + 1)) (HalfArrayRow k) :=
  if hk : k % 2 = 0 then
    let lower := halfArrayRowEquiv (show (k + 2) / 2 = k / 2 + 1 by omega)
    let upper := halfArrayRowEquiv (show (k + 1 + 2) / 2 = k / 2 + 1 by omega)
    ((same (k / 2)).map lower.symm).comap upper upper.measurable
  else
    let lower := halfArrayRowEquiv (show (k + 2) / 2 = k / 2 + 1 by omega)
    let upper := halfArrayRowEquiv (show (k + 1 + 2) / 2 = k / 2 + 2 by omega)
    ((grow (k / 2)).map lower.symm).comap upper upper.measurable

instance halfArrayAlternatingLink_markov
    (same : ∀ m, Kernel (Row (m + 1)) (Row (m + 1)))
    (grow : ∀ m, Kernel (Row (m + 2)) (Row (m + 1)))
    [∀ m, IsMarkovKernel (same m)] [∀ m, IsMarkovKernel (grow m)]
    (k : ℕ) : IsMarkovKernel (halfArrayAlternatingLink same grow k) := by
  unfold halfArrayAlternatingLink
  split
  · dsimp only
    have := Kernel.IsMarkovKernel.map (same (k / 2))
      (halfArrayRowEquiv (k := k) (m := k / 2 + 1) (by omega)).symm.measurable
    exact Kernel.IsMarkovKernel.comap _ _
  · dsimp only
    have := Kernel.IsMarkovKernel.map (grow (k / 2))
      (halfArrayRowEquiv (k := k) (m := k / 2 + 1) (by omega)).symm.measurable
    exact Kernel.IsMarkovKernel.comap _ _

/-- Read an existing row of a half-array. Only levels outside its finite
range are padded; all levels used in the posterior theorem are in range. -/
def halfArrayRow {n : ℕ} (x : HalfArray n) (k : ℕ) : HalfArrayRow k :=
  if hk : k < 2 * n - 1 then x ⟨k, hk⟩ else 0

@[simp]
theorem halfArrayRow_of_lt {n : ℕ} (x : HalfArray n) (k : ℕ)
    (hk : k < 2 * n - 1) : halfArrayRow x k = x ⟨k, hk⟩ := by
  simp [halfArrayRow, hk]

@[simp]
theorem halfArrayRow_of_not_lt {n : ℕ} (x : HalfArray n) (k : ℕ)
    (hk : ¬k < 2 * n - 1) : halfArrayRow x k = 0 := by
  simp [halfArrayRow, hk]

theorem measurable_halfArrayRow {n : ℕ} (k : ℕ) :
    Measurable (fun x : HalfArray n => halfArrayRow x k) := by
  by_cases hk : k < 2 * n - 1
  · simpa only [halfArrayRow_of_lt _ _ hk] using
      (measurable_pi_apply (⟨k, hk⟩ : Level n))
  · simpa only [halfArrayRow_of_not_lt _ _ hk] using
      (measurable_const : Measurable (fun _ : HalfArray n => (0 : HalfArrayRow k)))

/-- The row family supplied to the upstream induction is extracted from
one given `HalfArray` process, rather than an unrelated family of rows. -/
def halfArrayRowProcess {Ω : Type*} {n : ℕ} (X : Time → Ω → HalfArray n)
    (k : ℕ) (t : Time) (ω : Ω) : HalfArrayRow k := halfArrayRow (X t ω) k

theorem measurable_halfArrayRowProcess {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (X : Time → Ω → HalfArray n) (hX : ∀ t, Measurable (X t)) (k : ℕ) (t : Time) :
    Measurable (halfArrayRowProcess X k t) :=
  (measurable_halfArrayRow k).comp (hX t)

@[simp]
theorem halfArrayRowProcess_level {Ω : Type*} {n : ℕ}
    (X : Time → Ω → HalfArray n) (k : Level n) (t : Time) (ω : Ω) :
    halfArrayRowProcess X k.val t ω = X t ω k :=
  halfArrayRow_of_lt _ _ k.isLt

/-- Read one of the genuine rows stored in the upstream nested product. -/
def halfArrayLowerRow : ∀ {N : ℕ},
    InterlacingDiffusions.Multilevel.LowerRows HalfArrayRow N → (k : Fin N) → HalfArrayRow k.val
  | 0, _, k => Fin.elim0 k
  | N + 1, z, k =>
    if hk : k.val = N then fun i => z.1 (Fin.cast (congrArg (fun j => (j + 2) / 2) hk) i)
    else halfArrayLowerRow z.2 ⟨k.val, by omega⟩

theorem measurable_halfArrayLowerRow : ∀ {N : ℕ} (k : Fin N),
    Measurable (fun z : InterlacingDiffusions.Multilevel.LowerRows HalfArrayRow N =>
      halfArrayLowerRow z k) := by
  intro N
  induction N with
  | zero => intro k; exact Fin.elim0 k
  | succ N ih =>
    rintro ⟨j, hj⟩
    by_cases hk : j = N
    · subst j
      simpa [halfArrayLowerRow, InterlacingDiffusions.Multilevel.lowerRowsMeasurableSpace,
          InterlacingDiffusions.Multilevel.LowerRows] using
        (measurable_fst : Measurable (fun z : HalfArrayRow N ×
          InterlacingDiffusions.Multilevel.LowerRows HalfArrayRow N => z.1))
    · simpa [halfArrayLowerRow, hk, Function.comp_def,
        InterlacingDiffusions.Multilevel.lowerRowsMeasurableSpace,
        InterlacingDiffusions.Multilevel.LowerRows] using
        (ih ⟨j, by omega⟩).comp measurable_snd

@[simp]
theorem halfArrayLowerRow_lowerRowsAt {Ω : Type*}
    (X : ∀ k, Time → Ω → HalfArrayRow k) (t : Time) (ω : Ω) :
    ∀ {N : ℕ} (k : Fin N),
      halfArrayLowerRow (InterlacingDiffusions.Multilevel.lowerRowsAt X t N ω) k = X k.val t ω := by
  intro N
  induction N with
  | zero => intro k; exact Fin.elim0 k
  | succ N ih =>
    rintro ⟨j, hj⟩
    by_cases hk : j = N
    · subst j
      simp [InterlacingDiffusions.Multilevel.lowerRowsAt, halfArrayLowerRow]
    · simpa only [InterlacingDiffusions.Multilevel.lowerRowsAt, halfArrayLowerRow, hk,
        ↓reduceDIte] using ih ⟨j, by omega⟩



def halfArrayOfTopRows {n : ℕ} (hn : 0 < n)
    (z : HalfArrayRow (2 * n - 2) ×
      InterlacingDiffusions.Multilevel.LowerRows HalfArrayRow (2 * n - 2)) : HalfArray n :=
  fun k => halfArrayLowerRow (N := (2 * n - 2) + 1) z ⟨k.val, by have := k.isLt; omega⟩

theorem measurable_halfArrayOfTopRows {n : ℕ} (hn : 0 < n) :
    Measurable (halfArrayOfTopRows hn) := by
  apply Measurable.of_eval
  intro k
  exact measurable_halfArrayLowerRow (N := (2 * n - 2) + 1)
    ⟨k.val, by have := k.isLt; omega⟩

@[simp]
theorem halfArrayOfTopRows_process {Ω : Type*} {n : ℕ} (hn : 0 < n)
    (X : Time → Ω → HalfArray n) (t : Time) (ω : Ω) :
    halfArrayOfTopRows hn
      (halfArrayRowProcess X (2 * n - 2) t ω,
        InterlacingDiffusions.Multilevel.lowerRowsAt (halfArrayRowProcess X) t (2 * n - 2) ω) =
      X t ω := by
  funext k
  change halfArrayLowerRow
    (InterlacingDiffusions.Multilevel.lowerRowsAt (halfArrayRowProcess X) t ((2 * n - 2) + 1) ω)
      ⟨k.val, _⟩ = X t ω k
  rw [halfArrayLowerRow_lowerRowsAt]
  exact halfArrayRowProcess_level X k t ω

/-- The ordered link product on the existing `HalfArray` carrier, with
the supplied top row retained as a deterministic coordinate. -/
def halfArrayGibbsKernel {n : ℕ} (hn : 0 < n)
    (link : ∀ k, Kernel (HalfArrayRow (k + 1)) (HalfArrayRow k))
    [∀ k, IsMarkovKernel (link k)] : Kernel (HalfArrayRow (2 * n - 2)) (HalfArray n) :=
  (Kernel.id ×ₖ InterlacingDiffusions.Multilevel.lowerRowsLink link (2 * n - 2)).map
    (halfArrayOfTopRows hn)

instance halfArrayGibbsKernel_markov {n : ℕ} (hn : 0 < n)
    (link : ∀ k, Kernel (HalfArrayRow (k + 1)) (HalfArrayRow k))
    [∀ k, IsMarkovKernel (link k)] : IsMarkovKernel (halfArrayGibbsKernel hn link) :=
  Kernel.IsMarkovKernel.map _ (measurable_halfArrayOfTopRows hn)

/-- Transport the upstream lower-row posterior to a conditional law of
the entire original half-array. The resulting kernel uses only the last
value of the conditioning top-row history. -/
theorem halfArray_hasCondDistrib_of_lowerRows_posterior
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Time → Ω → HalfArray n) (hX : ∀ t, Measurable (X t))
    (link : ∀ k, Kernel (HalfArrayRow (k + 1)) (HalfArrayRow k))
    [∀ k, IsMarkovKernel (link k)] (t : Time)
    (hPosterior : HasCondDistrib
      (InterlacingDiffusions.Multilevel.lowerRowsAt (halfArrayRowProcess X) t (2 * n - 2))
      (InterlacingDiffusions.Multilevel.rowHistory (halfArrayRowProcess X) t (2 * n - 2))
      ((InterlacingDiffusions.Multilevel.lowerRowsLink link (2 * n - 2)).comap
        (fun p : Iic t → HalfArrayRow (2 * n - 2) => p ⟨t, le_rfl⟩)
        (measurable_pi_apply _)) μ) :
    HasCondDistrib (X t)
      (InterlacingDiffusions.Multilevel.rowHistory (halfArrayRowProcess X) t (2 * n - 2))
      ((halfArrayGibbsKernel hn link).comap
        (fun p : Iic t → HalfArrayRow (2 * n - 2) => p ⟨t, le_rfl⟩)
        (measurable_pi_apply _)) μ := by
  let H := InterlacingDiffusions.Multilevel.rowHistory (halfArrayRowProcess X) t (2 * n - 2)
  let L := InterlacingDiffusions.Multilevel.lowerRowsAt (halfArrayRowProcess X) t (2 * n - 2)
  let E (p : Iic t → HalfArrayRow (2 * n - 2)) := p ⟨t, le_rfl⟩
  let D (z : (Iic t → HalfArrayRow (2 * n - 2)) ×
      InterlacingDiffusions.Multilevel.LowerRows HalfArrayRow (2 * n - 2)) :=
    (z.1, halfArrayOfTopRows hn (E z.1, z.2))
  have hD : Measurable D := measurable_fst.prodMk
    ((measurable_halfArrayOfTopRows hn).comp
      (((measurable_pi_apply _).comp measurable_fst).prodMk measurable_snd))
  have hHL : Measurable (fun ω => (H ω, L ω)) :=
    (InterlacingDiffusions.Multilevel.measurable_rowHistory _
      (measurable_halfArrayRowProcess X hX) t _).prodMk
      (InterlacingDiffusions.Multilevel.measurable_lowerRowsAt _
        (measurable_halfArrayRowProcess X hX) t _)
  refine ⟨hPosterior.aemeasurable_fst.prodMk (hX t).aemeasurable, ?_⟩
  have hRecover : (fun ω => (H ω, X t ω)) = D ∘ (fun ω => (H ω, L ω)) := by
    funext ω
    apply Prod.ext
    · rfl
    · exact (halfArrayOfTopRows_process hn X t ω).symm
  change μ.map (fun ω => (H ω, X t ω)) = _
  rw [hRecover, ← Measure.map_map hD hHL, hPosterior.map_eq]
  ext s hs
  rw [Measure.map_apply hD hs, Measure.compProd_apply (hD hs), Measure.compProd_apply hs]
  apply lintegral_congr
  intro p
  simp only [Kernel.comap_apply, halfArrayGibbsKernel]
  rw [Kernel.map_apply' _ (measurable_halfArrayOfTopRows hn) _ (measurable_prodMk_left hs),
    Kernel.id_prod_apply' _ _ ((measurable_halfArrayOfTopRows hn) (measurable_prodMk_left hs))]
  rfl

/-- Proposition 4.17's Gibbs conclusion, strengthened to conditioning on
the complete top-row history through `t`, conditional on the stated
two-level and causal-noise inputs. The index `N : Level n` ensures that
every row entering the induction is an actual row of the supplied array.
Both same-size and unequal-size adjacent transitions occur in this family. -/
theorem halfArray_lowerRows_hasCondDistrib_of_gibbs_and_causal_rows
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Time → Ω → HalfArray n) (hX : ∀ t, Measurable (X t))
    (link : ∀ k, Kernel (HalfArrayRow (k + 1)) (HalfArrayRow k))
    [∀ k, IsMarkovKernel (link k)]
    (t : Time) (N : Level n) (ν : Measure (HalfArrayRow N.val))
    [IsProbabilityMeasure ν]
    (hInit : μ.map (fun ω =>
      (halfArrayRowProcess X N.val 0 ω,
        InterlacingDiffusions.Multilevel.lowerRowsAt (halfArrayRowProcess X) 0 N.val ω)) =
      ν ⊗ₘ InterlacingDiffusions.Multilevel.lowerRowsLink link N.val)
    (V U : ℕ → Type*) [∀ k, MeasurableSpace (V k)] [∀ k, MeasurableSpace (U k)]
    (lowerNoise : ∀ k, Ω → V k) (upperNoise : ∀ k, Ω → U k)
    (hLower : ∀ k < N.val, AEMeasurable (lowerNoise k) μ)
    (hUpper : ∀ k < N.val, AEMeasurable (upperNoise k) μ)
    (hInitialNoise : ∀ k < N.val,
      IndepFun (fun ω =>
        ((halfArrayRowProcess X k 0 ω,
          InterlacingDiffusions.Multilevel.lowerRowsAt (halfArrayRowProcess X) 0 k ω),
            halfArrayRowProcess X (k + 1) 0 ω))
        (fun ω => (lowerNoise k ω, upperNoise k ω)) μ)
    (hNoise : ∀ k < N.val, IndepFun (lowerNoise k) (upperNoise k) μ)
    (readout : ∀ k < N.val,
      InterlacingDiffusions.Multilevel.RowPrefixReadout μ (halfArrayRowProcess X)
        t k (lowerNoise k) (upperNoise k))
    (hNext : ∀ k < N.val,
      HasCondDistrib (halfArrayRowProcess X k t)
        (InterlacingDiffusions.Multilevel.rowHistory (halfArrayRowProcess X) t (k + 1))
        ((link k).comap (fun p : Iic t → HalfArrayRow (k + 1) => p ⟨t, le_rfl⟩)
          (measurable_pi_apply _)) μ) :
    HasCondDistrib
      (InterlacingDiffusions.Multilevel.lowerRowsAt (halfArrayRowProcess X) t N.val)
      (InterlacingDiffusions.Multilevel.rowHistory (halfArrayRowProcess X) t N.val)
      ((InterlacingDiffusions.Multilevel.lowerRowsLink link N.val).comap
        (fun p : Iic t → HalfArrayRow N.val => p ⟨t, le_rfl⟩)
        (measurable_pi_apply _)) μ := by
  exact InterlacingDiffusions.Multilevel.lowerRows_hasCondDistrib_of_gibbs_and_causal_rows
    μ (halfArrayRowProcess X) (measurable_halfArrayRowProcess X hX) link t N.val ν hInit
    V U lowerNoise upperNoise hLower hUpper hInitialNoise hNoise readout hNext

/-- The all-history strengthening of the Gibbs part of Proposition 4.17
on the original `HalfArray n`. This is a receiving theorem: adjacent
conditional laws, the initial ordered Gibbs product, independent noise
blocks, and the measurable causal readouts are its stochastic hypotheses.
The induction itself is the upstream multilevel theorem. -/
theorem halfArray_hasCondDistrib_of_gibbs_and_causal_rows
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Time → Ω → HalfArray n) (hX : ∀ t, Measurable (X t))
    (link : ∀ k, Kernel (HalfArrayRow (k + 1)) (HalfArrayRow k))
    [∀ k, IsMarkovKernel (link k)]
    (t : Time) (ν : Measure (HalfArrayRow (2 * n - 2))) [IsProbabilityMeasure ν]
    (hInit : μ.map (fun ω =>
      (halfArrayRowProcess X (2 * n - 2) 0 ω,
        InterlacingDiffusions.Multilevel.lowerRowsAt (halfArrayRowProcess X) 0 (2 * n - 2) ω)) =
      ν ⊗ₘ InterlacingDiffusions.Multilevel.lowerRowsLink link (2 * n - 2))
    (V U : ℕ → Type*) [∀ k, MeasurableSpace (V k)] [∀ k, MeasurableSpace (U k)]
    (lowerNoise : ∀ k, Ω → V k) (upperNoise : ∀ k, Ω → U k)
    (hLower : ∀ k < 2 * n - 2, AEMeasurable (lowerNoise k) μ)
    (hUpper : ∀ k < 2 * n - 2, AEMeasurable (upperNoise k) μ)
    (hInitialNoise : ∀ k < 2 * n - 2,
      IndepFun (fun ω =>
        ((halfArrayRowProcess X k 0 ω,
          InterlacingDiffusions.Multilevel.lowerRowsAt (halfArrayRowProcess X) 0 k ω),
            halfArrayRowProcess X (k + 1) 0 ω))
        (fun ω => (lowerNoise k ω, upperNoise k ω)) μ)
    (hNoise : ∀ k < 2 * n - 2, IndepFun (lowerNoise k) (upperNoise k) μ)
    (readout : ∀ k < 2 * n - 2,
      InterlacingDiffusions.Multilevel.RowPrefixReadout μ (halfArrayRowProcess X)
        t k (lowerNoise k) (upperNoise k))
    (hNext : ∀ k < 2 * n - 2,
      HasCondDistrib (halfArrayRowProcess X k t)
        (InterlacingDiffusions.Multilevel.rowHistory (halfArrayRowProcess X) t (k + 1))
        ((link k).comap (fun p : Iic t → HalfArrayRow (k + 1) => p ⟨t, le_rfl⟩)
          (measurable_pi_apply _)) μ) :
    HasCondDistrib (X t)
      (InterlacingDiffusions.Multilevel.rowHistory (halfArrayRowProcess X) t (2 * n - 2))
      ((halfArrayGibbsKernel hn link).comap
        (fun p : Iic t → HalfArrayRow (2 * n - 2) => p ⟨t, le_rfl⟩)
        (measurable_pi_apply _)) μ := by
  apply halfArray_hasCondDistrib_of_lowerRows_posterior hn μ X hX link t
  exact halfArray_lowerRows_hasCondDistrib_of_gibbs_and_causal_rows
    μ X hX link t (topLevel hn) ν hInit V U lowerNoise upperNoise
    hLower hUpper hInitialNoise hNoise readout hNext

/-- Forgetting the top history in the stronger posterior gives the
fixed-time Gibbs law on the original half-array. -/
theorem halfArray_map_eq_of_history_posterior
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Time → Ω → HalfArray n)
    (link : ∀ k, Kernel (HalfArrayRow (k + 1)) (HalfArrayRow k))
    [∀ k, IsMarkovKernel (link k)] (t : Time)
    (hPosterior : HasCondDistrib (X t)
      (InterlacingDiffusions.Multilevel.rowHistory (halfArrayRowProcess X) t (2 * n - 2))
      ((halfArrayGibbsKernel hn link).comap
        (fun p : Iic t → HalfArrayRow (2 * n - 2) => p ⟨t, le_rfl⟩)
        (measurable_pi_apply _)) μ) :
    μ.map (X t) = halfArrayGibbsKernel hn link ∘ₘ
      (μ.map (halfArrayRowProcess X (2 * n - 2) t)) := by
  have hFixed : HasCondDistrib (X t) (halfArrayRowProcess X (2 * n - 2) t)
      (halfArrayGibbsKernel hn link) μ := hPosterior.comp_right
  have hSnd := congrArg (Measure.map (Prod.snd : HalfArrayRow (2 * n - 2) × HalfArray n → HalfArray n))
    hFixed.map_eq
  rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hFixed.aemeasurable] at hSnd
  change μ.map (X t) =
    ((μ.map (halfArrayRowProcess X (2 * n - 2) t)) ⊗ₘ halfArrayGibbsKernel hn link).snd at hSnd
  rw [Measure.snd_compProd] at hSnd
  exact hSnd

end MatrixBMDrift
