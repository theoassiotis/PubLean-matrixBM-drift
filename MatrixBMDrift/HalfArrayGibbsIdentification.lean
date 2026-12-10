module

public import MatrixBMDrift.HalfArrayPosterior
public import MatrixBMDrift.GibbsNormalization
public import MatrixBMDrift.AdjacentGibbsKernels

/-!
# Identification of the alternating link product with the Gibbs density

This file concerns deterministic sampling laws. The adjacent kernels may
be any Markov extensions agreeing with the literal links on strict
positive upper rows; their values elsewhere do not affect the result.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory

namespace MatrixBMDrift

/-- Coordinate identification of the last alternating row with `Row n`. -/
def halfArrayTopRowEquiv {n : ℕ} (hn : 0 < n) : HalfArrayRow (2 * n - 2) ≃ᵐ Row n :=
  halfArrayRowEquiv (by omega)

theorem halfArrayTopRowEquiv_apply {n : ℕ} (hn : 0 < n)
    (x : HalfArrayRow (2 * n - 2)) (i : Fin n) :
    halfArrayTopRowEquiv hn x i = x ⟨i.val, by have := i.isLt; omega⟩ := by
  rfl

theorem halfArrayTopRowEquiv_symm_apply {n : ℕ} (hn : 0 < n)
    (x : Row n) (i : Fin ((2 * n - 2 + 2) / 2)) :
    (halfArrayTopRowEquiv hn).symm x i = x ⟨i.val, by have := i.isLt; omega⟩ := by
  rfl

/-- The upstream link product on the actual half-array, now parameterized
by its top row in the paper's `Row n` carrier. -/
def alternatingHalfArrayKernel {n : ℕ} (hn : 0 < n)
    (same : ∀ m, Kernel (Row (m + 1)) (Row (m + 1)))
    (grow : ∀ m, Kernel (Row (m + 2)) (Row (m + 1)))
    [∀ m, IsMarkovKernel (same m)] [∀ m, IsMarkovKernel (grow m)] :
    Kernel (Row n) (HalfArray n) :=
  (halfArrayGibbsKernel hn (halfArrayAlternatingLink same grow)).comap
    (halfArrayTopRowEquiv hn).symm (halfArrayTopRowEquiv hn).symm.measurable

instance alternatingHalfArrayKernel_markov {n : ℕ} (hn : 0 < n)
    (same : ∀ m, Kernel (Row (m + 1)) (Row (m + 1)))
    (grow : ∀ m, Kernel (Row (m + 2)) (Row (m + 1)))
    [∀ m, IsMarkovKernel (same m)] [∀ m, IsMarkovKernel (grow m)] :
    IsMarkovKernel (alternatingHalfArrayKernel hn same grow) := by
  unfold alternatingHalfArrayKernel
  infer_instance

private def flatHalfArray (m : ℕ)
    (z : HalfArrayRow (2 * m) ×
      InterlacingDiffusions.Multilevel.LowerRows HalfArrayRow (2 * m)) : HalfArray (m + 1) :=
  fun k => halfArrayLowerRow (N := 2 * m + 1) z ⟨k.val, by have := k.isLt; omega⟩

private theorem flatHalfArray_step (m : ℕ)
    (z : HalfArrayRow (2 * m + 2))
    (y : HalfArrayRow (2 * m + 1))
    (u : HalfArrayRow (2 * m))
    (l : InterlacingDiffusions.Multilevel.LowerRows HalfArrayRow (2 * m)) :
    (fun k : Level (m + 1 + 1) =>
      halfArrayLowerRow (N := 2 * m + 2 + 1) (z, y, u, l) ⟨k.val, by have := k.isLt; omega⟩) =
      appendHalfArray (by omega : 0 < m + 1) (flatHalfArray m (u, l))
        (halfArrayRowEquiv (show (2 * m + 1 + 2) / 2 = m + 1 by omega) y)
        (halfArrayRowEquiv (show (2 * m + 2 + 2) / 2 = m + 1 + 1 by omega) z) := by
  let hn : 0 < m + 1 := by omega
  apply (gibbsArrayEquiv hn).injective
  rw [gibbsArrayEquiv_append, gibbsArrayEquiv_apply]
  apply Prod.ext
  · funext k i
    simp only [gibbsLowerArray, flatHalfArray, halfArrayLowerRow]
    have hk : k.val ≠ 2 * m + 2 := by have := k.isLt; omega
    have hk' : k.val ≠ 2 * m + 1 := by have := k.isLt; omega
    simp only [hk, hk', ↓reduceDIte]
  · apply Prod.ext
    · funext i
      have h : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
      simp [gibbsMiddleRow, h, halfArrayLowerRow, halfArrayRowEquiv]
      rfl
    · funext i
      have h : 2 * (m + 1 + 1) - 2 = 2 * m + 2 := by omega
      simp [topRow, topLevel, h, halfArrayLowerRow, halfArrayRowEquiv]
      rfl

private theorem measurable_flatHalfArray (m : ℕ) : Measurable (flatHalfArray m) :=
  Measurable.of_eval fun k => measurable_halfArrayLowerRow (N := 2 * m + 1)
    ⟨k.val, by have := k.isLt; omega⟩

private def flatAlternatingKernel (m : ℕ)
    (same : ∀ m, Kernel (Row (m + 1)) (Row (m + 1)))
    (grow : ∀ m, Kernel (Row (m + 2)) (Row (m + 1)))
    [∀ m, IsMarkovKernel (same m)] [∀ m, IsMarkovKernel (grow m)] :
    Kernel (Row (m + 1)) (HalfArray (m + 1)) :=
  ((Kernel.id ×ₖ InterlacingDiffusions.Multilevel.lowerRowsLink
    (halfArrayAlternatingLink same grow) (2 * m)).map (flatHalfArray m)).comap
    (halfArrayRowEquiv (halfArrayRow_width_even m)).symm
    (halfArrayRowEquiv (halfArrayRow_width_even m)).symm.measurable

private def encodedNestedKernel {n : ℕ}
    (link : ∀ k, Kernel (HalfArrayRow (k + 1)) (HalfArrayRow k))
    [∀ k, IsMarkovKernel (link k)]
    (N : ℕ) (hN : 2 * n - 1 ≤ N + 1) (hW : (N + 2) / 2 = n) :
    Kernel (Row n) (HalfArray n) :=
  ((Kernel.id ×ₖ InterlacingDiffusions.Multilevel.lowerRowsLink link N).map
    (fun z (k : Level n) => halfArrayLowerRow (N := N + 1) z ⟨k.val, by have := k.isLt; omega⟩)).comap
      (halfArrayRowEquiv hW).symm (halfArrayRowEquiv hW).symm.measurable

private theorem encodedNestedKernel_congr {n : ℕ}
    (link : ∀ k, Kernel (HalfArrayRow (k + 1)) (HalfArrayRow k))
    [∀ k, IsMarkovKernel (link k)]
    (N M : ℕ) (hN : 2 * n - 1 ≤ N + 1) (hM : 2 * n - 1 ≤ M + 1)
    (hW : (N + 2) / 2 = n) (hW' : (M + 2) / 2 = n) (h : N = M) :
    encodedNestedKernel link N hN hW = encodedNestedKernel link M hM hW' := by
  subst M
  rfl

private theorem alternatingHalfArrayKernel_eq_flat (m : ℕ)
    (same : ∀ m, Kernel (Row (m + 1)) (Row (m + 1)))
    (grow : ∀ m, Kernel (Row (m + 2)) (Row (m + 1)))
    [∀ m, IsMarkovKernel (same m)] [∀ m, IsMarkovKernel (grow m)] :
    alternatingHalfArrayKernel (by omega : 0 < m + 1) same grow =
      flatAlternatingKernel m same grow := by
  change encodedNestedKernel (n := m + 1) (halfArrayAlternatingLink same grow) (2 * (m + 1) - 2)
    (by omega) (by omega) = encodedNestedKernel (n := m + 1) (halfArrayAlternatingLink same grow) (2 * m)
    (by omega) (by omega)
  exact encodedNestedKernel_congr _ _ _ _ _ _ _ (by omega)

private theorem reindexedSame_congr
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

private theorem reindexedGrow_congr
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

private theorem alternatingLink_even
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
  exact reindexedSame_congr same _ _ _ _ hdiv _ _ _ _

private theorem alternatingLink_odd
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
  exact reindexedGrow_congr grow _ _ _ _ hdiv _ _ _ _

private theorem flatAlternatingKernel_step (m : ℕ)
    (same : ∀ m, Kernel (Row (m + 1)) (Row (m + 1)))
    (grow : ∀ m, Kernel (Row (m + 2)) (Row (m + 1)))
    [∀ m, IsMarkovKernel (same m)] [∀ m, IsMarkovKernel (grow m)]
    (z : Row (m + 2)) (f : HalfArray (m + 2) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ a, f a ∂flatAlternatingKernel (m + 1) same grow z) =
      ∫⁻ y, ∫⁻ u, ∫⁻ a, f (appendHalfArray (by omega : 0 < m + 1) a y z)
        ∂flatAlternatingKernel m same grow u ∂same m y ∂grow m z := by
  let link := halfArrayAlternatingLink same grow
  have hK : flatAlternatingKernel (m + 1) same grow =
      encodedNestedKernel (n := m + 2) link (2 * m + 2) (by omega) (by omega) := by
    exact encodedNestedKernel_congr link (2 * (m + 1)) (2 * m + 2)
      (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [hK]
  unfold encodedNestedKernel
  let encode : HalfArrayRow (2 * m + 2) ×
      InterlacingDiffusions.Multilevel.LowerRows HalfArrayRow (2 * m + 2) → HalfArray (m + 2) :=
    fun w k => halfArrayLowerRow (N := 2 * m + 2 + 1) w ⟨k.val, by have := k.isLt; omega⟩
  have hEncode : Measurable encode := Measurable.of_eval fun k =>
    measurable_halfArrayLowerRow (N := 2 * m + 2 + 1) ⟨k.val, by have := k.isLt; omega⟩
  change (∫⁻ a, f a ∂(((Kernel.id ×ₖ
    InterlacingDiffusions.Multilevel.lowerRowsLink link (2 * m + 2)).map encode).comap
      (halfArrayRowEquiv (show (2 * m + 2 + 2) / 2 = m + 2 by omega)).symm
      (halfArrayRowEquiv (show (2 * m + 2 + 2) / 2 = m + 2 by omega)).symm.measurable) z) = _
  rw [Kernel.comap_apply, Kernel.map_apply _ hEncode, lintegral_map hf hEncode,
    Kernel.lintegral_id_prod (f := fun a => f (encode a)) (hf.comp hEncode)]
  let up := halfArrayRowEquiv (show (2 * m + 2 + 2) / 2 = m + 2 by omega)
  let mid := halfArrayRowEquiv (halfArrayRow_width_odd m)
  let low := halfArrayRowEquiv (halfArrayRow_width_even m)
  change (∫⁻ b, f (encode (up.symm z, b)) ∂(link (2 * m + 1) ⊗ₖ
    (InterlacingDiffusions.Multilevel.lowerRowsLink link (2 * m + 1)).comap Prod.snd measurable_snd)
      (up.symm z)) = _
  rw [Kernel.lintegral_compProd (f := fun b => f (encode (up.symm z, b))) _ _ _
    ((hf.comp hEncode).comp measurable_prodMk_left)]
  simp only [Kernel.comap_apply]
  rw [show link (2 * m + 1) = ((grow m).map mid.symm).comap up up.measurable from
    alternatingLink_odd same grow m]
  rw [Kernel.comap_apply, Kernel.map_apply _ mid.symm.measurable,
    mid.symm.measurableEmbedding.lintegral_map]
  simp only [MeasurableEquiv.apply_symm_apply]
  apply lintegral_congr
  intro y
  change (∫⁻ b, f (encode (up.symm z, mid.symm y, b)) ∂(link (2 * m) ⊗ₖ
    (InterlacingDiffusions.Multilevel.lowerRowsLink link (2 * m)).comap Prod.snd measurable_snd)
      (mid.symm y)) = _
  rw [Kernel.lintegral_compProd (f := fun b => f (encode (up.symm z, mid.symm y, b))) _ _ _
    ((hf.comp hEncode).comp (measurable_const.prodMk
      (measurable_const.prodMk measurable_id)))]
  simp only [Kernel.comap_apply]
  rw [show link (2 * m) = ((same m).map low.symm).comap mid mid.measurable from
    alternatingLink_even same grow m]
  rw [Kernel.comap_apply, Kernel.map_apply _ low.symm.measurable,
    low.symm.measurableEmbedding.lintegral_map]
  simp only [MeasurableEquiv.apply_symm_apply]
  apply lintegral_congr
  intro u
  let g (a : HalfArray (m + 1)) := f (appendHalfArray (by omega : 0 < m + 1) a y z)
  have hg : Measurable g := by
    unfold g appendHalfArray
    fun_prop
  change _ = ∫⁻ a, g a ∂flatAlternatingKernel m same grow u
  unfold flatAlternatingKernel
  rw [Kernel.comap_apply, Kernel.map_apply _ (measurable_flatHalfArray m),
    lintegral_map hg (measurable_flatHalfArray m),
    Kernel.lintegral_id_prod (f := fun a => g (flatHalfArray m a))
      (hg.comp (measurable_flatHalfArray m))]
  apply lintegral_congr
  intro l
  dsimp only [g]
  change f ((fun k : Level (m + 1 + 1) =>
    halfArrayLowerRow (N := 2 * m + 2 + 1) (up.symm z, mid.symm y, low.symm u, l)
      ⟨k.val, _⟩)) = _
  rw [flatHalfArray_step]
  simp only [up, mid, low, MeasurableEquiv.apply_symm_apply]

/-- The upstream ordered product has the same two-link sampling recursion
as the literal Gibbs density: unequal link, equal link, then lower array. -/
theorem lintegral_alternatingHalfArrayKernel_step (m : ℕ)
    (same : ∀ m, Kernel (Row (m + 1)) (Row (m + 1)))
    (grow : ∀ m, Kernel (Row (m + 2)) (Row (m + 1)))
    [∀ m, IsMarkovKernel (same m)] [∀ m, IsMarkovKernel (grow m)]
    (z : Row (m + 2)) (f : HalfArray (m + 2) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ a, f a ∂alternatingHalfArrayKernel (by omega : 0 < m + 2) same grow z) =
      ∫⁻ y, ∫⁻ u, ∫⁻ a, f (appendHalfArray (by omega : 0 < m + 1) a y z)
        ∂alternatingHalfArrayKernel (by omega : 0 < m + 1) same grow u
        ∂same m y ∂grow m z := by
  rw [alternatingHalfArrayKernel_eq_flat (m + 1), flatAlternatingKernel_step m same grow z f hf]
  simp_rw [← alternatingHalfArrayKernel_eq_flat m]

theorem alternatingHalfArrayKernel_one
    (same : ∀ m, Kernel (Row (m + 1)) (Row (m + 1)))
    (grow : ∀ m, Kernel (Row (m + 2)) (Row (m + 1)))
    [∀ m, IsMarkovKernel (same m)] [∀ m, IsMarkovKernel (grow m)]
    (z : Row 1) : alternatingHalfArrayKernel (by omega : 0 < 1) same grow z =
      Measure.dirac (singletonHalfArray z) := by
  rw [alternatingHalfArrayKernel_eq_flat 0]
  unfold flatAlternatingKernel
  rw [Kernel.comap_apply, Kernel.map_apply _ (measurable_flatHalfArray 0)]
  simp only [InterlacingDiffusions.Multilevel.lowerRowsLink, Kernel.prod_apply,
    Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod_dirac,
    Measure.map_dirac' (measurable_flatHalfArray 0)]
  congr 1
  funext k i
  have hk : k.val = 0 := by have := k.isLt; change k.val < 2 * (0 + 1) - 1 at this; omega
  have hi : i.val = 0 := by have := i.isLt; change i.val < (k.val + 2) / 2 at this; omega
  simp only [flatHalfArray, halfArrayLowerRow, hk, ↓reduceDIte, singletonHalfArray]
  change z ⟨i.val, _⟩ = z 0
  congr 1
  exact Fin.ext hi

/-- A finite prefix of an arbitrary parameter stream. Assumptions below
are imposed only on the prefix used by the given finite half-array. -/
def gibbsRatePrefix (parameter : ℕ → ℝ) (n : ℕ) : Row n := fun i => parameter i.val

/-- Extend a supplied finite rate row. The extension values are unused by
the bounded kernel family and require no admissibility hypotheses. -/
def gibbsParameterExtension {n : ℕ} (rate : Row n) (k : ℕ) : ℝ :=
  if hk : k < n then rate ⟨k, hk⟩ else 0

@[simp]
theorem gibbsRatePrefix_parameterExtension {n : ℕ} (rate : Row n) :
    gibbsRatePrefix (gibbsParameterExtension rate) n = rate := by
  funext i
  simp [gibbsRatePrefix, gibbsParameterExtension, i.isLt]

/-- Appending the next rate gives the literal next finite prefix. -/
theorem gibbsRatePrefix_append (parameter : ℕ → ℝ) (n : ℕ) :
    appendParameter (gibbsRatePrefix parameter n) (parameter n) = gibbsRatePrefix parameter (n + 1) := by
  funext i
  unfold appendParameter gibbsRatePrefix
  split_ifs with hi
  · rfl
  · have : i.val = n := by have := i.isLt; omega
    rw [this]

private theorem ae_equalLevelLink_positive {n : ℕ} (D : DiffusionFamily)
    (rate : Row n) (θ : ℝ) (y : Row n) :
    ∀ᵐ x ∂equalLevelLink D rate θ y, x ∈ positiveChamber n := by
  unfold equalLevelLink densityOn
  exact ((ae_restrict_mem (measurableSet_equalFibre y)).filter_mono
    (withDensity_absolutelyContinuous _ _).ae_le).mono fun _ h => h.1

private theorem ae_unequalLevelLink_positive {n : ℕ} (D : DiffusionFamily)
    (rate : Row n) (θ : ℝ) (y : Row (n + 1)) :
    ∀ᵐ x ∂unequalLevelLink D rate θ y, x ∈ positiveChamber n := by
  unfold unequalLevelLink densityOn
  exact ((ae_restrict_mem (measurableSet_unequalFibre y)).filter_mono
    (withDensity_absolutelyContinuous _ _).ae_le).mono fun _ h => h.1

/-- The alternating upstream link product is exactly the deterministic
Gibbs measure of Proposition 4.16. Only parameter prefixes and link values
strictly below the supplied finite top row are assumed. -/
theorem alternatingHalfArrayKernel_eq_deterministicGibbs {n : ℕ} (hn : 0 < n)
    (D : DiffusionFamily) (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    (hzero : D.IsAdmissibleAt 0) (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    (parameter : ℕ → ℝ)
    (hrate : StrictMono (gibbsRatePrefix parameter n))
    (hr0 : ∀ i : Fin n, 0 ≤ parameter i.val)
    (hrD : ∀ i : Fin n, D.IsAdmissibleAt (parameter i.val))
    (same : ∀ m, Kernel (Row (m + 1)) (Row (m + 1)))
    (grow : ∀ m, Kernel (Row (m + 2)) (Row (m + 1)))
    [∀ m, IsMarkovKernel (same m)] [∀ m, IsMarkovKernel (grow m)]
    (hsame : ∀ m, m + 1 < n → ∀ y ∈ positiveChamber (m + 1),
      same m y = equalLevelLink D (gibbsRatePrefix parameter (m + 1)) (parameter (m + 1)) y)
    (hgrow : ∀ m, m + 1 < n → ∀ z ∈ positiveChamber (m + 2),
      grow m z = unequalLevelLink D (gibbsRatePrefix parameter (m + 1)) (parameter (m + 1)) z)
    (z : Row n) (hz : z ∈ positiveChamber n) :
    alternatingHalfArrayKernel hn same grow z =
      densityOn (gibbsReference hn z) {x | InHalfArray x}
        (gibbsDensity hn D.a D.b D.eigenfunction (gibbsRatePrefix parameter n)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      rw [alternatingHalfArrayKernel_one,
        deterministicGibbs_one D.a D.b D.eigenfunction (gibbsRatePrefix parameter 1) hz
          ((hrD 0).2.2.1 _ (hI ▸ hz.1 0)).ne']
    | succ m =>
      let rate := gibbsRatePrefix parameter (m + 1)
      let θ := parameter (m + 1)
      have hr : StrictMono rate := hrate.comp Fin.strictMono_castSucc
      have hr0' : ∀ i : Fin (m + 1), 0 ≤ parameter i.val := fun i => hr0 i.castSucc
      have hrD' : ∀ i : Fin (m + 1), D.IsAdmissibleAt (parameter i.val) := fun i => hrD i.castSucc
      have hordered : orderedParametersBelow rate θ :=
        ⟨hr0 (Fin.last (m + 1)), hr,
          fun i => ⟨hr0' i, hrate (Fin.castSucc_lt_last i)⟩⟩
      apply Measure.ext_of_lintegral
      intro f hf
      rw [lintegral_alternatingHalfArrayKernel_step m same grow z f hf,
        ← gibbsRatePrefix_append parameter (m + 1),
        lintegral_deterministicGibbs_step (by omega : 0 < m + 1) D hI hcoef hzero hentrance
          rate θ hordered hrD' (hrD (Fin.last (m + 1))) z hz f hf,
        hgrow m (by omega) z hz]
      apply lintegral_congr_ae
      filter_upwards [ae_unequalLevelLink_positive D rate θ z] with y hy
      rw [hsame m (by omega) y hy]
      apply lintegral_congr_ae
      filter_upwards [ae_equalLevelLink_positive D rate θ y] with u hu
      rw [ih (by omega) hr hr0' hrD'
        (fun k hk y hy => hsame k (by omega) y hy)
        (fun k hk z hz => hgrow k (by omega) z hz) u hu]

/-- Extract the top row and the nested lower product from an existing
finite half-array. -/
def halfArrayToTopRows {n : ℕ} (_hn : 0 < n) (x : HalfArray n) :
    HalfArrayRow (2 * n - 2) ×
      InterlacingDiffusions.Multilevel.LowerRows HalfArrayRow (2 * n - 2) :=
  (halfArrayRow x (2 * n - 2),
    InterlacingDiffusions.Multilevel.lowerRowsAt
      (fun k _ (x : HalfArray n) => halfArrayRow x k) 0 (2 * n - 2) x)

theorem measurable_halfArrayToTopRows {n : ℕ} (hn : 0 < n) :
    Measurable (halfArrayToTopRows hn) :=
  (measurable_halfArrayRow _).prodMk
    (InterlacingDiffusions.Multilevel.measurable_lowerRowsAt _
      (fun k _ => measurable_halfArrayRow k) 0 _)

private theorem halfArrayLowerRow_ext : ∀ {N : ℕ}
    (z w : InterlacingDiffusions.Multilevel.LowerRows HalfArrayRow N),
    (∀ k : Fin N, halfArrayLowerRow z k = halfArrayLowerRow w k) → z = w := by
  intro N
  induction N with
  | zero => intro z w _; exact @Subsingleton.elim PUnit _ z w
  | succ N ih =>
    intro z w h
    apply Prod.ext
    · have hh := h (Fin.last N)
      simpa [halfArrayLowerRow] using hh
    · apply ih
      intro k
      have hh := h k.castSucc
      have hk : k.val ≠ N := by have := k.isLt; omega
      simpa [halfArrayLowerRow, hk] using hh

@[simp]
theorem halfArrayToTopRows_halfArrayOfTopRows {n : ℕ} (hn : 0 < n)
    (z : HalfArrayRow (2 * n - 2) ×
      InterlacingDiffusions.Multilevel.LowerRows HalfArrayRow (2 * n - 2)) :
    halfArrayToTopRows hn (halfArrayOfTopRows hn z) = z := by
  apply Prod.ext
  · funext i
    have ht : 2 * n - 2 < 2 * n - 1 := by omega
    simp [halfArrayToTopRows, halfArrayRow_of_lt _ _ ht, halfArrayOfTopRows, halfArrayLowerRow]
  · apply halfArrayLowerRow_ext
    intro k
    simp only [halfArrayToTopRows, halfArrayLowerRow_lowerRowsAt]
    have hk : k.val < 2 * n - 1 := by have := k.isLt; omega
    rw [halfArrayRow_of_lt _ _ hk]
    change halfArrayLowerRow (N := (2 * n - 2) + 1) z ⟨k.val, _⟩ = _
    have hne : k.val ≠ 2 * n - 2 := by have := k.isLt; omega
    simp only [halfArrayLowerRow, hne, ↓reduceDIte]

@[simp]
theorem halfArrayOfTopRows_halfArrayToTopRows {n : ℕ} (hn : 0 < n) (x : HalfArray n) :
    halfArrayOfTopRows hn (halfArrayToTopRows hn x) = x :=
  halfArrayOfTopRows_process hn (fun _ x => x) 0 x

theorem halfArrayGibbsKernel_map_toTopRows {n : ℕ} (hn : 0 < n)
    (link : ∀ k, Kernel (HalfArrayRow (k + 1)) (HalfArrayRow k))
    [∀ k, IsMarkovKernel (link k)] :
    (halfArrayGibbsKernel hn link).map (halfArrayToTopRows hn) =
      Kernel.id ×ₖ InterlacingDiffusions.Multilevel.lowerRowsLink link (2 * n - 2) := by
  unfold halfArrayGibbsKernel
  rw [← Kernel.map_comp_right _ (measurable_halfArrayOfTopRows hn) (measurable_halfArrayToTopRows hn)]
  have he : halfArrayToTopRows hn ∘ halfArrayOfTopRows hn = id := by
    funext z
    exact halfArrayToTopRows_halfArrayOfTopRows hn z
  rw [he, Kernel.map_id]

theorem halfArrayToTopRows_process {Ω : Type*} {n : ℕ} (hn : 0 < n)
    (X : Time → Ω → HalfArray n) (t : Time) (ω : Ω) :
    halfArrayToTopRows hn (X t ω) =
      (halfArrayRowProcess X (2 * n - 2) t ω,
        InterlacingDiffusions.Multilevel.lowerRowsAt (halfArrayRowProcess X) t (2 * n - 2) ω) := by
  apply Prod.ext
  · rfl
  · have h : ∀ N, InterlacingDiffusions.Multilevel.lowerRowsAt
        (fun k _ (x : HalfArray n) => halfArrayRow x k) 0 N (X t ω) =
          InterlacingDiffusions.Multilevel.lowerRowsAt (halfArrayRowProcess X) t N ω := by
      intro N
      induction N with
      | zero => rfl
      | succ N ih =>
        exact congrArg (Prod.mk (halfArrayRow (X t ω) N)) ih
    exact h _

/-- A law sampled from the alternating product supplies the exact `hInit`
argument of the upstream causal induction, on the original sample space. -/
theorem halfArray_initial_link_product_of_law
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n)
    (μ : Measure Ω) (X : Time → Ω → HalfArray n) (hX₀ : Measurable (X 0))
    (same : ∀ m, Kernel (Row (m + 1)) (Row (m + 1)))
    (grow : ∀ m, Kernel (Row (m + 2)) (Row (m + 1)))
    [∀ m, IsMarkovKernel (same m)] [∀ m, IsMarkovKernel (grow m)]
    (M : Measure (Row n)) [IsProbabilityMeasure M]
    (hLaw : μ.map (X 0) = alternatingHalfArrayKernel hn same grow ∘ₘ M) :
    μ.map (fun ω =>
      (halfArrayRowProcess X (2 * n - 2) 0 ω,
        InterlacingDiffusions.Multilevel.lowerRowsAt (halfArrayRowProcess X) 0 (2 * n - 2) ω)) =
      (M.map (halfArrayTopRowEquiv hn).symm) ⊗ₘ
        InterlacingDiffusions.Multilevel.lowerRowsLink (halfArrayAlternatingLink same grow) (2 * n - 2) := by
  have hFunc : (fun ω =>
      (halfArrayRowProcess X (2 * n - 2) 0 ω,
        InterlacingDiffusions.Multilevel.lowerRowsAt (halfArrayRowProcess X) 0 (2 * n - 2) ω)) =
      halfArrayToTopRows hn ∘ X 0 := by
    funext ω
    exact (halfArrayToTopRows_process hn X 0 ω).symm
  rw [hFunc, ← Measure.map_map (measurable_halfArrayToTopRows hn) hX₀, hLaw,
    Measure.map_comp _ _ (measurable_halfArrayToTopRows hn)]
  unfold alternatingHalfArrayKernel
  rw [← Kernel.comap_map_comm _ (halfArrayTopRowEquiv hn).symm.measurable
    (measurable_halfArrayToTopRows hn), halfArrayGibbsKernel_map_toTopRows,
    Measure.compProd_eq_comp_prod]
  ext s hs
  rw [Measure.bind_apply hs (Kernel.aemeasurable _), Measure.bind_apply hs (Kernel.aemeasurable _),
    lintegral_map (Kernel.measurable_coe _ hs) (halfArrayTopRowEquiv hn).symm.measurable]
  rfl

/-- The paper's initial `gibbsLaw`, together with the finite-prefix link
identifications above, supplies the precise initial law consumed by
`halfArray_hasCondDistrib_of_gibbs_and_causal_rows`. -/
theorem halfArray_initial_link_product_of_gibbsLaw
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n)
    (D : DiffusionFamily) (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    (hzero : D.IsAdmissibleAt 0) (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    (parameter : ℕ → ℝ)
    (hrate : StrictMono (gibbsRatePrefix parameter n))
    (hr0 : ∀ i : Fin n, 0 ≤ parameter i.val)
    (hrD : ∀ i : Fin n, D.IsAdmissibleAt (parameter i.val))
    (same : ∀ m, Kernel (Row (m + 1)) (Row (m + 1)))
    (grow : ∀ m, Kernel (Row (m + 2)) (Row (m + 1)))
    [∀ m, IsMarkovKernel (same m)] [∀ m, IsMarkovKernel (grow m)]
    (hsame : ∀ m, m + 1 < n → ∀ y ∈ positiveChamber (m + 1),
      same m y = equalLevelLink D (gibbsRatePrefix parameter (m + 1)) (parameter (m + 1)) y)
    (hgrow : ∀ m, m + 1 < n → ∀ z ∈ positiveChamber (m + 2),
      grow m z = unequalLevelLink D (gibbsRatePrefix parameter (m + 1)) (parameter (m + 1)) z)
    (μ : Measure Ω) (X : Time → Ω → HalfArray n) (hX₀ : Measurable (X 0))
    (M : Measure (Row n)) [IsProbabilityMeasure M]
    (hM : M (positiveChamber n)ᶜ = 0)
    (hLaw : μ.map (X 0) = gibbsLaw hn D.a D.b D.eigenfunction (gibbsRatePrefix parameter n) M) :
    μ.map (fun ω =>
      (halfArrayRowProcess X (2 * n - 2) 0 ω,
        InterlacingDiffusions.Multilevel.lowerRowsAt (halfArrayRowProcess X) 0 (2 * n - 2) ω)) =
      (M.map (halfArrayTopRowEquiv hn).symm) ⊗ₘ
        InterlacingDiffusions.Multilevel.lowerRowsLink (halfArrayAlternatingLink same grow) (2 * n - 2) := by
  apply halfArray_initial_link_product_of_law hn μ X hX₀ same grow M
  rw [hLaw]
  unfold gibbsLaw
  apply Measure.bind_congr_right
  have hpos : ∀ᵐ z ∂M, z ∈ positiveChamber n := by
    rw [ae_iff]
    exact hM
  filter_upwards [hpos] with z hz
  exact (alternatingHalfArrayKernel_eq_deterministicGibbs hn D hI hcoef hzero hentrance
    parameter hrate hr0 hrD same grow hsame hgrow z hz).symm

private theorem gibbsRatePrefix_ordered {n : ℕ} (parameter : ℕ → ℝ)
    (hrate : StrictMono (gibbsRatePrefix parameter n))
    (hr0 : ∀ i : Fin n, 0 ≤ parameter i.val) (m : ℕ) (hm : m + 1 < n) :
    orderedParametersBelow (gibbsRatePrefix parameter (m + 1)) (parameter (m + 1)) := by
  refine ⟨hr0 ⟨m + 1, hm⟩, ?_, ?_⟩
  · intro i j hij
    exact hrate (show (⟨i.val, by omega⟩ : Fin n) < ⟨j.val, by omega⟩ from hij)
  · intro i
    exact ⟨hr0 ⟨i.val, by have := i.isLt; omega⟩,
      hrate (show (⟨i.val, by have := i.isLt; omega⟩ : Fin n) < ⟨m + 1, hm⟩ from i.isLt)⟩

/-- Equal-width Gibbs kernels below a finite top row. Unused indices
have a fixed Dirac Markov extension, with no extra admissibility demands. -/
def finiteGibbsSameKernel (D : DiffusionFamily) (parameter : ℕ → ℝ) (n m : ℕ) :
    Kernel (Row (m + 1)) (Row (m + 1)) :=
  if m + 1 < n then
    equalLevelKernel D (gibbsRatePrefix parameter (m + 1)) (parameter (m + 1))
  else Kernel.const _ (Measure.dirac 0)

/-- Unequal-width Gibbs kernels below a finite top row, with a Dirac
Markov extension at the unused indices. -/
def finiteGibbsGrowKernel (D : DiffusionFamily) (parameter : ℕ → ℝ) (n m : ℕ) :
    Kernel (Row (m + 2)) (Row (m + 1)) :=
  if m + 1 < n then
    unequalLevelKernel D (gibbsRatePrefix parameter (m + 1)) (parameter (m + 1))
  else Kernel.const _ (Measure.dirac 0)

theorem finiteGibbsSameKernel_isMarkovKernel {n : ℕ}
    (D : DiffusionFamily) (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    (hzero : D.IsAdmissibleAt 0) (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    (parameter : ℕ → ℝ) (hrate : StrictMono (gibbsRatePrefix parameter n))
    (hr0 : ∀ i : Fin n, 0 ≤ parameter i.val)
    (hrD : ∀ i : Fin n, D.IsAdmissibleAt (parameter i.val)) (m : ℕ) :
    IsMarkovKernel (finiteGibbsSameKernel D parameter n m) := by
  unfold finiteGibbsSameKernel
  split_ifs with hm
  · exact equalLevelKernel_isMarkovKernel hI hcoef hzero hentrance
      (gibbsRatePrefix_ordered parameter hrate hr0 m hm)
      (fun i => hrD ⟨i.val, by have := i.isLt; omega⟩) (hrD ⟨m + 1, hm⟩)
  · infer_instance

theorem finiteGibbsGrowKernel_isMarkovKernel {n : ℕ}
    (D : DiffusionFamily) (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    (hzero : D.IsAdmissibleAt 0) (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    (parameter : ℕ → ℝ) (hrate : StrictMono (gibbsRatePrefix parameter n))
    (hr0 : ∀ i : Fin n, 0 ≤ parameter i.val)
    (hrD : ∀ i : Fin n, D.IsAdmissibleAt (parameter i.val)) (m : ℕ) :
    IsMarkovKernel (finiteGibbsGrowKernel D parameter n m) := by
  unfold finiteGibbsGrowKernel
  split_ifs with hm
  · exact unequalLevelKernel_isMarkovKernel hI hcoef hzero hentrance
      (gibbsRatePrefix_ordered parameter hrate hr0 m hm)
      (fun i => hrD ⟨i.val, by have := i.isLt; omega⟩) (hrD ⟨m + 1, hm⟩)
  · infer_instance

theorem finiteGibbsSameKernel_apply {n : ℕ}
    (D : DiffusionFamily) (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    (parameter : ℕ → ℝ) (hrate : StrictMono (gibbsRatePrefix parameter n))
    (hr0 : ∀ i : Fin n, 0 ≤ parameter i.val)
    (hrD : ∀ i : Fin n, D.IsAdmissibleAt (parameter i.val))
    (m : ℕ) (hm : m + 1 < n) (y : Row (m + 1)) (hy : y ∈ positiveChamber (m + 1)) :
    finiteGibbsSameKernel D parameter n m y =
      equalLevelLink D (gibbsRatePrefix parameter (m + 1)) (parameter (m + 1)) y := by
  simp only [finiteGibbsSameKernel, hm, ↓reduceIte]
  exact equalLevelKernel_apply hI hcoef (gibbsRatePrefix_ordered parameter hrate hr0 m hm)
    (fun i => hrD ⟨i.val, by have := i.isLt; omega⟩) (hrD ⟨m + 1, hm⟩) hy

theorem finiteGibbsGrowKernel_apply {n : ℕ}
    (D : DiffusionFamily) (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    (parameter : ℕ → ℝ) (hrate : StrictMono (gibbsRatePrefix parameter n))
    (hr0 : ∀ i : Fin n, 0 ≤ parameter i.val)
    (hrD : ∀ i : Fin n, D.IsAdmissibleAt (parameter i.val))
    (m : ℕ) (hm : m + 1 < n) (z : Row (m + 2)) (hz : z ∈ positiveChamber (m + 2)) :
    finiteGibbsGrowKernel D parameter n m z =
      unequalLevelLink D (gibbsRatePrefix parameter (m + 1)) (parameter (m + 1)) z := by
  simp only [finiteGibbsGrowKernel, hm, ↓reduceIte]
  exact unequalLevelKernel_apply hI hcoef (gibbsRatePrefix_ordered parameter hrate hr0 m hm)
    (fun i => hrD ⟨i.val, by have := i.isLt; omega⟩) (hrD ⟨m + 1, hm⟩) hz

/-- The concrete finite alternating link family used by the receiving
posterior theorem. Only the relevant prefixes use the paper's links. -/
def finiteGibbsLink (D : DiffusionFamily) (parameter : ℕ → ℝ) (n : ℕ) :
    ∀ k, Kernel (HalfArrayRow (k + 1)) (HalfArrayRow k) :=
  halfArrayAlternatingLink (finiteGibbsSameKernel D parameter n) (finiteGibbsGrowKernel D parameter n)


/-- The growing link read in the usual coordinates of its two rows. -/
theorem finiteGibbsLink_odd (D : DiffusionFamily) (parameter : ℕ → ℝ) (n m : ℕ) :
    finiteGibbsLink D parameter n (2 * m + 1) =
      ((finiteGibbsGrowKernel D parameter n m).map
        (halfArrayRowEquiv (halfArrayRow_width_odd m)).symm).comap
        (halfArrayRowEquiv (show (2 * m + 1 + 1 + 2) / 2 = m + 2 by omega))
        (halfArrayRowEquiv (show (2 * m + 1 + 1 + 2) / 2 = m + 2 by omega)).measurable := by
  exact alternatingLink_odd _ _ m

theorem finiteGibbsLink_isMarkovKernel {n : ℕ}
    (D : DiffusionFamily) (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    (hzero : D.IsAdmissibleAt 0) (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    (parameter : ℕ → ℝ) (hrate : StrictMono (gibbsRatePrefix parameter n))
    (hr0 : ∀ i : Fin n, 0 ≤ parameter i.val)
    (hrD : ∀ i : Fin n, D.IsAdmissibleAt (parameter i.val)) (k : ℕ) :
    IsMarkovKernel (finiteGibbsLink D parameter n k) := by
  let := finiteGibbsSameKernel_isMarkovKernel D hI hcoef hzero hentrance parameter hrate hr0 hrD
  let := finiteGibbsGrowKernel_isMarkovKernel D hI hcoef hzero hentrance parameter hrate hr0 hrD
  unfold finiteGibbsLink
  infer_instance

/-- The concrete finite alternating product, parameterized by the top
row in its usual `Row n` coordinates. -/
def finiteGibbsArrayKernel {n : ℕ} (hn : 0 < n)
    (D : DiffusionFamily) (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    (hzero : D.IsAdmissibleAt 0) (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    (parameter : ℕ → ℝ) (hrate : StrictMono (gibbsRatePrefix parameter n))
    (hr0 : ∀ i : Fin n, 0 ≤ parameter i.val)
    (hrD : ∀ i : Fin n, D.IsAdmissibleAt (parameter i.val)) : Kernel (Row n) (HalfArray n) := by
  letI := finiteGibbsSameKernel_isMarkovKernel D hI hcoef hzero hentrance parameter hrate hr0 hrD
  letI := finiteGibbsGrowKernel_isMarkovKernel D hI hcoef hzero hentrance parameter hrate hr0 hrD
  exact alternatingHalfArrayKernel hn (finiteGibbsSameKernel D parameter n) (finiteGibbsGrowKernel D parameter n)

instance finiteGibbsArrayKernel_markov {n : ℕ} (hn : 0 < n)
    (D : DiffusionFamily) (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    (hzero : D.IsAdmissibleAt 0) (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    (parameter : ℕ → ℝ) (hrate : StrictMono (gibbsRatePrefix parameter n))
    (hr0 : ∀ i : Fin n, 0 ≤ parameter i.val)
    (hrD : ∀ i : Fin n, D.IsAdmissibleAt (parameter i.val)) :
    IsMarkovKernel (finiteGibbsArrayKernel hn D hI hcoef hzero hentrance parameter hrate hr0 hrD) := by
  let := finiteGibbsSameKernel_isMarkovKernel D hI hcoef hzero hentrance parameter hrate hr0 hrD
  let := finiteGibbsGrowKernel_isMarkovKernel D hI hcoef hzero hentrance parameter hrate hr0 hrD
  unfold finiteGibbsArrayKernel
  infer_instance

theorem finiteGibbsArrayKernel_eq_deterministicGibbs {n : ℕ} (hn : 0 < n)
    (D : DiffusionFamily) (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    (hzero : D.IsAdmissibleAt 0) (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    (parameter : ℕ → ℝ) (hrate : StrictMono (gibbsRatePrefix parameter n))
    (hr0 : ∀ i : Fin n, 0 ≤ parameter i.val)
    (hrD : ∀ i : Fin n, D.IsAdmissibleAt (parameter i.val))
    (z : Row n) (hz : z ∈ positiveChamber n) :
    finiteGibbsArrayKernel hn D hI hcoef hzero hentrance parameter hrate hr0 hrD z =
      densityOn (gibbsReference hn z) {x | InHalfArray x}
        (gibbsDensity hn D.a D.b D.eigenfunction (gibbsRatePrefix parameter n)) := by
  let := finiteGibbsSameKernel_isMarkovKernel D hI hcoef hzero hentrance parameter hrate hr0 hrD
  let := finiteGibbsGrowKernel_isMarkovKernel D hI hcoef hzero hentrance parameter hrate hr0 hrD
  unfold finiteGibbsArrayKernel
  exact alternatingHalfArrayKernel_eq_deterministicGibbs hn D hI hcoef hzero hentrance
    parameter hrate hr0 hrD _ _
    (finiteGibbsSameKernel_apply D hI hcoef parameter hrate hr0 hrD)
    (finiteGibbsGrowKernel_apply D hI hcoef parameter hrate hr0 hrD) z hz

theorem finiteGibbs_initial_link_product
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n)
    (D : DiffusionFamily) (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    (hzero : D.IsAdmissibleAt 0) (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    (parameter : ℕ → ℝ) (hrate : StrictMono (gibbsRatePrefix parameter n))
    (hr0 : ∀ i : Fin n, 0 ≤ parameter i.val)
    (hrD : ∀ i : Fin n, D.IsAdmissibleAt (parameter i.val))
    (μ : Measure Ω) (X : Time → Ω → HalfArray n) (hX₀ : Measurable (X 0))
    (M : Measure (Row n)) [IsProbabilityMeasure M] (hM : M (positiveChamber n)ᶜ = 0)
    (hLaw : μ.map (X 0) = gibbsLaw hn D.a D.b D.eigenfunction (gibbsRatePrefix parameter n) M) :
    μ.map (fun ω =>
      (halfArrayRowProcess X (2 * n - 2) 0 ω,
        InterlacingDiffusions.Multilevel.lowerRowsAt (halfArrayRowProcess X) 0 (2 * n - 2) ω)) =
      (M.map (halfArrayTopRowEquiv hn).symm) ⊗ₘ
        InterlacingDiffusions.Multilevel.lowerRowsLink (finiteGibbsLink D parameter n) (2 * n - 2) := by
  let := finiteGibbsSameKernel_isMarkovKernel D hI hcoef hzero hentrance parameter hrate hr0 hrD
  let := finiteGibbsGrowKernel_isMarkovKernel D hI hcoef hzero hentrance parameter hrate hr0 hrD
  exact halfArray_initial_link_product_of_gibbsLaw hn D hI hcoef hzero hentrance
    parameter hrate hr0 hrD _ _
    (finiteGibbsSameKernel_apply D hI hcoef parameter hrate hr0 hrD)
    (finiteGibbsGrowKernel_apply D hI hcoef parameter hrate hr0 hrD) μ X hX₀ M hM hLaw

theorem halfArrayTopRowEquiv_process {Ω : Type*} {n : ℕ} (hn : 0 < n)
    (X : Time → Ω → HalfArray n) (t : Time) (ω : Ω) :
    halfArrayTopRowEquiv hn (halfArrayRowProcess X (2 * n - 2) t ω) =
      topRow hn (X t ω) := by
  funext i
  rw [halfArrayTopRowEquiv_apply]
  unfold halfArrayRowProcess
  rw [halfArrayRow_of_lt _ _ (by omega)]
  rfl

/-- A process initialized by the paper's Gibbs law has the exact finite
Gibbs product as its full-history posterior, conditional on the adjacent
history laws and causal-noise readouts. These dynamical inputs remain
explicit and are not inferred from the reflecting SDE predicate. -/
theorem finiteGibbs_hasCondDistrib_of_gibbsLaw_and_causal_rows
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n)
    (D : DiffusionFamily) (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    (hzero : D.IsAdmissibleAt 0) (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    (parameter : ℕ → ℝ) (hrate : StrictMono (gibbsRatePrefix parameter n))
    (hr0 : ∀ i : Fin n, 0 ≤ parameter i.val)
    (hrD : ∀ i : Fin n, D.IsAdmissibleAt (parameter i.val))
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Time → Ω → HalfArray n) (hX : ∀ t, Measurable (X t))
    (M : Measure (Row n)) [IsProbabilityMeasure M] (hM : M (positiveChamber n)ᶜ = 0)
    (hLaw : μ.map (X 0) = gibbsLaw hn D.a D.b D.eigenfunction (gibbsRatePrefix parameter n) M)
    (t : Time)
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
        ((finiteGibbsLink D parameter n k).comap
          (fun p : Iic t → HalfArrayRow (k + 1) => p ⟨t, le_rfl⟩) (measurable_pi_apply _)) μ) :
    HasCondDistrib (X t)
      (InterlacingDiffusions.Multilevel.rowHistory (halfArrayRowProcess X) t (2 * n - 2))
      ((finiteGibbsArrayKernel hn D hI hcoef hzero hentrance parameter hrate hr0 hrD).comap
        (fun p : Iic t → HalfArrayRow (2 * n - 2) => halfArrayTopRowEquiv hn (p ⟨t, le_rfl⟩))
        ((halfArrayTopRowEquiv hn).measurable.comp (measurable_pi_apply _))) μ := by
  let := finiteGibbsLink_isMarkovKernel D hI hcoef hzero hentrance parameter hrate hr0 hrD
  have hInit := finiteGibbs_initial_link_product hn D hI hcoef hzero hentrance
    parameter hrate hr0 hrD μ X (hX 0) M hM hLaw
  let : IsProbabilityMeasure (M.map (halfArrayTopRowEquiv hn).symm) :=
    (Measure.isProbabilityMeasure_map_iff
      (halfArrayTopRowEquiv hn).symm.measurable.aemeasurable).mpr inferInstance
  have hKernel :
      (finiteGibbsArrayKernel hn D hI hcoef hzero hentrance parameter hrate hr0 hrD).comap
        (fun p : Iic t → HalfArrayRow (2 * n - 2) => halfArrayTopRowEquiv hn (p ⟨t, le_rfl⟩))
        ((halfArrayTopRowEquiv hn).measurable.comp (measurable_pi_apply _)) =
      (halfArrayGibbsKernel hn (finiteGibbsLink D parameter n)).comap
        (fun p : Iic t → HalfArrayRow (2 * n - 2) => p ⟨t, le_rfl⟩) (measurable_pi_apply _) := by
    ext p s hs
    simp only [finiteGibbsArrayKernel, alternatingHalfArrayKernel, Kernel.comap_apply,
      MeasurableEquiv.symm_apply_apply]
    rfl
  rw [hKernel]
  exact halfArray_hasCondDistrib_of_gibbs_and_causal_rows hn μ X hX
    (finiteGibbsLink D parameter n) t (M.map (halfArrayTopRowEquiv hn).symm) hInit
    V U lowerNoise upperNoise hLower hUpper hInitialNoise hNoise readout hNext

/-- The exact fixed-time Gibbs law follows from the history posterior and
strict positive support of its current top row. The top distribution is
the actual time-`t` marginal of the supplied process. -/
theorem finiteGibbs_map_eq_gibbsLaw_of_history_posterior
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n)
    (D : DiffusionFamily) (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    (hzero : D.IsAdmissibleAt 0) (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    (parameter : ℕ → ℝ) (hrate : StrictMono (gibbsRatePrefix parameter n))
    (hr0 : ∀ i : Fin n, 0 ≤ parameter i.val)
    (hrD : ∀ i : Fin n, D.IsAdmissibleAt (parameter i.val))
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Time → Ω → HalfArray n) (t : Time)
    (hPosterior : HasCondDistrib (X t)
      (InterlacingDiffusions.Multilevel.rowHistory (halfArrayRowProcess X) t (2 * n - 2))
      ((finiteGibbsArrayKernel hn D hI hcoef hzero hentrance parameter hrate hr0 hrD).comap
        (fun p : Iic t → HalfArrayRow (2 * n - 2) => halfArrayTopRowEquiv hn (p ⟨t, le_rfl⟩))
        ((halfArrayTopRowEquiv hn).measurable.comp (measurable_pi_apply _))) μ)
    (hTop : (μ.map (fun ω => topRow hn (X t ω))) (positiveChamber n)ᶜ = 0) :
    μ.map (X t) = gibbsLaw hn D.a D.b D.eigenfunction (gibbsRatePrefix parameter n)
      (μ.map (fun ω => topRow hn (X t ω))) := by
  let K := finiteGibbsArrayKernel hn D hI hcoef hzero hentrance parameter hrate hr0 hrD
  have hFixed : HasCondDistrib (X t) (fun ω => topRow hn (X t ω)) K μ := by
    convert hPosterior.comp_right using 1
    funext ω
    exact (halfArrayTopRowEquiv_process hn X t ω).symm
  have hSnd := congrArg
    (Measure.map (Prod.snd : Row n × HalfArray n → HalfArray n)) hFixed.map_eq
  rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hFixed.aemeasurable] at hSnd
  change μ.map (X t) = ((μ.map (fun ω => topRow hn (X t ω))) ⊗ₘ K).snd at hSnd
  rw [Measure.snd_compProd] at hSnd
  rw [hSnd]
  unfold gibbsLaw
  apply Measure.bind_congr_right
  have hpos : ∀ᵐ z ∂μ.map (fun ω => topRow hn (X t ω)), z ∈ positiveChamber n := by
    rw [ae_iff]
    exact hTop
  filter_upwards [hpos] with z hz
  exact finiteGibbsArrayKernel_eq_deterministicGibbs hn D hI hcoef hzero hentrance
    parameter hrate hr0 hrD z hz

end MatrixBMDrift
