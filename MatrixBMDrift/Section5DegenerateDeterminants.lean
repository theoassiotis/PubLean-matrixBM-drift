module

public import MatrixBMDrift.Section5DegenerateDeterminantBasis
public import MatrixBMDrift.Section5DegenerateWeights

/-! The determinant representations in Remark 5.1, obtained by integrating
the finite determinants across each exact interlacing fibre. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Matrix Set MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw

namespace MatrixBMDrift

private theorem det_left_boundary_column_increments {n : ℕ}
    (A : Fin n → Fin (n+1) → ℝ) :
    (Matrix.of fun i j : Fin n => A i j.succ - A i j.castSucc).det =
      (Matrix.of fun i j : Fin (n+1) => Fin.cases 1 (fun i => A i j) i).det := by
  let B : Fin (n+1) → Fin (n+1) → ℝ := fun i j => Fin.cases 1 (fun i => A i j) i
  let Δ : Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
    Matrix.of fun i j => B i j - Fin.cons (α := fun _ => ℝ) 0 (B i) j.castSucc
  have hdet : Δ.det = (Matrix.of B).det := det_adjacent_column_increment B
  have hfirst : Δ 0 0 = 1 := by simp [Δ, B]
  have hrest (j : Fin n) : Δ 0 j.succ = 0 := by simp [Δ, B]
  have hminor : Δ.submatrix Fin.succ (0 : Fin (n+1)).succAbove =
      Matrix.of (fun i j : Fin n => A i j.succ - A i j.castSucc) := by
    ext i j
    simp [Δ, B]
  rw [det_succ_row_zero, Fin.sum_univ_succ] at hdet
  simpa only [hfirst, hrest, Fin.val_zero, pow_zero, one_mul, mul_zero, zero_mul,
    Finset.sum_const_zero, add_zero, hminor, B] using hdet

private theorem initialPrimitive_sub_eq {f : ℝ → ℝ} {l u : ℝ} (hl : 0 ≤ l) (hlu : l ≤ u)
    (hF : IntegrableOn f (Ioo 0 u)) :
    (∫ z in Ioo l u, f z) = (∫ z in Ioo 0 u, f z) - ∫ z in Ioo 0 l, f z := by
  have hFl : IntegrableOn f (Ioo 0 l) := hF.mono_set (Ioo_subset_Ioo_right hlu)
  have hFu : IntegrableOn f (Ioo l u) := hF.mono_set (Ioo_subset_Ioo_left hl)
  have h1 := (intervalIntegrable_iff_integrableOn_Ioo_of_le hl).mpr hFl
  have h2 := (intervalIntegrable_iff_integrableOn_Ioo_of_le hlu).mpr hFu
  simp only [restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le hl,
    ← intervalIntegral.integral_of_le hlu, ← intervalIntegral.integral_of_le (hl.trans hlu)]
  linarith [intervalIntegral.integral_add_adjacent_intervals h1 h2]

private theorem fibreNormalizer_eq_det {n m : ℕ}
    {weak : Set (Row m × Row n)} (hw : IsClosed weak)
    (w : ℝ → ℝ≥0∞) (hwM : Measurable w) (hwF : ∀ x, w x ≠ ∞)
    (v : ℝ → ℝ) (hv : ∀ x > 0, w x = ENNReal.ofReal (v x) ∧ 0 ≤ v x)
    {H : interiorStrictChamber (Ioi 0) n → ℝ≥0∞} (hH : Measurable H)
    (p : Fin n → ℝ → ℝ)
    (hRep : ∀ x, H x = ENNReal.ofReal (Matrix.of fun i j => p i (x.val j)).det)
    (hPos : ∀ x, 0 < H x)
    (y : interiorStrictChamber (Ioi 0) m) (l u : Row n)
    (hBox : physicalLiveYFibre (weak := weak) y =ᵐ[volume] univ.pi (fun i => Ioo (l i) (u i)))
    (hInt : ∀ i j, IntegrableOn (fun z => v z * p i z) (Ioo (l j) (u j))) :
    kernelNormalizer (physicalWeightedFibreKernel isOpen_Ioi hw w) (H ∘ liveYProjection) y =
      ENNReal.ofReal ((Matrix.of fun i j => ∫ z in Ioo (l j) (u j), v z * p i z).det) := by
  obtain ⟨g, _, hg, he⟩ := kernelNormalizer_physicalWeightedFibreKernel_Y isOpen_Ioi hw hwM hwF hH
  rw [he y]
  let F := physicalLiveYFibre (weak := weak) y
  let e (z : Row n) := (Matrix.of fun i j => v (z j) * p i (z j)).det
  have hFM : MeasurableSet F := measurableSet_physicalLiveYFibre isOpen_Ioi hw y
  obtain ⟨hEI,hED⟩ := integral_det_columns_fibre l u hBox (fun i _ z => v z * p i z) hInt
  have hdata {z : Row n} (hz : z ∈ F) :
      ∃ x : interiorStrictChamber (Ioi 0) n, x.val = z := by
    change (y.val, z) ∈ interlacingLiveSet weak (Ioi 0) (Ioi 0) at hz
    exact ⟨⟨z,hz.2.1,hz.2.2.2⟩,rfl⟩
  have hdet (z : Row n) :
      e z = (∏ i, v (z i)) * (Matrix.of fun i j => p i (z j)).det := by
    exact Matrix.det_mul_row (fun j => v (z j)) (Matrix.of fun i j => p i (z j))
  calc
    _ = ∫⁻ z in F, ENNReal.ofReal (e z) := by
      apply setLIntegral_congr_fun hFM
      intro z hz
      obtain ⟨x,rfl⟩ := hdata hz
      dsimp only
      rw [hg x, hRep x, hdet, ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ => (hv _ (x.property.2 i)).2),
        ENNReal.ofReal_prod_of_nonneg (fun i _ => (hv _ (x.property.2 i)).2)]
      congr 1
      exact Finset.prod_congr rfl (fun i _ => (hv _ (x.property.2 i)).1)
    _ = ENNReal.ofReal (∫ z in F, e z) := by
      symm
      apply ofReal_integral_eq_lintegral_ofReal hEI
      filter_upwards [ae_restrict_mem hFM] with z hz
      obtain ⟨x,rfl⟩ := hdata hz
      have hp := hPos x
      rw [hRep x, ENNReal.ofReal_pos] at hp
      change 0 ≤ e x.val
      rw [hdet]
      exact mul_nonneg (Finset.prod_nonneg fun i _ => (hv _ (x.property.2 i)).2) hp.le
    _ = _ := congrArg ENNReal.ofReal hED

private theorem equalPush_primitive_determinant {a b : ℝ → ℝ} {n : ℕ}
    (R : ScalarDiffusionRegularOn a b (Ioi 0)) (hE : EntranceZeroNaturalInfinity a b)
    {H : interiorStrictChamber (Ioi 0) n → ℝ≥0∞} (hH : Measurable H)
    (hPos : ∀ x, 0 < H x)
    (hRep : ∀ x, H x = ENNReal.ofReal
      (Matrix.of fun i j : Fin n => degeneratePrimalBasis a b i.val (x.val j)).det)
    (y : interiorStrictChamber (Ioi 0) n) :
    degenerateEqualPush a b H y = ENNReal.ofReal
      (Matrix.of fun i j : Fin n => degenerateDualBasis a b i.val (y.val j)).det := by
  let l := equalFibreLeft y.val
  have hL0 (i : Fin n) : 0 ≤ l i := by
    cases n with
    | zero => exact i.elim0
    | succ n =>
      refine Fin.cases (by simp [l,equalFibreLeft]) (fun j => ?_) i
      simpa only [l,equalFibreLeft,Fin.castSucc_succ,Fin.cons_succ] using (y.property.2 j.castSucc).le
  have hLU (i : Fin n) : l i ≤ y.val i := by
    cases n with
    | zero => exact i.elim0
    | succ n =>
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa only [l,equalFibreLeft,Fin.castSucc_zero,Fin.cons_zero] using (y.property.2 0).le
      · simpa only [l,equalFibreLeft,Fin.castSucc_succ,Fin.cons_succ] using
          y.property.1.monotone (show j.castSucc ≤ j.succ from Nat.le_succ _)
  have hbox : physicalLiveYFibre (weak := {z | InterlacingDiffusions.equalInterlaces z.1 z.2}) y
      =ᵐ[volume] univ.pi (fun i => Ioo (l i) (y.val i)) := by
    rw [equalFibre_eq_upstream]
    exact equal_fibre_ae_eq ⟨y.property.2,y.property.1.monotone⟩
  have hInt0 (i j : Fin n) := (degenerateDualBasis_eq_integral R hE i.val (y.val j)).1
  change kernelNormalizer _ _ y = _
  rw [fibreNormalizer_eq_det (isClosed_equalInterlacing n) (degenerateSpeed a b)
    (measurable_degenerateSpeed R) (fun _ => ENNReal.ofReal_ne_top) (speedDensity a b)
    (fun z hz => ⟨degenerateSpeed_of_pos a b hz,
      (inv_pos.mpr (mul_pos (R.positive z hz) (scaleDensity_pos a b z))).le⟩)
    hH (fun i z => degeneratePrimalBasis a b i.val z) hRep hPos y l y.val hbox
    (fun i j => (hInt0 i j).mono_set (Ioo_subset_Ioo_left (hL0 j)))]
  congr 1
  let G (i j : Fin n) := degenerateDualBasis a b i.val (y.val j)
  change _ = (Matrix.of G).det
  rw [← det_adjacent_column_increment G]
  congr 1
  ext i j
  simp only [Matrix.of_apply]
  rw [initialPrimitive_sub_eq (hL0 j) (hLU j) (hInt0 i j),
    ← (degenerateDualBasis_eq_integral R hE i.val (y.val j)).2,
    ← (degenerateDualBasis_eq_integral R hE i.val (l j)).2]
  have hleft : degenerateDualBasis a b i.val (l j) =
      Fin.cons (α := fun _ => ℝ) 0 (G i) j.castSucc := by
    cases n with
    | zero => exact j.elim0
    | succ n =>
      refine Fin.cases ?_ (fun q => ?_) j
      · simp [l,equalFibreLeft,degenerateDualBasis,degenerateDualBasisNN]
      · simp [l,equalFibreLeft,G]
  rw [hleft]

private theorem unequalPush_primitive_determinant {a b : ℝ → ℝ} {n : ℕ}
    (R : ScalarDiffusionRegularOn a b (Ioi 0)) (hE : EntranceZeroNaturalInfinity a b)
    {H : interiorStrictChamber (Ioi 0) n → ℝ≥0∞} (hH : Measurable H)
    (hPos : ∀ x, 0 < H x)
    (hRep : ∀ x, H x = ENNReal.ofReal
      (Matrix.of fun i j : Fin n => degenerateDualBasis a b i.val (x.val j)).det)
    (y : interiorStrictChamber (Ioi 0) (n+1)) :
    degenerateUnequalPush a b H y = ENNReal.ofReal
      (Matrix.of fun i j : Fin (n+1) => degeneratePrimalBasis a b i.val (y.val j)).det := by
  let l : Row n := fun i => y.val i.castSucc
  let u : Row n := fun i => y.val i.succ
  have hbox : physicalLiveYFibre (weak := {z | InterlacingDiffusions.unequalInterlaces z.1 z.2}) y
      =ᵐ[volume] univ.pi (fun i => Ioo (l i) (u i)) := by
    rw [unequalFibre_eq_upstream]
    exact unequal_fibre_ae_eq ⟨y.property.2,y.property.1.monotone⟩
  have hL0 (i : Fin n) : 0 ≤ l i := (y.property.2 i.castSucc).le
  have hLU (i : Fin n) : l i ≤ u i :=
    y.property.1.monotone (show i.castSucc ≤ i.succ from Nat.le_succ _)
  have hInt0 (i j : Fin n) := (degeneratePrimalBasis_succ_eq_integral R hE i.val (u j)).1
  change kernelNormalizer _ _ y = _
  rw [fibreNormalizer_eq_det (isClosed_unequalInterlacing n) (degenerateScale a b)
    (measurable_degenerateScale R) (fun _ => ENNReal.ofReal_ne_top) (scaleDensity a b)
    (fun z hz => ⟨degenerateScale_of_pos a b hz,(scaleDensity_pos a b z).le⟩)
    hH (fun i z => degenerateDualBasis a b i.val z) hRep hPos y l u hbox
    (fun i j => (hInt0 i j).mono_set (Ioo_subset_Ioo_left (hL0 j)))]
  congr 1
  let G (i : Fin n) (j : Fin (n+1)) := degeneratePrimalBasis a b (i.val+1) (y.val j)
  have hG : (Matrix.of fun i j : Fin (n+1) => degeneratePrimalBasis a b i.val (y.val j)) =
      Matrix.of (fun i j : Fin (n+1) => Fin.cases 1 (fun q => G q j) i) := by
    ext i j
    refine Fin.cases ?_ (fun q => ?_) i
    · simp
    · rfl
  rw [hG, ← det_left_boundary_column_increments G]
  congr 1
  ext i j
  simp only [Matrix.of_apply]
  rw [initialPrimitive_sub_eq (hL0 j) (hLU j) (hInt0 i j),
    ← (degeneratePrimalBasis_succ_eq_integral R hE i.val (u j)).2,
    ← (degeneratePrimalBasis_succ_eq_integral R hE i.val (l j)).2]

/-- Remark 5.1 at every positive width. The real scale-speed primitives give
both recursive harmonic determinants, with all normalization constants fixed. -/
theorem degenerateWeights_eq_determinants {a b : ℝ → ℝ}
    (R : ScalarDiffusionRegularOn a b (Ioi 0)) (hE : EntranceZeroNaturalInfinity a b) (n : ℕ) :
    (∀ x : interiorStrictChamber (Ioi 0) (n+1), degeneratePrimalWeight a b n x =
      ENNReal.ofReal
        (Matrix.of fun i j : Fin (n+1) => degeneratePrimalBasis a b i.val (x.val j)).det) ∧
    (∀ x : interiorStrictChamber (Ioi 0) (n+1), degenerateDualWeight a b n x =
      ENNReal.ofReal
        (Matrix.of fun i j : Fin (n+1) => degenerateDualBasis a b i.val (x.val j)).det) := by
  have hNext (n : ℕ) (hP : ∀ x : interiorStrictChamber (Ioi 0) (n+1),
      degeneratePrimalWeight a b n x = ENNReal.ofReal
        (Matrix.of fun i j : Fin (n+1) => degeneratePrimalBasis a b i.val (x.val j)).det) :
      ∀ x : interiorStrictChamber (Ioi 0) (n+1),
        degenerateDualWeight a b n x = ENNReal.ofReal
          (Matrix.of fun i j : Fin (n+1) => degenerateDualBasis a b i.val (x.val j)).det :=
    equalPush_primitive_determinant R hE (measurable_degeneratePrimalWeight a b n)
      (fun x => (degeneratePrimalWeight_pos_finite R hE n x).1) hP
  induction n with
  | zero =>
    have hP (x : interiorStrictChamber (Ioi 0) 1) : degeneratePrimalWeight a b 0 x =
        ENNReal.ofReal
          (Matrix.of fun i j : Fin 1 => degeneratePrimalBasis a b i.val (x.val j)).det := by
      simp [degeneratePrimalWeight]
    exact ⟨hP,hNext 0 hP⟩
  | succ n ih =>
    have hP (x : interiorStrictChamber (Ioi 0) (n+2)) : degeneratePrimalWeight a b (n+1) x =
        ENNReal.ofReal
          (Matrix.of fun i j : Fin (n+2) => degeneratePrimalBasis a b i.val (x.val j)).det :=
      unequalPush_primitive_determinant R hE (measurable_degenerateDualWeight a b n)
        (fun x => (degenerateDualWeight_pos_finite R hE n x).1) ih.2 x
    exact ⟨hP,hNext (n+1) hP⟩

end MatrixBMDrift
