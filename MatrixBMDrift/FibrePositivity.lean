module

public import MatrixBMDrift.FibreNormalizers
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal

namespace MatrixBMDrift

theorem measurableSet_positiveChamber (n : ℕ) : MeasurableSet (positiveChamber n) := by
  simp only [positiveChamber, orderedIn, StrictMono, ofPred_and, ofPred_forall]
  apply MeasurableSet.inter
  · exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (measurable_pi_apply i)
  · exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)

theorem measurableSet_equalFibre {n : ℕ} (y : Row n) :
    MeasurableSet {x | x ∈ positiveChamber n ∧ equalInterlaces x y} := by
  change MeasurableSet (positiveChamber n ∩ {x | equalInterlaces x y})
  refine (measurableSet_positiveChamber n).inter ?_
  simp only [equalInterlaces, ofPred_and, ofPred_forall]
  exact (MeasurableSet.iInter fun i => measurableSet_le (measurable_pi_apply i) measurable_const).inter
    (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      measurableSet_le measurable_const (measurable_pi_apply j))

theorem measurableSet_unequalFibre {n : ℕ} (y : Row (n + 1)) :
    MeasurableSet {x | x ∈ positiveChamber n ∧ unequalInterlaces x y} := by
  change MeasurableSet (positiveChamber n ∩ {x | unequalInterlaces x y})
  refine (measurableSet_positiveChamber n).inter ?_
  simp only [unequalInterlaces, ofPred_forall, ofPred_and]
  exact MeasurableSet.iInter fun i =>
    (measurableSet_le measurable_const (measurable_pi_apply i)).inter
      (measurableSet_le (measurable_pi_apply i) measurable_const)

private def equalBoxLeft {n : ℕ} (y : Row n) (i : Fin n) : ℝ :=
  Fin.cons (α := fun _ => ℝ) 0 y i.castSucc

private theorem equalBoxLeft_lt {n : ℕ} {y : Row n} (hy : y ∈ positiveChamber n)
    (i : Fin n) : equalBoxLeft y i < y i := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    refine Fin.cases ?_ (fun k => ?_) i
    · simpa [equalBoxLeft] using hy.1 0
    · simpa [equalBoxLeft] using hy.2 (show k.castSucc < k.succ from by
        change k.val < k.val + 1
        omega)

private theorem equalBox_subset_fibre {n : ℕ} {y : Row n} (hy : y ∈ positiveChamber n) :
    univ.pi (fun i => Ioo (equalBoxLeft y i) (y i)) ⊆
      {x | x ∈ positiveChamber n ∧ equalInterlaces x y} := by
  intro x hx
  simp only [mem_univ_pi] at hx
  have hl (i : Fin n) : 0 ≤ equalBoxLeft y i := by
    cases n with
    | zero => exact i.elim0
    | succ n =>
      refine Fin.cases (by simp [equalBoxLeft]) (fun k => ?_) i
      simpa [equalBoxLeft] using (hy.1 k.castSucc).le
  have hsep (i j : Fin n) (hij : i < j) : y i ≤ equalBoxLeft y j := by
    cases n with
    | zero => exact i.elim0
    | succ n =>
      revert hij
      refine Fin.cases (fun h => (Fin.not_lt_zero i h).elim) (fun k h => ?_) j
      simpa [equalBoxLeft] using hy.2.monotone (show i ≤ k.castSucc from Nat.le_of_lt_succ h)
  refine ⟨⟨fun i => (hl i).trans_lt (hx i).1, ?_⟩, ?_⟩
  · intro i j hij
    exact (hx i).2.trans_le ((hsep i j hij).trans (hx j).1.le)
  · refine ⟨fun i => (hx i).2.le, ?_⟩
    intro i j hij
    exact (hsep i j (show i < j from by change i.val < j.val; omega)).trans (hx j).1.le

/-- Every strict equal-level fibre has positive Lebesgue measure. -/
theorem volume_equalFibre_pos {n : ℕ} {y : Row n} (hy : y ∈ positiveChamber n) :
    0 < volume {x | x ∈ positiveChamber n ∧ equalInterlaces x y} := by
  refine lt_of_lt_of_le ?_ (measure_mono (equalBox_subset_fibre hy))
  rw [Real.volume_pi_Ioo]
  exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ =>
    (ENNReal.ofReal_pos.mpr (sub_pos.mpr (equalBoxLeft_lt hy i))).ne')

/-- Every strict unequal-level fibre has positive Lebesgue measure. -/
theorem volume_unequalFibre_pos {n : ℕ} {y : Row (n + 1)} (hy : y ∈ positiveChamber (n + 1)) :
    0 < volume {x | x ∈ positiveChamber n ∧ unequalInterlaces x y} := by
  have hsub : univ.pi (fun i : Fin n => Ioo (y i.castSucc) (y i.succ)) ⊆
      {x | x ∈ positiveChamber n ∧ unequalInterlaces x y} := by
    intro x hx
    simp only [mem_univ_pi] at hx
    refine ⟨⟨fun i => (hy.1 i.castSucc).trans (hx i).1, ?_⟩,
      fun i => ⟨(hx i).1.le, (hx i).2.le⟩⟩
    intro i j hij
    exact (hx i).2.trans_le ((hy.2.monotone (show i.succ ≤ j.castSucc from
      Nat.succ_le_of_lt hij)).trans (hx j).1.le)
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [Real.volume_pi_Ioo]
  exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ =>
    (ENNReal.ofReal_pos.mpr (sub_pos.mpr
      (hy.2 (show i.castSucc < i.succ from by change i.val < i.val + 1; omega)))).ne')

private theorem setIntegral_pos_of_pos {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {A : Set α} {f : α → ℝ} (hA : MeasurableSet A)
    (hμ : 0 < μ A) (hi : IntegrableOn f A μ) (hf : ∀ x ∈ A, 0 < f x) :
    0 < ∫ x in A, f x ∂μ := by
  apply (integral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_mem hA).mono (fun x hx => (hf x hx).le)) hi).mpr
  have hs : A ⊆ Function.support f := fun x hx => (hf x hx).ne'
  exact (hμ.trans_eq (Measure.restrict_apply_self μ A).symm).trans_le (measure_mono hs)

/-- Positive eigenfunction denominators preserve strict positivity of the determinant. -/
theorem relativeDeterminantH_pos {n : ℕ} {D : DiffusionFamily} {rate : Row n} {θ : ℝ}
    (hI : D.interval = Ioi 0) (hθD : D.IsAdmissibleAt θ) {x : Row n}
    (hx : x ∈ positiveChamber n) (hH : 0 < determinantH D.eigenfunction rate x) :
    0 < relativeDeterminantH D.eigenfunction rate θ x := by
  exact div_pos hH (Finset.prod_pos fun i _ => hθD.2.2.1 (x i) (hI ▸ hx.1 i))

/-- The equal-level integrand is strictly positive whenever its eigenfunction determinant is. -/
theorem equalLinkWeight_pos {n : ℕ} {D : DiffusionFamily} {rate : Row n} {θ : ℝ}
    (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    (hθD : D.IsAdmissibleAt θ) {x : Row n} (hx : x ∈ positiveChamber n)
    (hH : 0 < determinantH D.eigenfunction rate x) :
    0 < equalLinkWeight D rate θ x := by
  apply mul_pos (relativeDeterminantH_pos hI hθD hx hH)
  apply Finset.prod_pos
  intro i _
  exact inv_pos.mpr (mul_pos (hcoef.2.2.2 (x i) (hI ▸ hx.1 i)) (scaleDensity_pos _ _ _))

/-- Scale densities preserve strict positivity of the complementary determinant. -/
theorem unequalLinkWeight_pos {n : ℕ} {D : DiffusionFamily} {rate : Row n} {θ : ℝ}
    {x : Row n} (hH : 0 < dualWeight D.a D.b D.eigenfunction rate θ x) :
    0 < unequalLinkWeight D rate θ x := by
  exact mul_pos hH (Finset.prod_pos fun i _ => scaleDensity_pos _ _ _)

private theorem positiveChamber_weak {n : ℕ} {y : Row n} (hy : y ∈ positiveChamber n) :
    weakPositiveRow y := ⟨hy.1, hy.2.monotone⟩

/-- The alternating fibre normalizations prove positivity at every rank,
starting with the empty determinant. -/
theorem determinantH_pos_and_dualWeight_pos (D : DiffusionFamily)
    (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    (hzero : D.IsAdmissibleAt 0) (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    (n : ℕ) :
    (∀ (rate : Row n), StrictMono rate → (∀ i, 0 ≤ rate i) →
      (∀ i, D.IsAdmissibleAt (rate i)) → ∀ y ∈ positiveChamber n,
        0 < determinantH D.eigenfunction rate y) ∧
    (∀ (rate : Row n) (θ : ℝ), orderedParametersBelow rate θ →
      (∀ i, D.IsAdmissibleAt (rate i)) → D.IsAdmissibleAt θ →
      ∀ y ∈ positiveChamber n, 0 < dualWeight D.a D.b D.eigenfunction rate θ y) := by
  induction n with
  | zero =>
    constructor
    · intro rate _ _ _ y _
      simp [determinantH]
    · intro rate θ _ _ _ y _
      simp [dualWeight]
  | succ n ih =>
    have hdet (rate : Row (n + 1)) (hr : StrictMono rate) (hr0 : ∀ i, 0 ≤ rate i)
        (hrD : ∀ i, D.IsAdmissibleAt (rate i)) (y : Row (n + 1))
        (hy : y ∈ positiveChamber (n + 1)) : 0 < determinantH D.eigenfunction rate y := by
      let r : Row n := fun i => rate i.castSucc
      let θ : ℝ := rate (Fin.last n)
      have hord : orderedParametersBelow r θ :=
        ⟨hr0 _, fun i j hij => hr (Fin.castSucc_lt_castSucc_iff.mpr hij),
          fun i => ⟨hr0 _, hr (Fin.castSucc_lt_last i)⟩⟩
      have hrD' : ∀ i, D.IsAdmissibleAt (r i) := fun i => hrD i.castSucc
      have hθD : D.IsAdmissibleAt θ := hrD (Fin.last n)
      obtain ⟨hi, he⟩ := ((proposition48 n) D r θ hI hcoef hzero hentrance
        hord hrD' hθD).2 y (positiveChamber_weak hy)
      have hnorm : 0 < unequalLinkNormalizer D r θ y := by
        rw [← he]
        exact setIntegral_pos_of_pos (measurableSet_unequalFibre y)
          (volume_unequalFibre_pos hy) hi (fun x hx =>
            unequalLinkWeight_pos (ih.2 r θ hord hrD' hθD x hx.1))
      have happ : appendParameter r θ = rate := by
        funext i
        refine Fin.lastCases ?_ (fun k => ?_) i
        · simp [appendParameter, θ]
        · simp [appendParameter, r, k.isLt]
      have hprod : 0 < ∏ i, D.eigenfunction θ (y i) :=
        Finset.prod_pos fun i _ => hθD.2.2.1 (y i) (hI ▸ hy.1 i)
      change 0 < determinantH D.eigenfunction (appendParameter r θ) y /
        (∏ i, D.eigenfunction θ (y i)) at hnorm
      rw [happ] at hnorm
      exact (div_pos_iff_of_pos_right hprod).mp hnorm
    refine ⟨hdet, ?_⟩
    intro rate θ hord hrD hθD y hy
    obtain ⟨hi, he⟩ := ((proposition48 (n + 1)) D rate θ hI hcoef hzero hentrance
      hord hrD hθD).1 y (positiveChamber_weak hy)
    have hnorm : 0 < equalLinkNormalizer D rate θ y := by
      rw [← he]
      exact setIntegral_pos_of_pos (measurableSet_equalFibre y)
        (volume_equalFibre_pos hy) hi (fun x hx =>
          equalLinkWeight_pos hI hcoef hθD hx.1
            (hdet rate hord.2.1 (fun i => (hord.2.2 i).1) hrD x hx.1))
    have hprod : 0 < ∏ i, (θ - rate i) :=
      Finset.prod_pos fun i _ => sub_pos.mpr (hord.2.2 i).2
    exact (div_pos_iff_of_pos_right hprod).mp hnorm

/-- Strict positivity of the eigenfunction determinant on the positive chamber. -/
theorem determinantH_pos {n : ℕ} {D : DiffusionFamily}
    (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    (hzero : D.IsAdmissibleAt 0) (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    {rate : Row n} (hrate : StrictMono rate) (hr0 : ∀ i, 0 ≤ rate i)
    (hrD : ∀ i, D.IsAdmissibleAt (rate i)) {y : Row n} (hy : y ∈ positiveChamber n) :
    0 < determinantH D.eigenfunction rate y :=
  (determinantH_pos_and_dualWeight_pos D hI hcoef hzero hentrance n).1 rate hrate hr0 hrD y hy

/-- Strict positivity of the complementary derivative determinant. -/
theorem dualWeight_pos {n : ℕ} {D : DiffusionFamily}
    (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    (hzero : D.IsAdmissibleAt 0) (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    {rate : Row n} {θ : ℝ} (hrate : orderedParametersBelow rate θ)
    (hrD : ∀ i, D.IsAdmissibleAt (rate i)) (hθD : D.IsAdmissibleAt θ)
    {y : Row n} (hy : y ∈ positiveChamber n) :
    0 < dualWeight D.a D.b D.eigenfunction rate θ y :=
  (determinantH_pos_and_dualWeight_pos D hI hcoef hzero hentrance n).2
    rate θ hrate hrD hθD y hy

/-- The equal-level normalizer is strictly positive on strict upper rows. -/
theorem equalLinkNormalizer_pos {n : ℕ} {D : DiffusionFamily}
    (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    (hzero : D.IsAdmissibleAt 0) (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    {rate : Row n} {θ : ℝ} (hrate : orderedParametersBelow rate θ)
    (hrD : ∀ i, D.IsAdmissibleAt (rate i)) (hθD : D.IsAdmissibleAt θ)
    {y : Row n} (hy : y ∈ positiveChamber n) :
    0 < equalLinkNormalizer D rate θ y := by
  exact div_pos (dualWeight_pos hI hcoef hzero hentrance hrate hrD hθD hy)
    (Finset.prod_pos fun i _ => sub_pos.mpr (hrate.2.2 i).2)

/-- The unequal-level normalizer is strictly positive on strict upper rows. -/
theorem unequalLinkNormalizer_pos {n : ℕ} {D : DiffusionFamily}
    (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    (hzero : D.IsAdmissibleAt 0) (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    {rate : Row n} {θ : ℝ} (hrate : orderedParametersBelow rate θ)
    (hrD : ∀ i, D.IsAdmissibleAt (rate i)) (hθD : D.IsAdmissibleAt θ)
    {y : Row (n + 1)} (hy : y ∈ positiveChamber (n + 1)) :
    0 < unequalLinkNormalizer D rate θ y := by
  obtain ⟨hi, he⟩ := ((proposition48 n) D rate θ hI hcoef hzero hentrance
    hrate hrD hθD).2 y (positiveChamber_weak hy)
  rw [← he]
  exact setIntegral_pos_of_pos (measurableSet_unequalFibre y) (volume_unequalFibre_pos hy) hi
    (fun x hx => unequalLinkWeight_pos (dualWeight_pos hI hcoef hzero hentrance hrate hrD hθD hx.1))

/-- A nonnegative integrable density, divided by its positive integral, has unit mass. -/
theorem isProbabilityMeasure_densityOn_div {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {A : Set α} {f : α → ℝ} {Z : ℝ} (hA : MeasurableSet A)
    (hi : IntegrableOn f A μ) (hf : ∀ x ∈ A, 0 ≤ f x)
    (hZ : (∫ x in A, f x ∂μ) = Z) (hZpos : 0 < Z) :
    IsProbabilityMeasure (densityOn μ A (fun x => f x / Z)) := by
  constructor
  rw [densityOn, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hnonneg : 0 ≤ᵐ[μ.restrict A] (fun x => f x / Z) :=
    (ae_restrict_mem hA).mono (fun x hx => div_nonneg (hf x hx) hZpos.le)
  rw [← ofReal_integral_eq_lintegral_ofReal (hi.div_const Z) hnonneg,
    integral_div, hZ, div_self hZpos.ne', ENNReal.ofReal_one]

/-- Equal-level links are probability measures on every strict upper row. -/
theorem equalLevelLink_isProbabilityMeasure {n : ℕ} {D : DiffusionFamily}
    (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    (hzero : D.IsAdmissibleAt 0) (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    {rate : Row n} {θ : ℝ} (hrate : orderedParametersBelow rate θ)
    (hrD : ∀ i, D.IsAdmissibleAt (rate i)) (hθD : D.IsAdmissibleAt θ)
    {y : Row n} (hy : y ∈ positiveChamber n) :
    IsProbabilityMeasure (equalLevelLink D rate θ y) := by
  obtain ⟨hi, he⟩ := ((proposition48 n) D rate θ hI hcoef hzero hentrance
    hrate hrD hθD).1 y (positiveChamber_weak hy)
  exact isProbabilityMeasure_densityOn_div (measurableSet_equalFibre y) hi
    (fun x hx => (equalLinkWeight_pos hI hcoef hθD hx.1
      (determinantH_pos hI hcoef hzero hentrance hrate.2.1
        (fun i => (hrate.2.2 i).1) hrD hx.1)).le)
    he (equalLinkNormalizer_pos hI hcoef hzero hentrance hrate hrD hθD hy)

/-- Unequal-level links are probability measures on every strict upper row. -/
theorem unequalLevelLink_isProbabilityMeasure {n : ℕ} {D : DiffusionFamily}
    (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    (hzero : D.IsAdmissibleAt 0) (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    {rate : Row n} {θ : ℝ} (hrate : orderedParametersBelow rate θ)
    (hrD : ∀ i, D.IsAdmissibleAt (rate i)) (hθD : D.IsAdmissibleAt θ)
    {y : Row (n + 1)} (hy : y ∈ positiveChamber (n + 1)) :
    IsProbabilityMeasure (unequalLevelLink D rate θ y) := by
  obtain ⟨hi, he⟩ := ((proposition48 n) D rate θ hI hcoef hzero hentrance
    hrate hrD hθD).2 y (positiveChamber_weak hy)
  exact isProbabilityMeasure_densityOn_div (measurableSet_unequalFibre y) hi
    (fun x hx => (unequalLinkWeight_pos
      (dualWeight_pos hI hcoef hzero hentrance hrate hrD hθD hx.1)).le)
    he (unequalLinkNormalizer_pos hI hcoef hzero hentrance hrate hrD hθD hy)

end MatrixBMDrift
