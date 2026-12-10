module

public import MatrixBMDrift.Section5DegenerateBoundary
public import MatrixBMDrift.UpstreamAdjacentLinks
public import MatrixBMDrift.FibreNormalizers

/-! The literal equal and unequal speed–scale fibre recursions for the
unperturbed harmonic functions of Section 5.1. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw

namespace MatrixBMDrift

/-- Apply the paper's unnormalized equal-width link to a lower-row weight. -/
def degenerateEqualPush {n : ℕ} (a b : ℝ → ℝ)
    (H : interiorStrictChamber (Ioi 0) n → ℝ≥0∞) :
    interiorStrictChamber (Ioi 0) n → ℝ≥0∞ :=
  kernelNormalizer (physicalWeightedFibreKernel isOpen_Ioi (isClosed_equalInterlacing n)
    (degenerateSpeed a b)) (H ∘ liveYProjection)

/-- Apply the paper's unnormalized unequal-width link to a lower-row weight. -/
def degenerateUnequalPush {n : ℕ} (a b : ℝ → ℝ)
    (H : interiorStrictChamber (Ioi 0) n → ℝ≥0∞) :
    interiorStrictChamber (Ioi 0) (n+1) → ℝ≥0∞ :=
  kernelNormalizer (physicalWeightedFibreKernel isOpen_Ioi (isClosed_unequalInterlacing n)
    (degenerateScale a b)) (H ∘ liveYProjection)

/-- The unperturbed primal weight at width n+1, with base weight one at width one. -/
def degeneratePrimalWeight (a b : ℝ → ℝ) :
    (n : ℕ) → interiorStrictChamber (Ioi 0) (n+1) → ℝ≥0∞
  | 0 => fun _ => 1
  | n+1 => degenerateUnequalPush a b (degenerateEqualPush a b (degeneratePrimalWeight a b n))

/-- The unperturbed dual weight at width n+1. -/
def degenerateDualWeight (a b : ℝ → ℝ) (n : ℕ) :
    interiorStrictChamber (Ioi 0) (n+1) → ℝ≥0∞ :=
  degenerateEqualPush a b (degeneratePrimalWeight a b n)

private theorem degenerateSpeed_ne_top (a b : ℝ → ℝ) (x : ℝ) :
    degenerateSpeed a b x ≠ ∞ := ENNReal.ofReal_ne_top

private theorem degenerateScale_ne_top (a b : ℝ → ℝ) (x : ℝ) :
    degenerateScale a b x ≠ ∞ := ENNReal.ofReal_ne_top

theorem measurable_degenerateEqualPush {n : ℕ} (a b : ℝ → ℝ)
    {H : interiorStrictChamber (Ioi 0) n → ℝ≥0∞} (hH : Measurable H) :
    Measurable (degenerateEqualPush a b H) := by
  let L := physicalWeightedFibreKernel (isOpen_Ioi (a := (0 : ℝ)))
    (isClosed_equalInterlacing n) (degenerateSpeed a b)
  letI : IsSFiniteKernel L := physicalWeightedFibreKernel_isSFinite isOpen_Ioi
    (isClosed_equalInterlacing n) (degenerateSpeed_ne_top a b)
  exact measurable_kernelNormalizer L (hH.comp measurable_liveYProjection)

theorem measurable_degenerateUnequalPush {n : ℕ} (a b : ℝ → ℝ)
    {H : interiorStrictChamber (Ioi 0) n → ℝ≥0∞} (hH : Measurable H) :
    Measurable (degenerateUnequalPush a b H) := by
  let L := physicalWeightedFibreKernel (isOpen_Ioi (a := (0 : ℝ)))
    (isClosed_unequalInterlacing n) (degenerateScale a b)
  letI : IsSFiniteKernel L := physicalWeightedFibreKernel_isSFinite isOpen_Ioi
    (isClosed_unequalInterlacing n) (degenerateScale_ne_top a b)
  exact measurable_kernelNormalizer L (hH.comp measurable_liveYProjection)

theorem measurable_degeneratePrimalWeight (a b : ℝ → ℝ) (n : ℕ) :
    Measurable (degeneratePrimalWeight a b n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    exact measurable_degenerateUnequalPush a b (measurable_degenerateEqualPush a b ih)

theorem measurable_degenerateDualWeight (a b : ℝ → ℝ) (n : ℕ) :
    Measurable (degenerateDualWeight a b n) :=
  measurable_degenerateEqualPush a b (measurable_degeneratePrimalWeight a b n)

/-- Finite product integration over an open rectangle for finite scalar densities.
This is the measure-level consequence of the pinned scalar product-density theorem. -/
private theorem lintegral_box_product {n : ℕ} (l u : Row n)
    (f : Fin n → ℝ → ℝ≥0∞) (hfm : ∀ i, Measurable (f i))
    (hf : ∀ i x, f i x ≠ ∞) :
    (∫⁻ y in univ.pi (fun i => Ioo (l i) (u i)), ∏ i, f i (y i)) =
      ∏ i, ∫⁻ z in Ioo (l i) (u i), f i z := by
  let μ := (volume : Measure ℝ)
  letI (i : Fin n) : SigmaFinite (μ.withDensity (f i)) :=
    SigmaFinite.withDensity_of_ne_top' (hf i)
  have h := congrArg (fun ν : Measure (Row n) =>
    ν (univ.pi (fun i => Ioo (l i) (u i)))) (pi_withDensity_scalar μ f hfm)
  rw [Measure.pi_pi, ← volume_pi, withDensity_apply _ (MeasurableSet.univ_pi (fun _ => measurableSet_Ioo))] at h
  simpa only [withDensity_apply _ measurableSet_Ioo] using h.symm

private theorem equalFibreLeft_nonneg {n : ℕ} (y : interiorStrictChamber (Ioi 0) n) (i : Fin n) :
    0 ≤ equalFibreLeft y.val i := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    cases i using Fin.cases with
    | zero => simp [equalFibreLeft]
    | succ i => simpa only [equalFibreLeft, Fin.castSucc_succ, Fin.cons_succ] using
        (y.property.2 i.castSucc).le

private theorem equalFibreLeft_lt {n : ℕ} (y : interiorStrictChamber (Ioi 0) n) (i : Fin n) :
    equalFibreLeft y.val i < y.val i := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    cases i using Fin.cases with
    | zero => simpa only [equalFibreLeft, Fin.castSucc_zero, Fin.cons_zero, mem_Ioi] using y.property.2 0
    | succ i => simpa only [equalFibreLeft, Fin.castSucc_succ, Fin.cons_succ] using
        y.property.1 (show i.castSucc < i.succ from Nat.lt_succ_self i.val)

private theorem fibre_box_pos {n : ℕ} (l u : Row n)
    (h : ∀ i, l i < u i) : 0 < (volume : Measure (Row n)) (univ.pi fun i => Ioo (l i) (u i)) := by
  rw [volume_pi, Measure.pi_pi]
  exact CanonicallyOrderedAdd.prod_pos.mpr fun i _ => by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr (h i))

private theorem lintegral_fibre_pos {n : ℕ} {F : Set (Row n)}
    {G : Row n → ℝ≥0∞} (hFm : 0 < (volume : Measure (Row n)) F)
    (hG : Measurable G) (hp : ∀ z ∈ F, 0 < G z) :
    0 < ∫⁻ z in F, G z := by
  rw [lintegral_pos_iff_support hG, Measure.restrict_apply (measurableSet_support hG)]
  exact hFm.trans_le (measure_mono (fun z hz => ⟨(hp z hz).ne',hz⟩))

/-- For each positive strict upper row, its equal-width physical link has
strictly positive mass against every strictly positive measurable weight. -/
theorem degenerateEqualPush_pos {n : ℕ} {a b : ℝ → ℝ}
    (R : ScalarDiffusionRegularOn a b (Ioi 0))
    {H : interiorStrictChamber (Ioi 0) n → ℝ≥0∞} (hH : Measurable H)
    (hHpos : ∀ x, 0 < H x) (y : interiorStrictChamber (Ioi 0) n) :
    0 < degenerateEqualPush a b H y := by
  obtain ⟨g, hg, he, hi⟩ := kernelNormalizer_physicalWeightedFibreKernel_Y isOpen_Ioi
    (isClosed_equalInterlacing n) (measurable_degenerateSpeed R)
    (degenerateSpeed_ne_top a b) hH
  rw [degenerateEqualPush, hi y]
  let F := physicalLiveYFibre (weak := {z | InterlacingDiffusions.equalInterlaces z.1 z.2}) y
  have hbox : F =ᵐ[volume] univ.pi (fun i => Ioo (equalFibreLeft y.val i) (y.val i)) := by
    dsimp only [F]
    rw [equalFibre_eq_upstream]
    exact equal_fibre_ae_eq ⟨y.property.2,y.property.1.monotone⟩
  have hFm : 0 < (volume : Measure (Row n)) F := by
    rw [measure_congr hbox]
    exact fibre_box_pos _ _ (equalFibreLeft_lt y)
  refine lintegral_fibre_pos hFm
    ((Finset.measurable_fun_prod _ (fun i _ => (measurable_degenerateSpeed R).comp
      (measurable_pi_apply i))).mul hg) ?_
  intro z hz
  have hmem := (equalFibre_eq_upstream y ▸ hz).1
  let x : interiorStrictChamber (Ioi 0) n := ⟨z, hmem.2, hmem.1⟩
  rw [he x]
  apply ENNReal.mul_pos _ (hHpos x).ne'
  apply ne_of_gt
  apply CanonicallyOrderedAdd.prod_pos.mpr
  intro i _
  rw [degenerateSpeed_of_pos a b (hmem.1 i), ENNReal.ofReal_pos]
  exact inv_pos.mpr (mul_pos (R.positive (z i) (hmem.1 i)) (scaleDensity_pos a b (z i)))

/-- The corresponding unequal fibre remains positive, with no restriction
on distances between its distinct upper coordinates. -/
theorem degenerateUnequalPush_pos {n : ℕ} {a b : ℝ → ℝ}
    (R : ScalarDiffusionRegularOn a b (Ioi 0))
    {H : interiorStrictChamber (Ioi 0) n → ℝ≥0∞} (hH : Measurable H)
    (hHpos : ∀ x, 0 < H x) (y : interiorStrictChamber (Ioi 0) (n+1)) :
    0 < degenerateUnequalPush a b H y := by
  obtain ⟨g, hg, he, hi⟩ := kernelNormalizer_physicalWeightedFibreKernel_Y isOpen_Ioi
    (isClosed_unequalInterlacing n) (measurable_degenerateScale R)
    (degenerateScale_ne_top a b) hH
  rw [degenerateUnequalPush, hi y]
  let F := physicalLiveYFibre (weak := {z | InterlacingDiffusions.unequalInterlaces z.1 z.2}) y
  have hbox : F =ᵐ[volume] univ.pi (fun i => Ioo (y.val i.castSucc) (y.val i.succ)) := by
    dsimp only [F]
    rw [unequalFibre_eq_upstream]
    exact unequal_fibre_ae_eq ⟨y.property.2,y.property.1.monotone⟩
  have hFm : 0 < (volume : Measure (Row n)) F := by
    rw [measure_congr hbox]
    exact fibre_box_pos _ _ (fun i => y.property.1 (show i.castSucc < i.succ from Nat.lt_succ_self i.val))
  refine lintegral_fibre_pos hFm
    ((Finset.measurable_fun_prod _ (fun i _ => (measurable_degenerateScale R).comp
      (measurable_pi_apply i))).mul hg) ?_
  intro z hz
  have hmem := (unequalFibre_eq_upstream y ▸ hz).1
  let x : interiorStrictChamber (Ioi 0) n := ⟨z, hmem.2, hmem.1⟩
  rw [he x]
  apply ENNReal.mul_pos _ (hHpos x).ne'
  apply ne_of_gt
  apply CanonicallyOrderedAdd.prod_pos.mpr
  intro i _
  rw [degenerateScale_of_pos a b (hmem.1 i), ENNReal.ofReal_pos]
  exact scaleDensity_pos a b (z i)

/-- An upper bound on a primal weight gives cumulative speed factors at
the individual equal-width upper coordinates. -/
theorem degenerateEqualPush_le {n : ℕ} {a b : ℝ → ℝ}
    (R : ScalarDiffusionRegularOn a b (Ioi 0)) {c : ℝ} {C : ℝ≥0∞} (hC : C < ∞)
    {H : interiorStrictChamber (Ioi 0) n → ℝ≥0∞} (hH : Measurable H)
    (hHbound : ∀ x, (∀ i, x.val i ≤ c) → H x ≤ C)
    (y : interiorStrictChamber (Ioi 0) n) (hy : ∀ i, y.val i ≤ c) :
    degenerateEqualPush a b H y ≤ C * ∏ i, degenerateSpeedMass a b (y.val i) := by
  obtain ⟨g, _, he, hi⟩ := kernelNormalizer_physicalWeightedFibreKernel_Y isOpen_Ioi
    (isClosed_equalInterlacing n) (measurable_degenerateSpeed R)
    (degenerateSpeed_ne_top a b) hH
  rw [degenerateEqualPush, hi y]
  let F := physicalLiveYFibre (weak := {z | InterlacingDiffusions.equalInterlaces z.1 z.2}) y
  let l := equalFibreLeft y.val
  have hF : MeasurableSet F := measurableSet_physicalLiveYFibre isOpen_Ioi (isClosed_equalInterlacing n) y
  have hbox : F =ᵐ[volume] univ.pi (fun i => Ioo (l i) (y.val i)) := by
    dsimp only [F, l]
    rw [equalFibre_eq_upstream]
    exact equal_fibre_ae_eq ⟨y.property.2,y.property.1.monotone⟩
  calc
    _ ≤ ∫⁻ z in F, C * ∏ i, degenerateSpeed a b (z i) := by
      apply setLIntegral_mono' hF
      intro z hz
      change z ∈ physicalLiveYFibre (weak := {z | InterlacingDiffusions.equalInterlaces z.1 z.2}) y at hz
      have hmem := equalFibre_eq_upstream y ▸ hz
      let x : interiorStrictChamber (Ioi 0) n := ⟨z,hmem.1.2,hmem.1.1⟩
      rw [he x, mul_comm C]
      exact mul_le_mul' le_rfl (hHbound x (fun i => (hmem.2.1 i).trans (hy i)))
    _ = C * ∏ i, ∫⁻ z in Ioo (l i) (y.val i), degenerateSpeed a b z := by
      rw [Measure.restrict_congr_set hbox, lintegral_const_mul' _ _ hC.ne,
        lintegral_box_product _ _ _ (fun _ => measurable_degenerateSpeed R)
          (fun _ => degenerateSpeed_ne_top a b)]
    _ ≤ _ := by
      apply mul_le_mul' le_rfl
      apply Finset.prod_le_prod'
      intro i _
      exact lintegral_mono_set (Ioo_subset_Ioo_left (equalFibreLeft_nonneg y i))

/-- The next unequal integral consumes the cumulative speed factors.
Finiteness is controlled by the entrance integral on each coordinate. -/
theorem degenerateUnequalPush_le {n : ℕ} {a b : ℝ → ℝ}
    (R : ScalarDiffusionRegularOn a b (Ioi 0)) (hE : EntranceZeroNaturalInfinity a b)
    {c : ℝ} {C : ℝ≥0∞} (hC : C < ∞)
    {H : interiorStrictChamber (Ioi 0) n → ℝ≥0∞} (hH : Measurable H)
    (hHbound : ∀ x, (∀ i, x.val i ≤ c) →
      H x ≤ C * ∏ i, degenerateSpeedMass a b (x.val i))
    (y : interiorStrictChamber (Ioi 0) (n+1)) (hy : ∀ i, y.val i ≤ c) :
    degenerateUnequalPush a b H y ≤ C * degenerateEntranceMass a b c ^ n := by
  obtain ⟨g, _, he, hi⟩ := kernelNormalizer_physicalWeightedFibreKernel_Y isOpen_Ioi
    (isClosed_unequalInterlacing n) (measurable_degenerateScale R)
    (degenerateScale_ne_top a b) hH
  rw [degenerateUnequalPush, hi y]
  let F := physicalLiveYFibre (weak := {z | InterlacingDiffusions.unequalInterlaces z.1 z.2}) y
  let J := fun z => degenerateSpeedMass a b z * degenerateScale a b z
  have hJ : Measurable J := (degenerateSpeedMass_mono a b).measurable.mul (measurable_degenerateScale R)
  have hJfin (z : ℝ) : J z ≠ ∞ :=
    (ENNReal.mul_lt_top (degenerateSpeedMass_lt_top R hE z)
      (lt_top_iff_ne_top.mpr (degenerateScale_ne_top a b z))).ne
  have hF : MeasurableSet F := measurableSet_physicalLiveYFibre isOpen_Ioi (isClosed_unequalInterlacing n) y
  have hbox : F =ᵐ[volume] univ.pi (fun i => Ioo (y.val i.castSucc) (y.val i.succ)) := by
    dsimp only [F]
    rw [unequalFibre_eq_upstream]
    exact unequal_fibre_ae_eq ⟨y.property.2,y.property.1.monotone⟩
  calc
    _ ≤ ∫⁻ z in F, C * ∏ i, J (z i) := by
      apply setLIntegral_mono' hF
      intro z hz
      change z ∈ physicalLiveYFibre (weak := {z | InterlacingDiffusions.unequalInterlaces z.1 z.2}) y at hz
      have hmem := unequalFibre_eq_upstream y ▸ hz
      let x : interiorStrictChamber (Ioi 0) n := ⟨z,hmem.1.2,hmem.1.1⟩
      rw [he x]
      have hx := hHbound x (fun i => ((hmem.2 i).2).trans (hy i.succ))
      apply (mul_le_mul' le_rfl hx).trans_eq
      dsimp only [J, x]
      rw [Finset.prod_mul_distrib]
      ac_rfl
    _ = C * ∏ i : Fin n, ∫⁻ z in Ioo (y.val i.castSucc) (y.val i.succ), J z := by
      rw [Measure.restrict_congr_set hbox, lintegral_const_mul' _ _ hC.ne,
        lintegral_box_product _ _ _ (fun _ => hJ) (fun _ => hJfin)]
    _ ≤ C * ∏ _i : Fin n, degenerateEntranceMass a b c := by
      apply mul_le_mul' le_rfl
      apply Finset.prod_le_prod'
      intro i _
      exact lintegral_mono_set (Ioo_subset_Ioo (y.property.2 i.castSucc).le (hy i.succ))
    _ = _ := by simp

/-- Recursive primal weights are uniformly bounded whenever their positive
coordinates are bounded above, even if they approach zero. -/
theorem degeneratePrimalWeight_locally_bounded {a b : ℝ → ℝ}
    (R : ScalarDiffusionRegularOn a b (Ioi 0)) (hE : EntranceZeroNaturalInfinity a b)
    (n : ℕ) (c : ℝ) :
    ∃ C < ∞, ∀ x : interiorStrictChamber (Ioi 0) (n+1), (∀ i, x.val i ≤ c) →
      degeneratePrimalWeight a b n x ≤ C := by
  induction n with
  | zero => exact ⟨1,ENNReal.one_lt_top,fun _ _ => le_rfl⟩
  | succ n ih =>
    obtain ⟨C,hC,hB⟩ := ih
    have hJ := degenerateEntranceMass_lt_top R hE c
    refine ⟨C * degenerateEntranceMass a b c ^ (n+1),
      ENNReal.mul_lt_top hC (ENNReal.pow_lt_top hJ), ?_⟩
    intro x hx
    exact degenerateUnequalPush_le R hE hC (measurable_degenerateDualWeight a b n)
      (degenerateEqualPush_le R hC (measurable_degeneratePrimalWeight a b n) hB) x hx

theorem degeneratePrimalWeight_pos_finite {a b : ℝ → ℝ}
    (R : ScalarDiffusionRegularOn a b (Ioi 0)) (hE : EntranceZeroNaturalInfinity a b)
    (n : ℕ) (x : interiorStrictChamber (Ioi 0) (n+1)) :
    0 < degeneratePrimalWeight a b n x ∧ degeneratePrimalWeight a b n x < ∞ := by
  constructor
  · induction n with
    | zero => exact zero_lt_one
    | succ n ih =>
      exact degenerateUnequalPush_pos R (measurable_degenerateDualWeight a b n)
        (degenerateEqualPush_pos R (measurable_degeneratePrimalWeight a b n) ih) x
  · obtain ⟨C,hC,hB⟩ := degeneratePrimalWeight_locally_bounded R hE n (x.val (Fin.last n))
    exact (hB x (fun i => x.property.1.monotone (Fin.le_last i))).trans_lt hC

theorem degenerateDualWeight_pos_finite {a b : ℝ → ℝ}
    (R : ScalarDiffusionRegularOn a b (Ioi 0)) (hE : EntranceZeroNaturalInfinity a b)
    (n : ℕ) (x : interiorStrictChamber (Ioi 0) (n+1)) :
    0 < degenerateDualWeight a b n x ∧ degenerateDualWeight a b n x < ∞ := by
  obtain ⟨C,hC,hB⟩ := degeneratePrimalWeight_locally_bounded R hE n (x.val (Fin.last n))
  refine ⟨degenerateEqualPush_pos R (measurable_degeneratePrimalWeight a b n)
    (fun z => (degeneratePrimalWeight_pos_finite R hE n z).1) x, ?_⟩
  exact (degenerateEqualPush_le R hC (measurable_degeneratePrimalWeight a b n) hB x
    (fun i => x.property.1.monotone (Fin.le_last i))).trans_lt
      (ENNReal.mul_lt_top hC (ENNReal.prod_lt_top (fun _ _ => degenerateSpeedMass_lt_top R hE _)))

end MatrixBMDrift
