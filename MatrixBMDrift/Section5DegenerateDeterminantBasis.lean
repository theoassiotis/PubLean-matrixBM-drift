module

public import MatrixBMDrift.Section5DegenerateBoundary

/-! The alternating scale-speed primitives for the determinants of Remark 5.1. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal NNReal
open InterlacingDiffusions

namespace MatrixBMDrift

/-- The iterated scale-speed primitives, starting from the constant one. -/
def degeneratePrimalBasisNN (a b : ℝ → ℝ) : ℕ → ℝ → ℝ≥0∞
  | 0 => fun _ => 1
  | j+1 => fun x => ∫⁻ z in Ioo 0 x,
      (∫⁻ u in Ioo 0 z, degenerateSpeed a b u * degeneratePrimalBasisNN a b j u) *
        degenerateScale a b z

/-- The speed primitive of the corresponding primal basis function. -/
def degenerateDualBasisNN (a b : ℝ → ℝ) (j : ℕ) (x : ℝ) : ℝ≥0∞ :=
  ∫⁻ u in Ioo 0 x, degenerateSpeed a b u * degeneratePrimalBasisNN a b j u

theorem monotone_degeneratePrimalBasisNN (a b : ℝ → ℝ) (j : ℕ) :
    Monotone (degeneratePrimalBasisNN a b j) := by
  cases j with
  | zero => exact monotone_const
  | succ j => exact fun _ _ hx => lintegral_mono_set (Ioo_subset_Ioo_right hx)

theorem monotone_degenerateDualBasisNN (a b : ℝ → ℝ) (j : ℕ) :
    Monotone (degenerateDualBasisNN a b j) :=
  fun _ _ hx => lintegral_mono_set (Ioo_subset_Ioo_right hx)

private theorem dual_basis_le {a b : ℝ → ℝ} (j : ℕ) {c x : ℝ} {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hbound : ∀ y ≤ c, degeneratePrimalBasisNN a b j y ≤ C) (hx : x ≤ c) :
    degenerateDualBasisNN a b j x ≤ C * degenerateSpeedMass a b x := by
  calc
    _ ≤ ∫⁻ z in Ioo 0 x, C * degenerateSpeed a b z := by
      apply setLIntegral_mono' measurableSet_Ioo
      intro z hz
      rw [mul_comm C]
      exact mul_le_mul' le_rfl (hbound z (hz.2.le.trans hx))
    _ = _ := lintegral_const_mul' _ _ hC

private theorem primal_basis_bounded {a b : ℝ → ℝ}
    (R : ScalarDiffusionRegularOn a b (Ioi 0)) (hE : EntranceZeroNaturalInfinity a b)
    (j : ℕ) (c : ℝ) :
    ∃ C < ∞, ∀ x ≤ c, degeneratePrimalBasisNN a b j x ≤ C := by
  induction j with
  | zero => exact ⟨1, ENNReal.one_lt_top, fun _ _ => le_rfl⟩
  | succ j ih =>
    obtain ⟨C,hC,hbound⟩ := ih
    refine ⟨C * degenerateEntranceMass a b c,
      ENNReal.mul_lt_top hC (degenerateEntranceMass_lt_top R hE c), ?_⟩
    intro x hx
    calc
      _ ≤ ∫⁻ z in Ioo 0 x, C * (degenerateSpeedMass a b z * degenerateScale a b z) := by
        apply setLIntegral_mono' measurableSet_Ioo
        intro z hz
        rw [← mul_assoc]
        exact mul_le_mul' (dual_basis_le j hC.ne hbound (hz.2.le.trans hx)) le_rfl
      _ = C * degenerateEntranceMass a b x := lintegral_const_mul' _ _ hC.ne
      _ ≤ _ := mul_le_mul' le_rfl (lintegral_mono_set (Ioo_subset_Ioo_right hx))

theorem degeneratePrimalBasisNN_lt_top {a b : ℝ → ℝ}
    (R : ScalarDiffusionRegularOn a b (Ioi 0)) (hE : EntranceZeroNaturalInfinity a b)
    (j : ℕ) (x : ℝ) : degeneratePrimalBasisNN a b j x < ∞ := by
  obtain ⟨C,hC,hB⟩ := primal_basis_bounded R hE j x
  exact (hB x le_rfl).trans_lt hC

theorem degenerateDualBasisNN_lt_top {a b : ℝ → ℝ}
    (R : ScalarDiffusionRegularOn a b (Ioi 0)) (hE : EntranceZeroNaturalInfinity a b)
    (j : ℕ) (x : ℝ) : degenerateDualBasisNN a b j x < ∞ := by
  obtain ⟨C,hC,hB⟩ := primal_basis_bounded R hE j x
  exact (dual_basis_le j hC.ne hB le_rfl).trans_lt
    (ENNReal.mul_lt_top hC (degenerateSpeedMass_lt_top R hE x))

def degeneratePrimalBasis (a b : ℝ → ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  (degeneratePrimalBasisNN a b j x).toReal

def degenerateDualBasis (a b : ℝ → ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  (degenerateDualBasisNN a b j x).toReal

@[simp] theorem degeneratePrimalBasis_zero (a b : ℝ → ℝ) (x : ℝ) :
    degeneratePrimalBasis a b 0 x = 1 := ENNReal.toReal_one

theorem degenerateDualBasis_eq_integral {a b : ℝ → ℝ}
    (R : ScalarDiffusionRegularOn a b (Ioi 0)) (hE : EntranceZeroNaturalInfinity a b)
    (j : ℕ) (x : ℝ) :
    let f := fun z => speedDensity a b z * degeneratePrimalBasis a b j z
    IntegrableOn f (Ioo 0 x) ∧ degenerateDualBasis a b j x = ∫ z in Ioo 0 x, f z := by
  let F := fun z => degenerateSpeed a b z * degeneratePrimalBasisNN a b j z
  have hFm : Measurable F := (measurable_degenerateSpeed R).mul
    (monotone_degeneratePrimalBasisNN a b j).measurable
  have hFfin : (∫⁻ z in Ioo 0 x, F z) ≠ ∞ := (degenerateDualBasisNN_lt_top R hE j x).ne
  have he : (fun z => (F z).toReal) =ᵐ[volume.restrict (Ioo 0 x)]
      (fun z => speedDensity a b z * degeneratePrimalBasis a b j z) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    dsimp only [F, degeneratePrimalBasis]
    have hs : 0 ≤ speedDensity a b z :=
      (inv_pos.mpr (mul_pos (R.positive z hz.1) (scaleDensity_pos a b z))).le
    rw [ENNReal.toReal_mul, degenerateSpeed_of_pos a b hz.1,
      ENNReal.toReal_ofReal hs]
  refine ⟨(integrable_toReal_of_lintegral_ne_top hFm.aemeasurable hFfin).congr he,?_⟩
  change (∫⁻ z in Ioo 0 x, F z).toReal = _
  rw [← integral_toReal hFm.aemeasurable (ae_lt_top hFm hFfin), integral_congr_ae he]

theorem degeneratePrimalBasis_succ_eq_integral {a b : ℝ → ℝ}
    (R : ScalarDiffusionRegularOn a b (Ioi 0)) (hE : EntranceZeroNaturalInfinity a b)
    (j : ℕ) (x : ℝ) :
    let f := fun z => scaleDensity a b z * degenerateDualBasis a b j z
    IntegrableOn f (Ioo 0 x) ∧ degeneratePrimalBasis a b (j+1) x = ∫ z in Ioo 0 x, f z := by
  let F := fun z => degenerateDualBasisNN a b j z * degenerateScale a b z
  have hFm : Measurable F := (monotone_degenerateDualBasisNN a b j).measurable.mul
    (measurable_degenerateScale R)
  have hFfin : (∫⁻ z in Ioo 0 x, F z) ≠ ∞ := (degeneratePrimalBasisNN_lt_top R hE (j+1) x).ne
  have he : (fun z => (F z).toReal) =ᵐ[volume.restrict (Ioo 0 x)]
      (fun z => scaleDensity a b z * degenerateDualBasis a b j z) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    dsimp only [F, degenerateDualBasis]
    rw [ENNReal.toReal_mul, degenerateScale_of_pos a b hz.1,
      ENNReal.toReal_ofReal (scaleDensity_pos a b z).le, mul_comm]
  refine ⟨(integrable_toReal_of_lintegral_ne_top hFm.aemeasurable hFfin).congr he,?_⟩
  change (∫⁻ z in Ioo 0 x, F z).toReal = _
  rw [← integral_toReal hFm.aemeasurable (ae_lt_top hFm hFfin), integral_congr_ae he]

end MatrixBMDrift
