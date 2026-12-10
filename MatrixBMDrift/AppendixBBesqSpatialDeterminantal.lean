module

public import MatrixBMDrift.AppendixBBesqSpatialKernelBlocks
public import MatrixBMDrift.AppendixBBesqSpatialMarks
public import MatrixBMDrift.AppendixBVirtualOverflow

/-! Appendix B's fixed-time alternating BESQ array is determinantal on
its original counting-times-Lebesgue configuration reference. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Filter Set MeasureTheory Matrix InfiniteDyson
open scoped BigOperators ENNReal Classical

namespace MatrixBMDrift.AppendixB

/-- The spatial BESQ extended kernel at the literal real array marks. -/
def besqSpatialMarkedKernel (j : ℕ) (δ : ℝ) (μ : ClosedChamber (j+1)) (t : Time)
    (a : arrayLevelMarks (j+1)) (x : ℝ) (b : arrayLevelMarks (j+1)) (y : ℝ) : ℝ :=
  besqSpatialKernel (δ/2-1) (besqSpatialActualRate μ) j t
    ((besqSpatialMarksOrderIso j).symm a) x ((besqSpatialMarksOrderIso j).symm b) y

private theorem besqSpatialMarksOrderIso_level (j : ℕ) (a : Level (j+1)) :
    besqSpatialMarksOrderIso j (besqSpatialLevel a) = arrayLevelMarksEquiv (j+1) a := by
  apply Subtype.ext
  rfl

private theorem besqSpatialMarksOrderIso_symm_level (j : ℕ) (a : arrayLevelMarks (j+1)) :
    (besqSpatialMarksOrderIso j).symm a =
      besqSpatialLevel ((arrayLevelMarksEquiv (j+1)).symm a) := by
  apply (besqSpatialMarksOrderIso j).injective
  rw [OrderIso.apply_symm_apply, besqSpatialMarksOrderIso_level, Equiv.apply_symm_apply]

private def arrayReindexSlots {n : ℕ} {J : Finset ℝ} (τ : Level n ≃ J) :
    (Σ a : J, Fin (rowWidth (τ.symm a))) ≃ Particle n where
  toFun p := ⟨τ.symm p.1, p.2⟩
  invFun p := ⟨τ p.1, Fin.cast (by rw [τ.symm_apply_apply]) p.2⟩
  left_inv := by
    rintro ⟨a,i⟩
    simp
    exact (Fin.heq_ext_iff (by simp)).mpr rfl
  right_inv := by
    rintro ⟨a,i⟩
    simp
    exact (Fin.heq_ext_iff (by simp)).mpr rfl

/-- The fixed-time zero-entrance Gibbs array has the exact spatial
extended-kernel factorial densities at all orders. The scalar integrations
are those of the actual threshold transfers and Bessel terminal tests. -/
theorem expectedFactorialMeasure_besqSpatialZeroEntrance
    (j : ℕ) (δ : ℝ) (hδ : 2 ≤ δ) (μ : ClosedChamber (j+1)) (hμ : StrictMono μ.val)
    (t : Time) (ht : 0 < t) (k : ℕ) :
    let J := arrayLevelMarks (j+1)
    let K := besqSpatialMarkedKernel j δ μ t
    (∀ᵐ u ∂spaceTimeReference J k, 0 ≤ markedKernelDeterminant K u) ∧
    expectedFactorialMeasure (zeroEntranceArrayConfigurationLaw (by omega) δ μ t) J k =
      (spaceTimeReference J k).withDensity (fun u => ENNReal.ofReal (markedKernelDeterminant K u)) := by
  dsimp only
  let J := arrayLevelMarks (j+1)
  let τ := arrayLevelMarksEquiv (j+1)
  let capacity (a : J) := rowWidth (τ.symm a)
  let e := besqSpatialMarksOrderIso j
  let ν := δ/2-1
  have hν : 0 ≤ ν := by dsimp [ν]; linarith
  let r := besqSpatialActualRate μ
  have hr := besqSpatialActualRate_nonneg μ
  have hStrict := besqSpatialActualRate_strict μ hμ
  let K := besqSpatialMarkedKernel j δ μ t
  have hm : Measurable (fun p : (J × ℝ) × (J × ℝ) => K p.1.1 p.1.2 p.2.1 p.2.2) :=
    measurable_markedKernel_of_fixed_levels K (fun a b =>
      measurable_besqSpatialKernel_fixed hν r hr j hStrict t ht (e.symm a) (e.symm b))
  let birth : Fin (j+1) → J := fun i => e (besqSpatialBirth i)
  have hVirtual := (besqSpatialKernel_productLaws hν r hr j hStrict t ht).relabel e
  have hCapacity : (fun a : J => (Finset.univ.filter (fun i => birth i ≤ a)).card) = capacity := by
    funext a
    have h₁ : (Finset.univ.filter (fun i => birth i ≤ a)) =
        Finset.univ.filter (fun i : Fin (j+1) => 2*i.val ≤ (e.symm a).val) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, birth]
      change e (besqSpatialBirth i) ≤ a ↔ besqSpatialBirth i ≤ e.symm a
      rw [← e.le_iff_le, e.apply_symm_apply]
    rw [h₁, besqSpatialActiveBirth_card]
    rw [show e.symm a = besqSpatialLevel (τ.symm a) from besqSpatialMarksOrderIso_symm_level j a]
    rfl
  have hRec : VariableMarkedScalarRecursion (volume.restrict (Ioi (0:ℝ))) K capacity := by
    have h := variableMarkedScalarRecursion_of_virtualKernelProductLaws besqSpatialVolume _ _ _ _ hVirtual
    change @VariableMarkedScalarRecursion J (inferInstance : LinearOrder J).toDecidableEq
      besqSpatialVolume K (fun a => (Finset.univ.filter (fun i => birth i ≤ a)).card) at h
    rw [hCapacity] at h
    exact (variableMarkedScalarRecursion_decidableEq_irrel
      (inferInstance : LinearOrder J).toDecidableEq inferInstance _ K _).mp h
  have hOutside (a : J) (x : ℝ) (b : J) (y : ℝ) (hx : x ≤ 0) :
      K a x b y = 0 :=
    besqSpatialKernel_zero_of_nonpositive_left ν r j t (e.symm a) (e.symm b) hx
  have hOver (u : Fin k → J × ℝ) (hu : ∃ a, capacity a < markCount (fun i => (u i).1) a) :
      markedKernelDeterminant K u = 0 := by
    obtain ⟨a,ha⟩ := hu
    apply hVirtual.det_eq_zero_of_overflow (fun i => (u i).1) (fun i => (u i).2) a
    have hCount : capacity a = (Finset.univ.filter (fun i => birth i ≤ a)).card :=
      (congrFun hCapacity a).symm
    rw [hCount] at ha
    unfold markCount at ha
    convert ha using 2
    congr 1
  obtain ⟨c,hShape⟩ := besqSpatial_full_det_proportional j δ hδ μ hμ t ht
  apply zeroEntranceArray_factorial_of_spatial_fullDeterminant τ (by omega) δ hδ μ hμ t ht
    K hm hRec hOutside k hOver c
  have hCarrier : ∀ᵐ x ∂(volume : Measure (HalfArray (j+1))).restrict {x | ArrayRowsPositive x},
      ArrayRowsPositive x ∧ ArrayAdjacentSeparated x :=
    (ae_restrict_mem (measurableSet_arrayRowsPositive (j+1))).and
      (ae_restrict_of_ae (ae_arrayAdjacentSeparated (j+1)))
  have hRef := (measurePreserving_arrayReindex_orderedPositive τ).symm (arrayReindex τ)
  have hTransport := hRef.quasiMeasurePreserving.ae hCarrier
  filter_upwards [hTransport] with y hy
  let x := (arrayReindex τ).symm y
  let E := arrayReindexSlots τ
  have hCoord (p : Σ a : J, Fin (capacity a)) : x (E p).1 (E p).2 = y p.1 p.2 := by
    change x (τ.symm p.1) p.2 = y p.1 p.2
    have hh := (arrayReindex τ).apply_symm_apply y
    exact congrFun (congrFun hh p.1) p.2
  have hMatrix :
      (Matrix.of fun a b : (Σ a : J, Fin (capacity a)) =>
        K a.1 (y a.1 a.2) b.1 (y b.1 b.2)) =
      (Matrix.of fun a b : Particle (j+1) =>
        besqSpatialKernel ν r j t
          (besqSpatialLevel a.1) (x a.1 a.2) (besqSpatialLevel b.1) (x b.1 b.2)).submatrix E E := by
    ext a b
    simp only [K, besqSpatialMarkedKernel, Matrix.of_apply, Matrix.submatrix_apply,
      hCoord, besqSpatialMarksOrderIso_symm_level]
    rfl
  rw [hMatrix, Matrix.det_submatrix_equiv_self]
  exact hShape x hy.1 hy.2

/-- A supplied reflected array initialized from a positive-time zero-entrance
law has the same spatial correlations at every subsequent time. -/
theorem expectedFactorialMeasure_besqSpatialSupplied
    {Ω : Type*} [MeasurableSpace Ω] (j : ℕ) (δ : ℝ) (hδ : 2 ≤ δ)
    (μ : ClosedChamber (j+1)) (hμ : StrictMono μ.val) (P : Measure Ω)
    (X W LP UP : Time → Ω → HalfArray (j+1)) (t s : Time) (ht : 0 < t)
    (hInit : P.map (X 0) = zeroEntranceArrayLaw (by omega) δ μ t)
    (hRef : IsReflectedHalfArray P X W LP UP (fun u => 2*u)
      (levelDrift (fun u => 2*u) (fun _ => δ) (besselPhi (δ/2-1)) (fun i => μ.val i/2)))
    (k : ℕ) :
    let J := arrayLevelMarks (j+1)
    let K := besqSpatialMarkedKernel j δ μ (t+s)
    (∀ᵐ u ∂spaceTimeReference J k, 0 ≤ markedKernelDeterminant K u) ∧
    expectedFactorialMeasure (arrayConfigurationLaw (P.map (X s)) (arrayLevelMarksEquiv (j+1)))
      J k = (spaceTimeReference J k).withDensity
        (fun u => ENNReal.ofReal (markedKernelDeterminant K u)) := by
  have hts : 0 < t+s := ht.trans_le (le_add_of_nonneg_right (show 0 ≤ s from zero_le))
  dsimp only
  rw [proposition57_besq_zero (by omega) δ hδ μ hμ P X W LP UP t s ht hInit hRef]
  exact expectedFactorialMeasure_besqSpatialZeroEntrance j δ hδ μ hμ (t+s) hts k

end MatrixBMDrift.AppendixB
