module
public import MatrixBMDrift.GeneralSpatialKernelShape
public import MatrixBMDrift.GeneralSpatialCarrier
public import MatrixBMDrift.AppendixBVirtualOverflow
/-! All-order Appendix-B general spatial adapter. Only literal local forward
products and actual terminal moment products/nondegeneracy remain as analytic
receiving inputs; all kernel laws, density and normalization are proved. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory Matrix InfiniteDyson
open scoped BigOperators ENNReal Classical
namespace MatrixBMDrift.AppendixB

def generalDiffusionSpatialMarkedKernel {j : ℕ} (D : DiffusionFamily) (rate : Row (j+1))
    (t : Time) (start : Chamber (j+1)) (a : arrayLevelMarks (j+1)) (x : ℝ)
    (b : arrayLevelMarks (j+1)) (y : ℝ) : ℝ :=
  generalSpatialKernel (generalSpatialWeights D rate) j (generalSpatialTerminalTest D rate t start)
    ((besqSpatialMarksOrderIso j).symm a) x ((besqSpatialMarksOrderIso j).symm b) y

private theorem marksOrderIso_level (j : ℕ) (a : Level (j+1)) :
    besqSpatialMarksOrderIso j (besqSpatialLevel a) = arrayLevelMarksEquiv (j+1) a := by
  apply Subtype.ext
  rfl
private theorem marksOrderIso_symm_level (j : ℕ) (a : arrayLevelMarks (j+1)) :
    (besqSpatialMarksOrderIso j).symm a = besqSpatialLevel ((arrayLevelMarksEquiv (j+1)).symm a) := by
  apply (besqSpatialMarksOrderIso j).injective
  rw [OrderIso.apply_symm_apply,marksOrderIso_level,Equiv.apply_symm_apply]
private def reindexSlots {n : ℕ} {J : Finset ℝ} (τ : Level n ≃ J) :
    (Σ a : J, Fin (rowWidth (τ.symm a))) ≃ Particle n where
  toFun p := ⟨τ.symm p.1,p.2⟩
  invFun p := ⟨τ p.1,Fin.cast (by rw [τ.symm_apply_apply]) p.2⟩
  left_inv := by rintro ⟨a,i⟩; simp; exact (Fin.heq_ext_iff (by simp)).mpr rfl
  right_inv := by rintro ⟨a,i⟩; simp; exact (Fin.heq_ext_iff (by simp)).mpr rfl

namespace GeneralSpatialDiffusionData
variable {j : ℕ} {D : DiffusionFamily} {rate : Row (j+1)} (H : GeneralSpatialDiffusionData D rate)
include H

theorem full_det_proportional (t : Time) (start : Chamber (j+1))
    (hg : ∀ k, Measurable (generalSpatialTerminalTest D rate t start k))
    (hlocal : GeneralSpatialLocalProducts (generalSpatialWeights D rate) j)
    (hterminal : GeneralSpatialTerminalProducts (generalSpatialWeights D rate)
      (generalSpatialTerminalTest D rate t start))
    (hG : (generalSpatialPairing (generalSpatialWeights D rate) j
      (generalSpatialTerminalTest D rate t start)).det ≠ 0) :
    ∃ c : ℝ, ∀ x : HalfArray (j+1), ArrayRowsPositive x → ArrayAdjacentSeparated x →
      (Matrix.of fun a b : Particle (j+1) => generalSpatialKernel (generalSpatialWeights D rate) j
        (generalSpatialTerminalTest D rate t start) (besqSpatialLevel a.1) (x a.1 a.2)
          (besqSpatialLevel b.1) (x b.1 b.2)).det = c * generalSpatialArrayDensity D rate t start x := by
  obtain ⟨c,hShape⟩ := generalSpatial_full_det_product j (generalSpatialWeights D rate)
    H.weights_measurable H.weights_continuousOn H.weights_positive hlocal
    (generalSpatialTerminalTest D rate t start) hg hterminal hG
    (generalSpatialEqualWeight D rate) (generalSpatialScaleWeight D rate)
    (fun k x hx => generalSpatialWeights_even D rate k hx)
    (fun k x hx => generalSpatialWeights_odd D rate k hx)
  refine ⟨c/generalSpatialArrayConstant D rate t start,?_⟩
  intro x hx hsep
  rw [hShape x hx hsep]
  have hLayer (k : ℕ) :
      (arrayWeightedEqualMatrix (generalSpatialEqualWeight D rate k) (arrayOddRow x k) (arrayEvenRow x k)).det *
      (arrayWeightedUnequalMatrix (generalSpatialScaleWeight D rate k) (arrayEvenRow x k) (arrayOddRow x (k+1))).det =
        arrayLayerDeterminant D.a D.b D.eigenfunction (gibbsParameter rate) x k := rfl
  simp_rw [hLayer]
  unfold generalSpatialArrayDensity generalSpatialTerminalDet
  rw [← Fin.prod_univ_eq_prod_range]
  field_simp [(H.arrayConstant_pos t start).ne']
  <;> ac_rfl

/-- Conditional only on the explicitly named scalar local/terminal products
and actual moment nondegeneracy, the actual general evolved Gibbs ensemble
has the full all-order spatial factorial formula with the displayed kernel. -/
theorem expectedFactorialMeasure (t : Time) (ht : 0 < t) (start : Chamber (j+1))
    (hg : ∀ k, Measurable (generalSpatialTerminalTest D rate t start k))
    (hlocal : GeneralSpatialLocalProducts (generalSpatialWeights D rate) j)
    (hterminal : GeneralSpatialTerminalProducts (generalSpatialWeights D rate)
      (generalSpatialTerminalTest D rate t start))
    (hG : (generalSpatialPairing (generalSpatialWeights D rate) j
      (generalSpatialTerminalTest D rate t start)).det ≠ 0)
    (Q : MarkovSemigroup (Row (j+1)))
    (hQ : HasInteriorDensity Q (generalConditionedDensity D.eigenfunction D.p rate)) (k : ℕ) :
    let J := arrayLevelMarks (j+1)
    let K := generalDiffusionSpatialMarkedKernel D rate t start
    (∀ᵐ u ∂spaceTimeReference J k, 0 ≤ markedKernelDeterminant K u) ∧
    expectedFactorialMeasure (arrayConfigurationLaw (generalSpatialArrayLaw D rate t start)
      (arrayLevelMarksEquiv (j+1))) J k =
      (spaceTimeReference J k).withDensity (fun u => ENNReal.ofReal (markedKernelDeterminant K u)) := by
  dsimp only
  let J := arrayLevelMarks (j+1)
  let τ := arrayLevelMarksEquiv (j+1)
  let capacity (a : J) := rowWidth (τ.symm a)
  let e := besqSpatialMarksOrderIso j
  let w := generalSpatialWeights D rate
  let g := generalSpatialTerminalTest D rate t start
  let K := generalDiffusionSpatialMarkedKernel D rate t start
  have hm : Measurable (fun p : (J×ℝ)×(J×ℝ) => K p.1.1 p.1.2 p.2.1 p.2.2) :=
    measurable_markedKernel_of_fixed_levels K (fun a b =>
      measurable_generalSpatialKernel_fixed w H.weights_measurable H.weights_positive j hlocal
        g hg (e.symm a) (e.symm b))
  let birth : Fin (j+1) → J := fun i => e (besqSpatialBirth i)
  have hVirtual := (generalSpatialKernel_productLaws w H.weights_measurable H.weights_continuousOn
    H.weights_positive j hlocal g hg hterminal hG).relabel e
  have hCapacity : (fun a : J => (Finset.univ.filter (fun i => birth i ≤ a)).card) = capacity := by
    funext a
    have h₁ : (Finset.univ.filter (fun i => birth i ≤ a)) =
        Finset.univ.filter (fun i : Fin (j+1) => 2*i.val ≤ (e.symm a).val) := by
      ext i
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,birth]
      change e (besqSpatialBirth i) ≤ a ↔ besqSpatialBirth i ≤ e.symm a
      rw [← e.le_iff_le,e.apply_symm_apply]
    rw [h₁,besqSpatialActiveBirth_card]
    rw [show e.symm a = besqSpatialLevel (τ.symm a) from marksOrderIso_symm_level j a]
    rfl
  have hRec : VariableMarkedScalarRecursion (volume.restrict (Ioi (0:ℝ))) K capacity := by
    have h := variableMarkedScalarRecursion_of_virtualKernelProductLaws besqSpatialVolume _ _ _ _ hVirtual
    change @VariableMarkedScalarRecursion J (inferInstance : LinearOrder J).toDecidableEq
      besqSpatialVolume K (fun a => (Finset.univ.filter (fun i => birth i ≤ a)).card) at h
    rw [hCapacity] at h
    exact (variableMarkedScalarRecursion_decidableEq_irrel
      (inferInstance : LinearOrder J).toDecidableEq inferInstance _ K _).mp h
  have hOutside (a : J) (x : ℝ) (b : J) (y : ℝ) (hx : x ≤ 0) : K a x b y = 0 :=
    generalSpatialKernel_zero_of_nonpositive_left w j g (e.symm a) (e.symm b) hx
  have hOver (u : Fin k → J×ℝ) (hu : ∃ a, capacity a < markCount (fun i => (u i).1) a) :
      markedKernelDeterminant K u = 0 := by
    obtain ⟨a,ha⟩ := hu
    apply hVirtual.det_eq_zero_of_overflow (fun i => (u i).1) (fun i => (u i).2) a
    have hCount : capacity a = (Finset.univ.filter (fun i => birth i ≤ a)).card := (congrFun hCapacity a).symm
    rw [hCount] at ha
    unfold markCount at ha
    convert ha using 2
    congr 1
  obtain ⟨c,hShape⟩ := H.full_det_proportional t start hg hlocal hterminal hG
  letI := H.arrayLaw_probability t ht start Q hQ
  apply generalSpatial_factorial_of_spatial_fullDeterminant τ (generalSpatialArrayLaw D rate t start)
    (generalSpatialArrayDensity D rate t start) (H.arrayLaw_hasDensityOn t ht start hg Q hQ)
    K hm hRec hOutside k hOver c
  have hCarrier : ∀ᵐ x ∂(volume : Measure (HalfArray (j+1))).restrict {x | ArrayRowsPositive x},
      ArrayRowsPositive x ∧ ArrayAdjacentSeparated x :=
    (ae_restrict_mem (measurableSet_arrayRowsPositive _)).and
      (ae_restrict_of_ae (ae_arrayAdjacentSeparated _))
  have hRef := (measurePreserving_arrayReindex_orderedPositive τ).symm (arrayReindex τ)
  have hTransport := hRef.quasiMeasurePreserving.ae hCarrier
  filter_upwards [hTransport] with y hy
  let x := (arrayReindex τ).symm y
  let E := reindexSlots τ
  have hCoord (p : Σ a : J, Fin (capacity a)) : x (E p).1 (E p).2 = y p.1 p.2 := by
    change x (τ.symm p.1) p.2 = y p.1 p.2
    exact congrFun (congrFun ((arrayReindex τ).apply_symm_apply y) p.1) p.2
  have hMatrix : (Matrix.of fun a b : (Σ a : J, Fin (capacity a)) =>
      K a.1 (y a.1 a.2) b.1 (y b.1 b.2)) =
      (Matrix.of fun a b : Particle (j+1) => generalSpatialKernel w j g
        (besqSpatialLevel a.1) (x a.1 a.2) (besqSpatialLevel b.1) (x b.1 b.2)).submatrix E E := by
    ext a b
    simp only [K,generalDiffusionSpatialMarkedKernel,Matrix.of_apply,Matrix.submatrix_apply,hCoord,marksOrderIso_symm_level]
    rfl
  rw [hMatrix,Matrix.det_submatrix_equiv_self]
  exact hShape x hy.1 hy.2

end GeneralSpatialDiffusionData
end MatrixBMDrift.AppendixB
