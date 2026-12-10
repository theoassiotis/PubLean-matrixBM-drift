module

public import MatrixBMDrift.AppendixBMixedGridKernel

/-! The ordered finite-grid law is the full determinant of the marked
extended kernel. The rowwise symmetric law has the same factorial measures. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Matrix Set Filter MeasureTheory ProbabilityTheory InfiniteDyson
open scoped BigOperators ENNReal NNReal

namespace MatrixBMDrift.AppendixB

/-- Evaluate a marked kernel at every slot of a labelled row grid. -/
def fullGridKernelDensity {J : Finset ℝ} {n : ℕ}
    (K : J → ℝ → J → ℝ → ℝ) (y : J → Row n) : ℝ :=
  (Matrix.of fun a b : J × Fin n => K a.1 (y a.1 a.2) b.1 (y b.1 b.2)).det

theorem measurable_fullGridKernelDensity {J : Finset ℝ} {n : ℕ}
    (K : J → ℝ → J → ℝ → ℝ)
    (hK : Measurable (fun p : (J × ℝ) × (J × ℝ) => K p.1.1 p.1.2 p.2.1 p.2.2)) :
    Measurable (fullGridKernelDensity (n:=n) K) := by
  have hd : Continuous (Matrix.det : Matrix (J × Fin n) (J × Fin n) ℝ → ℝ) :=
    continuous_id.matrix_det
  apply hd.measurable.comp
  apply measurable_pi_iff.mpr
  intro a
  apply measurable_pi_iff.mpr
  intro b
  have ha : Measurable (fun y : J → Row n => (a.1,y a.1 a.2)) :=
    measurable_const.prodMk ((measurable_pi_apply a.2).comp (measurable_pi_apply a.1))
  have hb : Measurable (fun y : J → Row n => (b.1,y b.1 b.2)) :=
    measurable_const.prodMk ((measurable_pi_apply b.2).comp (measurable_pi_apply b.1))
  exact hK.comp (ha.prodMk hb)

theorem fullGridKernelDensity_rowPerm {J : Finset ℝ} {n : ℕ}
    (K : J → ℝ → J → ℝ → ℝ) (σ : J → Equiv.Perm (Fin n)) (y : J → Row n) :
    fullGridKernelDensity K (fun a => y a ∘ σ a) = fullGridKernelDensity K y := by
  let e : Equiv.Perm (J × Fin n) :=
    { toFun := fun a => (a.1,σ a.1 a.2)
      invFun := fun a => (a.1,(σ a.1).symm a.2)
      left_inv := fun a => by simp
      right_inv := fun a => by simp }
  exact Matrix.det_submatrix_equiv_self e
    (Matrix.of fun a b : J × Fin n => K a.1 (y a.1 a.2) b.1 (y b.1 b.2))

private theorem rowAt_mem_of_rowsIn {n : ℕ} {C : Set (Row n)} {x : Row n} :
    ∀ (m : ℕ) (z : SliceState n m), RowsIn C x m z → ∀ i, rowAt m z i ∈ C
  | 0, _, _, i => i.elim0
  | m+1, z, hz, i => by
    induction i using Fin.lastCases with
    | last => simpa only [rowAt, Fin.snoc_last] using hz.2
    | cast i =>
      simpa only [rowAt, Fin.snoc_castSucc] using rowAt_mem_of_rowsIn m z.1 hz.1 i

/-- The full determinant on the exact chronological grid is the labelled
determinant product almost everywhere on the ordered row reference. -/
theorem fullGridKernelDensity_timeSliceGrid_ae {n m : ℕ}
    (D : DiffusionFamily) (rate x : Row n) (hx : x ∈ orderedIn D.interval n)
    (hH : determinantH D.eigenfunction rate x ≠ 0) (dt : ℕ → Time) (hdt : ∀ a, 0 < dt a) :
    let τ := observationTimeEquiv dt hdt (m+1)
    (fun z => fullGridKernelDensity (gridExtendedKernel D rate x) (timeSliceGridEquiv τ z))
      =ᵐ[timeSliceReference (orderedIn D.interval n) (m+1)]
    (fun z => Real.exp (-(∑ i, rate i) * (observationTime dt (m+1) : ℝ)) *
      (determinantH D.eigenfunction rate (lastRow x (m+1) z) /
        determinantH D.eigenfunction rate x) * scalarDeterminantProduct D.p x dt (m+1) z) := by
  let τ := observationTimeEquiv dt hdt (m+1)
  have hC : MeasurableSet (orderedIn D.interval n) :=
    (isOpen_orderedIn D.isOpen_interval).measurableSet
  filter_upwards [timeSliceReference_ae_rowsIn hC x hx (m+1)] with z hz
  have hprod := det_conditionedExtendedKernel_timeSlices_fullSize D rate x hH dt hdt z
  rw [← hprod]
  let e : Fin (m+1) × Fin n ≃ (observationTimes dt (m+1)) × Fin n :=
    Equiv.prodCongr τ (Equiv.refl _)
  let M : Matrix ((observationTimes dt (m+1)) × Fin n)
        ((observationTimes dt (m+1)) × Fin n) ℝ :=
    Matrix.of fun a b => gridExtendedKernel D rate x a.1 (timeSliceGridEquiv τ z a.1 a.2)
      b.1 (timeSliceGridEquiv τ z b.1 b.2)
  change M.det = _
  rw [← Matrix.det_submatrix_equiv_self e M]
  congr 1
  ext a b
  have ha : rowAt (m+1) z a.1 a.2 ∈ D.interval := (rowAt_mem_of_rowsIn _ _ hz a.1).1 a.2
  have hb : rowAt (m+1) z b.1 b.2 ∈ D.interval := (rowAt_mem_of_rowsIn _ _ hz b.1).1 b.2
  have htime (i : Fin (m+1)) : (τ i).val.toNNReal = observationTime dt (i.val+1) :=
    Real.toNNReal_coe
  change gridExtendedKernel D rate x (τ a.1) (timeSliceGridEquiv τ z (τ a.1) a.2)
    (τ b.1) (timeSliceGridEquiv τ z (τ b.1) b.2) = _
  simp only [timeSliceGridEquiv_apply, gridExtendedKernel, ha, hb, and_self, ite_true, htime,
    Matrix.of_apply]

/-- Actual conditioned path slices and their full-grid determinant density.
The symmetric full-product determinant is integrable and nonnegative almost
everywhere, so its lower marginals may use ordinary real Fubini. -/
theorem conditioned_timeSliceConfigurationLaw_fullGrid {n m : ℕ}
    (D : DiffusionFamily) (rate x : Row n) (hD : D.IsAdmissible)
    (hAO : D.AsymptoticallyOrdered) (hstrict : StrictMono rate) (hr : ∀ i, 0 ≤ rate i)
    (hx : x ∈ orderedIn D.interval n) (hp : ∀ t, Measurable (Function.uncurry (D.p t)))
    (dt : ℕ → Time) (hdt : ∀ a, 0 < dt a) :
    let P := cond (independentLaw (fun i => D.paths (rate i)) x) (noCollision D.interval)
    let J := observationTimes dt (m+1)
    let τ := observationTimeEquiv dt hdt (m+1)
    let F := fullGridKernelDensity (gridExtendedKernel D rate x (J:=J))
    timeSliceConfigurationLaw P dt τ =
      (gridOrderedLaw J (volume.restrict D.interval) F).map (finiteGridConfigurationPath J) ∧
    Integrable F (gridProductReference J n (volume.restrict D.interval)) ∧
    (∀ᵐ y ∂gridProductReference J n (volume.restrict D.interval), 0 ≤ F y) := by
  dsimp only
  let J := observationTimes dt (m+1)
  let τ := observationTimeEquiv dt hdt (m+1)
  let K := gridExtendedKernel D rate x (J:=J)
  let F := fullGridKernelDensity (n:=n) K
  let P := cond (independentLaw (fun i => D.paths (rate i)) x) (noCollision D.interval)
  obtain ⟨Q, hQ, _⟩ := section3 n D rate hD hAO hstrict hr
  have hH := (hQ x hx).1.ne'
  let _ : IsProbabilityMeasure P := (hQ x hx).2.2.1
  let _ : IsProbabilityMeasure (P.map (timeSliceObservation dt (m+1))) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_timeSliceObservation dt (m+1)).aemeasurable).mpr
      inferInstance
  have hF : Measurable F := measurable_fullGridKernelDensity K
    (measurable_gridExtendedKernel D rate x hD hr hp)
  have hd := conditioned_timeSliceLaw_hasDensity_of_jointVersion D rate x hD hAO hstrict hr hx
    hp dt hdt (m+1)
  have hda : HasDensityOn (P.map (timeSliceObservation dt (m+1)))
      (timeSliceReference (orderedIn D.interval n) (m+1)) univ (F ∘ timeSliceGridEquiv τ) := by
    apply hd.congr_ae
    rw [Measure.restrict_univ]
    exact (fullGridKernelDensity_timeSliceGrid_ae D rate x hx hH dt hdt (m:=m)).symm
  have he := measurePreserving_timeSliceGridEquiv (n:=n) τ D.interval
  have hInt : Integrable (F ∘ timeSliceGridEquiv τ)
      (timeSliceReference (orderedIn D.interval n) (m+1)) := by
    simpa only [Measure.restrict_univ] using hda.integrable_of_probability
  have hIntOrd := (he.integrable_comp_emb (timeSliceGridEquiv τ).measurableEmbedding).mp hInt
  have hNonneg : ∀ᵐ z ∂timeSliceReference (orderedIn D.interval n) (m+1),
      0 ≤ F (timeSliceGridEquiv τ z) := by
    simpa only [Measure.restrict_univ, Function.comp_apply] using hda.2.1
  have hNonnegOrd : ∀ᵐ y ∂gridOrderedReference J n (volume.restrict D.interval), 0 ≤ F y := by
    rw [← he.map_eq]
    exact (ae_map_iff (timeSliceGridEquiv τ).measurable.aemeasurable
      (measurableSet_le measurable_const hF)).mpr hNonneg
  exact ⟨timeSliceConfigurationLaw_eq_gridOrderedLaw P dt τ D.interval F hF hda,
    integrable_gridProduct_of_ordered J _ F hF (fullGridKernelDensity_rowPerm K) hIntOrd,
    nonneg_ae_gridProduct_of_ordered J _ F hF (fullGridKernelDensity_rowPerm K) hNonnegOrd⟩

end MatrixBMDrift.AppendixB
