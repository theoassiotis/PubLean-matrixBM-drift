module

public import InfiniteDyson.DenseWegnerGUEEntryDensity
public import Mathlib.Probability.Independence.Basic

/-! Exact coordinate-law identification for the constructed GUE sampler. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory CauchyMoments
open scoped Topology ENNReal NNReal Matrix ComplexConjugate
namespace InfiniteDyson

/-- Selecting distinct coordinates from a finite product of standard
Gaussians gives exactly the smaller product Gaussian law. -/
theorem measurePreserving_gaussian_coordinate_selection
    {ι κ : Type*} [Fintype ι] [Fintype κ] (g : κ → ι) (hg : Function.Injective g) :
    MeasurePreserving (fun x : ι → ℝ => fun k => x (g k))
      (Measure.pi fun _ : ι => gaussianReal 0 1)
      (Measure.pi fun _ : κ => gaussianReal 0 1) := by
  refine ⟨by fun_prop, ?_⟩
  have hi := (iIndepFun_pi (μ := fun _ : ι => gaussianReal 0 1)
    (X := fun _ => id) (fun _ => aemeasurable_id)).precomp hg
  have hh := hi.map_fun_eq_pi_map (fun k => (measurable_pi_apply (g k)).aemeasurable)
  simpa only [id_eq, (measurePreserving_eval (fun _ : ι => gaussianReal 0 1) _).map_eq] using hh

/-- Standard Gaussian coordinates scaled by sqrt variance and shifted
by the mean have the exact Gaussian law. -/
theorem gaussianReal_map_mean_add_sqrt (a : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (gaussianReal 0 1).map (fun r => a + Real.sqrt t * r) = gaussianReal a (Real.toNNReal t) := by
  have hscale : (gaussianReal 0 1).map (fun r => Real.sqrt t * r) =
      gaussianReal 0 (Real.toNNReal t) := by
    rw [gaussianReal_map_const_mul]
    simp only [mul_zero, mul_one]
    congr 1
    apply NNReal.eq
    exact (Real.sq_sqrt ht).trans (Real.coe_toNNReal t ht).symm
  calc
    _ = ((gaussianReal 0 1).map (fun r => Real.sqrt t * r)).map (fun r => a + r) := by
      rw [Measure.map_map (by fun_prop) (by fun_prop)]
      rfl
    _ = _ := by rw [hscale, gaussianReal_map_const_add]; simp

/-- The independent upper real/imaginary coordinate arrays, paired. -/
def denseGUEStandardUpperPairs (n : ℕ) (q : DenseGUEOffCoordinates n → ℝ) :
    HermitianUpperIndex n → ℝ × ℝ := fun p => (q (p.1,false), q (p.1,true))

theorem measurePreserving_denseGUEStandardUpperPairs (n : ℕ) :
    MeasurePreserving (denseGUEStandardUpperPairs n)
      (Measure.pi fun _ : DenseGUEOffCoordinates n => gaussianReal 0 1)
      (Measure.pi fun _ : HermitianUpperIndex n => (gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  let g : HermitianUpperIndex n ⊕ HermitianUpperIndex n → DenseGUEOffCoordinates n :=
    Sum.elim (fun p => (p.1,false)) (fun p => (p.1,true))
  have hg : Function.Injective g := by
    intro x y h
    cases x <;> cases y <;> simp_all [g, Prod.mk.injEq, Subtype.ext_iff]
  have hSel := measurePreserving_gaussian_coordinate_selection g hg
  have hSplit := measurePreserving_sumPiEquivProdPi
    (fun _ : HermitianUpperIndex n ⊕ HermitianUpperIndex n => gaussianReal 0 1)
  have hPair := MeasurePreserving.symm (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (HermitianUpperIndex n))
    (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (HermitianUpperIndex n)
      (fun _ => gaussianReal 0 1) (fun _ => gaussianReal 0 1))
  convert hPair.comp (hSplit.comp hSel) using 1; rfl

/-- Physical time/source entry coordinates produced by the same actual
independent standard coordinates as the normalized GUE construction. -/
def denseGUEPhysicalCoordinates (n : ℕ) (a : Fin n → ℝ) (t : ℝ)
    (ω : DenseGUESample n) : HermitianCoordinates n :=
  (fun i => a i + Real.sqrt t * ω.1 i,
    fun p => (Real.sqrt (t/2) * ω.2 (p.1,false), Real.sqrt (t/2) * ω.2 (p.1,true)))

/-- The physical source sampler has exactly the independent Gaussian
entry-coordinate law, including its full joint distribution. -/
theorem measurePreserving_denseGUEPhysicalCoordinates (n : ℕ) (a : Fin n → ℝ)
    {t : ℝ} (ht : 0 < t) :
    MeasurePreserving (denseGUEPhysicalCoordinates n a t) (denseGUECoordinateLaw n)
      (denseGUEEntryCoordinateLaw n a t) := by
  have hD := measurePreserving_pi (fun _ : Fin n => gaussianReal 0 1)
    (fun i => gaussianReal (a i) (Real.toNNReal t))
    (fun i => show MeasurePreserving (fun r => a i + Real.sqrt t * r)
      (gaussianReal 0 1) (gaussianReal (a i) (Real.toNNReal t)) from
        ⟨by fun_prop, gaussianReal_map_mean_add_sqrt (a i) ht.le⟩)
  have hR : MeasurePreserving (fun r : ℝ => Real.sqrt (t/2) * r)
      (gaussianReal 0 1) (gaussianReal 0 (Real.toNNReal (t/2))) := by
    refine ⟨by fun_prop, ?_⟩
    simpa only [zero_add] using gaussianReal_map_mean_add_sqrt 0 (by positivity : 0 ≤ t/2)
  have hQ := (measurePreserving_pi
    (fun _ : HermitianUpperIndex n => (gaussianReal 0 1).prod (gaussianReal 0 1))
    (fun _ => (gaussianReal 0 (Real.toNNReal (t/2))).prod (gaussianReal 0 (Real.toNNReal (t/2))))
    (fun _ => hR.prod hR)).comp (measurePreserving_denseGUEStandardUpperPairs n)
  convert hD.prod hQ using 1 <;> rfl


/-- Exact normalization identity between the original normalized GUE
sampler and the physical Gaussian entry chart, including empty size. -/
theorem denseGUEPhysicalCoordinates_matrix_eq (n : ℕ) (a : Fin n → ℝ)
    {t : ℝ} (ht : 0 < t) (ω : DenseGUESample n) :
    (hermitianFromCoordinates (denseGUEPhysicalCoordinates n a t ω) : Matrix (Fin n) (Fin n) ℂ) =
      Matrix.diagonal (fun i => (a i : ℂ)) + (Real.sqrt ((n : ℝ)*t) : ℂ) • denseGUEMatrix n ω := by
  by_cases hn : n = 0
  · subst n
    ext i
    exact Fin.elim0 i
  have hnR : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hs : Real.sqrt (n : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hnR)
  have hD (d : ℝ) : Real.sqrt ((n : ℝ)*t) * (d / Real.sqrt (n : ℝ)) = Real.sqrt t * d := by
    rw [Real.sqrt_mul hnR.le]
    field_simp
  have hRatio : ((n : ℝ)*t) / (2*(n : ℝ)) = t/2 := by field_simp
  have hU : Real.sqrt ((n : ℝ)*t) / Real.sqrt (2*(n : ℝ)) = Real.sqrt (t/2) := by
    rw [← Real.sqrt_div (by positivity : 0 ≤ (n : ℝ)*t), hRatio]
  have hUC : (Real.sqrt ((n : ℝ)*t) : ℂ) / (Real.sqrt (2*(n : ℝ)) : ℂ) =
      (Real.sqrt (t/2) : ℂ) := by exact_mod_cast hU
  let L := hermitianFromCoordinates (denseGUEPhysicalCoordinates n a t ω)
  let R := Matrix.diagonal (fun i => (a i : ℂ)) + (Real.sqrt ((n : ℝ)*t) : ℂ) • denseGUEMatrix n ω
  have hDiag (i : Fin n) : (L : Matrix (Fin n) (Fin n) ℂ) i i = R i i := by
    rw [hermitianFromCoordinates_diagonal]
    simp only [denseGUEPhysicalCoordinates, Matrix.add_apply, Matrix.diagonal_apply_eq,
      Matrix.smul_apply, smul_eq_mul, denseGUEMatrix, ite_eq_left, R]
    push_cast
    have hh := congrArg Complex.ofReal (hD (ω.1 i))
    push_cast at hh
    exact congrArg (fun z : ℂ => (a i : ℂ) + z) hh.symm
  have hUpper (i j : Fin n) (hij : i < j) :
      (L : Matrix (Fin n) (Fin n) ℂ) i j = R i j := by
    rw [hermitianFromCoordinates_upper _ i j hij]
    simp only [denseGUEPhysicalCoordinates, Matrix.add_apply, Matrix.diagonal_apply_ne _ (ne_of_lt hij),
      Matrix.smul_apply, smul_eq_mul, zero_add, denseGUEMatrix,
      ite_eq_right (ne_of_lt hij), ite_eq_left hij, denseGUEUpperEntry, R]
    calc
      _ = (Real.sqrt (t/2) : ℂ) *
          ((ω.2 ((i,j),false) : ℂ) + Complex.I*(ω.2 ((i,j),true) : ℂ)) := by
        apply Complex.ext <;> simp
      _ = _ := by rw [← hUC]; ring
  have hDiagH : (Matrix.diagonal (fun i => (a i : ℂ))).IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro i j
    by_cases hij : i = j
    · subst j
      simp [Matrix.diagonal]
    · simp [Matrix.diagonal, hij, Ne.symm hij]
  have hRH : R.IsHermitian := hDiagH.add ((denseGUEMatrix_hermitian n ω).smul
    (show IsSelfAdjoint (Real.sqrt ((n : ℝ)*t) : ℂ) from by simp [IsSelfAdjoint]))
  ext i j
  by_cases hij : i = j
  · subst j
    exact hDiag i
  · by_cases hlt : i < j
    · exact hUpper i j hlt
    · have hgt : j < i := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hij)
      calc
        _ = star ((L : Matrix (Fin n) (Fin n) ℂ) j i) := (L.isHermitian.apply i j).symm
        _ = star (R j i) := congrArg star (hUpper j i hgt)
        _ = _ := hRH.apply i j


/-- Any measurable intrinsic representative of the actual physical
matrix has the exact Gaussian entry law. The representative equality
is only needed almost surely under the constructed GUE measure. -/
theorem denseGUELaw_map_intrinsic_physical_eq_entryLaw
    (n : ℕ) (a : Fin n → ℝ) {t : ℝ} (ht : 0 < t)
    (F : Matrix (Fin n) (Fin n) ℂ → HermitianMatrix n) (hF : Measurable F)
    (hRaw : ∀ᵐ V ∂denseGUELaw n, (F V : Matrix (Fin n) (Fin n) ℂ) =
      Matrix.diagonal (fun i => (a i : ℂ)) + (Real.sqrt ((n : ℝ)*t) : ℂ) • V) :
    (denseGUELaw n).map F = denseGUEEntryLaw n a t := by
  have hPull : ∀ᵐ ω ∂denseGUECoordinateLaw n,
      (F (denseGUEMatrix n ω) : Matrix (Fin n) (Fin n) ℂ) =
        Matrix.diagonal (fun i => (a i : ℂ)) +
          (Real.sqrt ((n : ℝ)*t) : ℂ) • denseGUEMatrix n ω :=
    ((measurable_denseGUEMatrix n).quasiMeasurePreserving (denseGUECoordinateLaw n)).ae hRaw
  have hAE : (F ∘ denseGUEMatrix n) =ᵐ[denseGUECoordinateLaw n]
      (fun ω => hermitianFromCoordinates (denseGUEPhysicalCoordinates n a t ω)) := by
    filter_upwards [hPull] with ω hω
    apply Subtype.ext
    exact hω.trans (denseGUEPhysicalCoordinates_matrix_eq n a ht ω).symm
  rw [denseGUELaw, Measure.map_map hF (measurable_denseGUEMatrix n), Measure.map_congr hAE]
  change (denseGUECoordinateLaw n).map
    ((hermitianCoordinateMeasurableEquiv n).symm ∘ denseGUEPhysicalCoordinates n a t) = _
  rw [← Measure.map_map (hermitianCoordinateMeasurableEquiv n).symm.measurable
    (measurePreserving_denseGUEPhysicalCoordinates n a ht).measurable,
    (measurePreserving_denseGUEPhysicalCoordinates n a ht).map_eq]
  rfl

/-- Exact entry density for the shifted and time-scaled actual GUE law,
with no matrix-law equality left as a premise. -/
theorem denseGUELaw_map_intrinsic_physical_eq_withDensity
    (n : ℕ) (a : Fin n → ℝ) {t : ℝ} (ht : 0 < t)
    (F : Matrix (Fin n) (Fin n) ℂ → HermitianMatrix n) (hF : Measurable F)
    (hRaw : ∀ᵐ V ∂denseGUELaw n, (F V : Matrix (Fin n) (Fin n) ℂ) =
      Matrix.diagonal (fun i => (a i : ℂ)) + (Real.sqrt ((n : ℝ)*t) : ℂ) • V) :
    (denseGUELaw n).map F = (hermitianEntryMeasure n).withDensity (denseGUEEntryDensity n a t) := by
  rw [denseGUELaw_map_intrinsic_physical_eq_entryLaw n a ht F hF hRaw,
    denseGUEEntryLaw_eq_withDensity n a ht]

end InfiniteDyson
