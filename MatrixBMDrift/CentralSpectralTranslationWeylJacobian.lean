module

public import MatrixBMDrift.CentralSpectralTranslationWeylRoots
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.Probability.Distributions.Gaussian.Multivariate


























/-! Source section: `OV/FinitePiScaling.lean`. -/

/-! # Finite scalar products and the exact joint radial normalization -/

@[expose] public section WeylSourcePart46

open MeasureTheory Set Finset
open scoped ENNReal

namespace OV

theorem sigmaFinite_ennreal_smul {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [SigmaFinite μ] (c : ℝ≥0∞) (hc : c < ∞) : SigmaFinite (c • μ) := by
  refine ⟨⟨⟨spanningSets μ, fun _ => trivial, fun n => ?_, iUnion_spanningSets μ⟩⟩⟩
  rw [Measure.smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top hc (measure_spanningSets_lt_top μ n)

theorem finitePi_const_smul {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    (μ : ι → Measure α) [∀ i, SigmaFinite (μ i)] (c : ℝ≥0∞) (hc : c < ∞) :
    Measure.pi (fun i => c • μ i) = c ^ Fintype.card ι • Measure.pi μ := by
  let : ∀ i, SigmaFinite (c • μ i) := fun i => sigmaFinite_ennreal_smul (μ i) c hc
  apply Measure.pi_eq
  intro s hs
  rw [Measure.smul_apply, Measure.pi_pi]
  simp only [Measure.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]

end OV

namespace OV.MatrixModel

theorem complex_squaredRadii_volume_explicit (N : ℕ) :
    (volume : Measure (Fin N → ℂ)).map (fun v : Fin N → ℂ => fun i => ‖v i‖^2) =
      (ENNReal.ofReal Real.pi)^N • (volume : Measure (Fin N → ℝ)).restrict {r | ∀ i, 0 < r i} := by
  rw [complex_squaredRadii_volume, OV.finitePi_const_smul _ _ ENNReal.ofReal_lt_top]
  have he : Measure.pi (fun _ : Fin N => (volume : Measure ℝ).restrict (Ioi 0)) =
      (volume : Measure (Fin N → ℝ)).restrict {r | ∀ i, 0 < r i} := by
    rw [← Measure.restrict_pi_pi (fun _ : Fin N => (volume : Measure ℝ)) (fun _ => Ioi 0)]
    congr 1
    ext r
    simp
  rw [he, Fintype.card_fin]

end OV.MatrixModel


end WeylSourcePart46

/-! Source section: `OV/UnitaryGaussian.lean`. -/

/-! # Complex Gaussian vectors and unitary invariance -/

@[expose] public section WeylSourcePart47

open Matrix MeasureTheory ProbabilityTheory Module WithLp
open scoped ComplexInnerProductSpace

namespace OV.MatrixModel

theorem norm_unitary_mulVec {N : ℕ} (U : UnitaryMatrix N) (v : EuclideanSpace ℂ (Fin N)) :
    ‖(toLp 2 ((U : Matrix (Fin N) (Fin N) ℂ) *ᵥ v) : EuclideanSpace ℂ (Fin N))‖ = ‖v‖ := by
  have hU : star (U : Matrix (Fin N) (Fin N) ℂ) * (U : Matrix (Fin N) (Fin N) ℂ) = 1 :=
    Unitary.coe_star_mul_self U
  have hi : inner ℂ (toLp 2 ((U : Matrix (Fin N) (Fin N) ℂ) *ᵥ v) : EuclideanSpace ℂ (Fin N))
      (toLp 2 ((U : Matrix (Fin N) (Fin N) ℂ) *ᵥ v) : EuclideanSpace ℂ (Fin N)) = inner ℂ v v := by
    rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm, Matrix.star_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
    change (star (ofLp v) ᵥ* (star (U : Matrix (Fin N) (Fin N) ℂ) *
      (U : Matrix (Fin N) (Fin N) ℂ))) ⬝ᵥ ofLp v = _
    rw [hU, Matrix.vecMul_one, dotProduct_comm]
    rfl
  simp only [inner_self_eq_norm_sq_to_K] at hi
  have hs : ‖(toLp 2 ((U : Matrix (Fin N) (Fin N) ℂ) *ᵥ v) : EuclideanSpace ℂ (Fin N))‖ ^ 2 =
      ‖v‖ ^ 2 := by exact_mod_cast hi
  nlinarith [norm_nonneg v,
    norm_nonneg (toLp 2 ((U : Matrix (Fin N) (Fin N) ℂ) *ᵥ v) : EuclideanSpace ℂ (Fin N))]

/-- Multiplication by a unitary matrix as a complex linear isometric equivalence. -/
noncomputable def unitaryVectorEquiv {N : ℕ} (U : UnitaryMatrix N) :
    EuclideanSpace ℂ (Fin N) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin N) where
  toLinearEquiv := (WithLp.linearEquiv 2 ℂ (Fin N → ℂ)).trans
    ((Matrix.UnitaryGroup.toLinearEquiv U).trans (WithLp.linearEquiv 2 ℂ (Fin N → ℂ)).symm)
  norm_map' := norm_unitary_mulVec U

theorem unitaryVectorEquiv_apply {N : ℕ} (U : UnitaryMatrix N) (v : EuclideanSpace ℂ (Fin N)) :
    unitaryVectorEquiv U v = toLp 2 ((U : Matrix (Fin N) (Fin N) ℂ) *ᵥ v) := rfl

noncomputable def unitaryVectorRealEquiv {N : ℕ} (U : UnitaryMatrix N) :
    EuclideanSpace ℂ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin N) where
  toLinearEquiv := (unitaryVectorEquiv U).toLinearEquiv.restrictScalars ℝ
  norm_map' := (unitaryVectorEquiv U).norm_map

/-- Standard real-isotropic Gaussian vectors in complex Euclidean space are
invariant under complex unitary transformations. -/
theorem stdGaussian_unitary_invariant {N : ℕ} (U : UnitaryMatrix N) :
    (stdGaussian (EuclideanSpace ℂ (Fin N))).map (unitaryVectorEquiv U) =
      stdGaussian (EuclideanSpace ℂ (Fin N)) :=
  stdGaussian_map (unitaryVectorRealEquiv U)

noncomputable def normalizedVector {N : ℕ} (v : EuclideanSpace ℂ (Fin N)) :
    EuclideanSpace ℂ (Fin N) := ‖v‖⁻¹ • v

theorem measurable_normalizedVector (N : ℕ) : Measurable (@normalizedVector N) :=
  measurable_norm.inv.smul measurable_id

theorem normalizedVector_unitary {N : ℕ} (U : UnitaryMatrix N)
    (v : EuclideanSpace ℂ (Fin N)) :
    normalizedVector (unitaryVectorEquiv U v) = unitaryVectorEquiv U (normalizedVector v) := by
  change ‖unitaryVectorRealEquiv U v‖⁻¹ • unitaryVectorRealEquiv U v =
    unitaryVectorRealEquiv U (‖v‖⁻¹ • v)
  rw [(unitaryVectorRealEquiv U).norm_map, map_smul]

theorem normalizedVector_norm {N : ℕ} {v : EuclideanSpace ℂ (Fin N)} (hv : v ≠ 0) :
    ‖normalizedVector v‖ = 1 := by
  rw [normalizedVector, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

noncomputable def normalizedGaussian (N : ℕ) : Measure (EuclideanSpace ℂ (Fin N)) :=
  (stdGaussian (EuclideanSpace ℂ (Fin N))).map normalizedVector

instance normalizedGaussian_probability (N : ℕ) : IsProbabilityMeasure (normalizedGaussian N) := by
  unfold normalizedGaussian
  infer_instance

theorem normalizedGaussian_unitary_invariant {N : ℕ} (U : UnitaryMatrix N) :
    (normalizedGaussian N).map (unitaryVectorEquiv U) = normalizedGaussian N := by
  rw [normalizedGaussian, Measure.map_map (unitaryVectorEquiv U).continuous.measurable
    (measurable_normalizedVector N)]
  have he : (unitaryVectorEquiv U) ∘ normalizedVector = normalizedVector ∘ (unitaryVectorEquiv U) := by
    funext v
    exact (normalizedVector_unitary U v).symm
  rw [he, ← Measure.map_map (measurable_normalizedVector N)
    (unitaryVectorEquiv U).continuous.measurable, stdGaussian_unitary_invariant]

/-- A nondegenerate finite-dimensional standard Gaussian avoids the origin. -/
theorem stdGaussian_ae_ne_zero (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] :
    ∀ᵐ v ∂stdGaussian E, v ≠ 0 := by
  let b := stdOrthonormalBasis ℝ E
  have hdim : 0 < Module.finrank ℝ E := Module.finrank_pos
  let i : Fin (Module.finrank ℝ E) := ⟨0, hdim⟩
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal (by norm_num)
  have hz : ∀ᵐ t ∂gaussianReal 0 1, t ≠ (0 : ℝ) := by
    rw [ae_iff]
    simp
  have hcoord := (measurePreserving_eval (fun _ : Fin (Module.finrank ℝ E) => gaussianReal 0 1) i).quasiMeasurePreserving.ae hz
  rw [stdGaussian]
  apply (ae_map_iff (by fun_prop : Measurable
    (fun x : Fin (Module.finrank ℝ E) → ℝ => ∑ j, x j • b j)).aemeasurable
      (measurableSet_singleton (0 : E)).compl).mpr
  filter_upwards [hcoord] with x hx
  intro he
  have hb : (∑ j, x j • b j) = b.repr.symm (toLp 2 x) := b.sum_repr_symm _
  rw [hb] at he
  have hz' : toLp 2 x = (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :=
    b.repr.symm.injective (by simpa using he)
  exact hx (congrArg (fun v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) => v i) hz')

theorem normalizedGaussian_ae_norm_one (N : ℕ) :
    ∀ᵐ v ∂normalizedGaussian (N + 1), ‖v‖ = 1 := by
  rw [normalizedGaussian]
  apply (ae_map_iff (measurable_normalizedVector (N + 1)).aemeasurable
    (isClosed_eq continuous_norm continuous_const).measurableSet).mpr
  filter_upwards [stdGaussian_ae_ne_zero (EuclideanSpace ℂ (Fin (N + 1)))] with v hv
  exact normalizedVector_norm hv

end OV.MatrixModel


end WeylSourcePart47

/-! Source section: `OV/ComplexVectorVolume.lean`. -/

/-! # Complex vector Lebesgue measure is preserved by a unitary matrix -/

@[expose] public section WeylSourcePart48

open Matrix MeasureTheory ProbabilityTheory WithLp Finset
open scoped ENNReal

namespace OV.MatrixModel

noncomputable def isotropicComplexPDFReal (z : ℂ) : ℝ :=
  (2 * Real.pi)⁻¹ * Real.exp (-‖z‖^2 / 2)

theorem integrable_isotropicComplexPDFReal : Integrable isotropicComplexPDFReal := by
  have hp (z : ℂ) : 0 ≤ isotropicComplexPDFReal z := by unfold isotropicComplexPDFReal; positivity
  have he : ∫⁻ z : ℂ, ENNReal.ofReal (isotropicComplexPDFReal z) = 1 := by
    have h := congrArg (fun μ : Measure ℂ => μ Set.univ) stdGaussian_complex_density
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, measure_univ] at h
    exact h.symm
  refine ⟨(by unfold isotropicComplexPDFReal; fun_prop), ?_⟩
  exact (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hp)).mpr (by rw [he]; exact ENNReal.one_lt_top)

noncomputable def isotropicVectorPDF {N : ℕ} (v : Fin N → ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal ((2 * Real.pi)⁻¹ ^ N * Real.exp (-(∑ i, ‖v i‖^2) / 2))

theorem isotropicVectorPDF_eq_product {N : ℕ} (v : Fin N → ℂ) :
    isotropicVectorPDF v = ENNReal.ofReal (∏ i, isotropicComplexPDFReal (v i)) := by
  unfold isotropicVectorPDF isotropicComplexPDFReal
  rw [Finset.prod_mul_distrib, Finset.prod_const, card_univ, Fintype.card_fin,
    ← Real.exp_sum, ← Finset.sum_div, Finset.sum_neg_distrib]

theorem isotropicVectorGaussian_density (N : ℕ) :
    Measure.pi (fun _ : Fin N => stdGaussian ℂ) = (volume : Measure (Fin N → ℂ)).withDensity isotropicVectorPDF := by
  have h := OV.finitePi_withDensity (fun _ => (volume : Measure ℂ))
    (fun _ : Fin N => isotropicComplexPDFReal) (fun _ => integrable_isotropicComplexPDFReal)
    (fun _ z => by unfold isotropicComplexPDFReal; positivity)
  simp_rw [← isotropicVectorPDF_eq_product] at h
  have he : (volume : Measure ℂ).withDensity (fun z => ENNReal.ofReal (isotropicComplexPDFReal z)) = stdGaussian ℂ :=
    stdGaussian_complex_density.symm
  simp_rw [he] at h
  exact h

theorem unitary_mulVec_sum_norm_sq {N : ℕ} (U : UnitaryMatrix N) (v : Fin N → ℂ) :
    (∑ i, ‖((U : Matrix (Fin N) (Fin N) ℂ) *ᵥ v) i‖^2) = ∑ i, ‖v i‖^2 := by
  have h := congrArg (fun t : ℝ => t^2) (norm_unitary_mulVec_finite U (toLp 2 v))
  simpa only [EuclideanSpace.norm_sq_eq] using h

theorem isotropicVectorGaussian_unitary {N : ℕ} (U : UnitaryMatrix N) :
    (Measure.pi (fun _ : Fin N => stdGaussian ℂ)).map
      (fun v => (U : Matrix (Fin N) (Fin N) ℂ) *ᵥ v) = Measure.pi (fun _ : Fin N => stdGaussian ℂ) := by
  let e := MeasurableEquiv.toLp 2 (Fin N → ℂ)
  apply e.measurableEmbedding.map_injective
  have hm : Measurable (fun v : Fin N → ℂ => (U : Matrix (Fin N) (Fin N) ℂ) *ᵥ v) := by fun_prop
  rw [Measure.map_map e.measurable hm]
  have he : e ∘ (fun v => (U : Matrix (Fin N) (Fin N) ℂ) *ᵥ v) =
      finiteUnitaryVectorRealEquiv U ∘ e := rfl
  rw [he, ← Measure.map_map (finiteUnitaryVectorRealEquiv U).continuous.measurable e.measurable]
  change ((Measure.pi (fun _ : Fin N => stdGaussian ℂ)).map (toLp 2)).map _ =
    (Measure.pi (fun _ : Fin N => stdGaussian ℂ)).map (toLp 2)
  rw [stdGaussian_complex_pi_finite, stdGaussian_map]

theorem complexVectorVolume_unitary {N : ℕ} (U : UnitaryMatrix N) :
    (volume : Measure (Fin N → ℂ)).map (fun v => (U : Matrix (Fin N) (Fin N) ℂ) *ᵥ v) = volume := by
  let μ := Measure.pi (fun _ : Fin N => stdGaussian ℂ)
  have hm : Measurable (@isotropicVectorPDF N) := by unfold isotropicVectorPDF; fun_prop
  have hp (v : Fin N → ℂ) : 0 < isotropicVectorPDF v := by unfold isotropicVectorPDF; positivity
  have hr : (volume : Measure (Fin N → ℂ)) = μ.withDensity (fun v => (isotropicVectorPDF v)⁻¹) := by
    dsimp only [μ]
    rw [isotropicVectorGaussian_density]
    exact (withDensity_inv_same₀ hm.aemeasurable
      (Filter.Eventually.of_forall (fun v => (hp v).ne'))
      (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_ne_top))).symm
  let e : (Fin N → ℂ) ≃ᵐ (Fin N → ℂ) :=
    (Matrix.UnitaryGroup.toLinearEquiv U).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have he (v : Fin N → ℂ) : e v = (U : Matrix (Fin N) (Fin N) ℂ) *ᵥ v := rfl
  have hq (v : Fin N → ℂ) : isotropicVectorPDF (e v) = isotropicVectorPDF v := by
    rw [he]
    unfold isotropicVectorPDF
    rw [unitary_mulVec_sum_norm_sq]
  have hinv : Measurable (fun v : Fin N → ℂ => (isotropicVectorPDF v)⁻¹) := hm.inv
  change (volume : Measure (Fin N → ℂ)).map e = _
  rw [hr, map_withDensity_equiv _ e hinv]
  have hμ : μ.map e = μ := isotropicVectorGaussian_unitary U
  rw [hμ]
  apply withDensity_congr_ae
  apply Filter.Eventually.of_forall
  intro v
  change (isotropicVectorPDF (e.symm v))⁻¹ = (isotropicVectorPDF v)⁻¹
  rw [← hq (e.symm v), e.apply_symm_apply]

end OV.MatrixModel


end WeylSourcePart48

/-! Source section: `OV/ReverseRootChart.lean`. -/

/-! # Neretin's reverse interlacing chart and its positive domain -/

@[expose] public section WeylSourcePart49

open Finset Set Polynomial

namespace OV.Orbital

def UpperGapCoordinates {N : ℕ} (x : Tuple N) : Set (Fin (N + 1) → ℝ) :=
  {y | ∀ i, x.x i < y i.castSucc ∧ y i.succ < x.x i}

def upperGapTuple {N : ℕ} (x : Tuple N) (y : Fin (N + 1) → ℝ)
    (hy : y ∈ UpperGapCoordinates x) : Tuple (N + 1) :=
  ⟨y, (Fin.strictAnti_iff_succ_lt.mpr (fun i => (hy i).2.trans (hy i).1)).antitone⟩

noncomputable def reverseRootMap {N : ℕ} (x : Tuple N)
    (y : Fin (N + 1) → ℝ) : Fin (N + 1) → ℝ :=
  Fin.snoc (fun i : Fin N => -(∏ j, (x.x i - y j)) /
    ∏ k ∈ univ.erase i, (x.x i - x.x k)) ((∑ j, y j) - ∑ i, x.x i)

theorem reverseRootMap_of_tuple {N : ℕ} (x : Tuple N) (y : Tuple (N + 1)) :
    reverseRootMap x y.x = Fin.snoc (reverseResidues x y) (traceIncrement x y) := by
  have he : (fun i : Fin N => -(∏ j, (x.x i - y.x j)) /
      ∏ k ∈ univ.erase i, (x.x i - x.x k)) = reverseResidues x y := by
    funext i
    simp [reverseResidues, rootPolynomial, Polynomial.eval_prod]
  unfold reverseRootMap
  rw [he]
  rfl

theorem reverseRootMap_positive_residues {N : ℕ} (x : Tuple N) (hx : StrictAnti x.x)
    (y : Fin (N + 1) → ℝ) (hy : y ∈ UpperGapCoordinates x) :
    ∀ i : Fin N, 0 < reverseRootMap x y i.castSucc := by
  have he := reverseRootMap_of_tuple x (upperGapTuple x y hy)
  change reverseRootMap x y = _ at he
  rw [he]
  intro i
  simpa only [Fin.snoc_castSucc] using reverseResidues_pos x hx (upperGapTuple x y hy) hy i

theorem reverseRootMap_borderedRoots {N : ℕ} (x : Tuple N) (hx : StrictAnti x.x)
    (ξ : Fin N → ℝ) (hξ : ∀ i, 0 < ξ i) (η : ℝ) :
    reverseRootMap x (borderedRoots x hx ξ hξ η).x = Fin.snoc ξ η := by
  rw [reverseRootMap_of_tuple, reverseResidues_borderedRoots, traceIncrement_borderedRoots]

theorem borderedRoots_reverseRootMap {N : ℕ} (x : Tuple N) (hx : StrictAnti x.x)
    (y : Fin (N + 1) → ℝ) (hy : y ∈ UpperGapCoordinates x) :
    (borderedRoots x hx (fun i => reverseRootMap x y i.castSucc)
      (reverseRootMap_positive_residues x hx y hy) (reverseRootMap x y (Fin.last N))).x = y := by
  have he := reverseRootMap_of_tuple x (upperGapTuple x y hy)
  change reverseRootMap x y = _ at he
  have hξ : (fun i : Fin N => reverseRootMap x y i.castSucc) = reverseResidues x (upperGapTuple x y hy) := by
    rw [he]; simp
  have hη : reverseRootMap x y (Fin.last N) = traceIncrement x (upperGapTuple x y hy) := by rw [he]; simp
  simp only [hξ, hη]
  exact congrArg Tuple.x (borderedRoots_reverseResidues x hx (upperGapTuple x y hy) hy)

theorem reverseRootMap_injOn {N : ℕ} (x : Tuple N) (hx : StrictAnti x.x) :
    InjOn (reverseRootMap x) (UpperGapCoordinates x) := by
  intro y hy z hz he
  have hξ : (fun i : Fin N => reverseRootMap x y i.castSucc) = fun i => reverseRootMap x z i.castSucc :=
    congrArg (fun v : Fin (N + 1) → ℝ => fun i : Fin N => v i.castSucc) he
  have hη := congrFun he (Fin.last N)
  have hr := borderedRoots_reverseRootMap x hx y hy
  have hs := borderedRoots_reverseRootMap x hx z hz
  have hh : y = (borderedRoots x hx (fun i => reverseRootMap x z i.castSucc)
      (reverseRootMap_positive_residues x hx z hz) (reverseRootMap x z (Fin.last N))).x := by
    simpa only [hξ, hη] using hr.symm
  exact hh.trans hs

theorem reverseRootMap_image {N : ℕ} (x : Tuple N) (hx : StrictAnti x.x) :
    reverseRootMap x '' UpperGapCoordinates x = {r | ∀ i : Fin N, 0 < r i.castSucc} := by
  ext r
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact reverseRootMap_positive_residues x hx y hy
  · intro hr
    let y := borderedRoots x hx (fun i => r i.castSucc) hr (r (Fin.last N))
    refine ⟨y.x, (borderedRoots_spec x hx _ hr _).1, ?_⟩
    rw [reverseRootMap_borderedRoots]
    funext i
    induction i using Fin.lastCases <;> simp

theorem reverseRootMap_positive_top_iff {N : ℕ} (x : Tuple N) (hx : StrictAnti x.x)
    (hx0 : ∀ i, 0 < x.x i) (y : Fin (N + 1) → ℝ) (hy : y ∈ UpperGapCoordinates x) :
    (∀ j, 0 < y j) ↔
      (∑ i : Fin N, reverseRootMap x y i.castSucc / x.x i) < reverseRootMap x y (Fin.last N) := by
  have he := borderedRoots_positive_iff x hx hx0 (fun i => reverseRootMap x y i.castSucc)
    (reverseRootMap_positive_residues x hx y hy) (reverseRootMap x y (Fin.last N))
  rwa [borderedRoots_reverseRootMap x hx y hy] at he

/-- Gamma coordinates for the positive Laguerre integral: divide each residue
by its fixed lower point and subtract their sum from the trace coordinate. -/
noncomputable def laguerreRootMap {N : ℕ} (x : Tuple N)
    (y : Fin (N + 1) → ℝ) : Fin (N + 1) → ℝ :=
  Fin.snoc (fun i : Fin N => reverseRootMap x y i.castSucc / x.x i)
    (reverseRootMap x y (Fin.last N) - ∑ i : Fin N, reverseRootMap x y i.castSucc / x.x i)

def PositiveUpperGapCoordinates {N : ℕ} (x : Tuple N) : Set (Fin (N + 1) → ℝ) :=
  {y | y ∈ UpperGapCoordinates x ∧ ∀ j, 0 < y j}

theorem laguerreRootMap_positive {N : ℕ} (x : Tuple N) (hx : StrictAnti x.x)
    (hx0 : ∀ i, 0 < x.x i) (y : Fin (N + 1) → ℝ) (hy : y ∈ PositiveUpperGapCoordinates x) :
    ∀ j, 0 < laguerreRootMap x y j := by
  have hr := reverseRootMap_positive_residues x hx y hy.1
  have ht := (reverseRootMap_positive_top_iff x hx hx0 y hy.1).mp hy.2
  intro j
  induction j using Fin.lastCases with
  | last => simpa only [laguerreRootMap, Fin.snoc_last] using sub_pos.mpr ht
  | cast j => simpa only [laguerreRootMap, Fin.snoc_castSucc] using div_pos (hr j) (hx0 j)

theorem laguerreRootMap_injOn {N : ℕ} (x : Tuple N) (hx : StrictAnti x.x)
    (hx0 : ∀ i, 0 < x.x i) : InjOn (laguerreRootMap x) (PositiveUpperGapCoordinates x) := by
  intro y hy z hz he
  apply reverseRootMap_injOn x hx hy.1 hz.1
  have hr (i : Fin N) : reverseRootMap x y i.castSucc = reverseRootMap x z i.castSucc := by
    have hh := congrFun he i.castSucc
    simp only [laguerreRootMap, Fin.snoc_castSucc] at hh
    exact (div_left_inj' (hx0 i).ne').mp hh
  have ht := congrFun he (Fin.last N)
  simp only [laguerreRootMap, Fin.snoc_last, hr] at ht
  funext j
  induction j using Fin.lastCases with
  | last => linarith
  | cast j => exact hr j

theorem laguerreRootMap_image {N : ℕ} (x : Tuple N) (hx : StrictAnti x.x)
    (hx0 : ∀ i, 0 < x.x i) :
    laguerreRootMap x '' PositiveUpperGapCoordinates x = {u | ∀ j, 0 < u j} := by
  ext u
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact laguerreRootMap_positive x hx hx0 y hy
  · intro hu
    let ξ (i : Fin N) := x.x i * u i.castSucc
    have hξ (i) : 0 < ξ i := mul_pos (hx0 i) (hu i.castSucc)
    let η := u (Fin.last N) + ∑ i : Fin N, u i.castSucc
    let y := borderedRoots x hx ξ hξ η
    have hd (i : Fin N) : ξ i / x.x i = u i.castSucc := mul_div_cancel_left₀ _ (hx0 i).ne'
    have hyp : ∀ j, 0 < y.x j := (borderedRoots_positive_iff x hx hx0 ξ hξ η).mpr (by
      simp_rw [hd]
      dsimp [η]
      linarith [hu (Fin.last N)])
    refine ⟨y.x, ⟨(borderedRoots_spec x hx ξ hξ η).1, hyp⟩, ?_⟩
    have hr : reverseRootMap x y.x = Fin.snoc ξ η := reverseRootMap_borderedRoots x hx ξ hξ η
    unfold laguerreRootMap
    rw [hr]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, hd]
    funext j
    induction j using Fin.lastCases <;> simp [η]

end OV.Orbital


end WeylSourcePart49

/-! Source section: `OV/ReverseRootJacobian.lean`. -/

/-! # The reverse interlacing Jacobian without a Cauchy determinant theorem -/

@[expose] public section WeylSourcePart50

open Matrix Polynomial Finset

namespace OV.Orbital

noncomputable def borderedVandermonde {N : ℕ} (x : Fin N → ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of (fun i k => Fin.lastCases (fun k => if k = Fin.last N then 1 else 0)
    (fun i k => x i ^ k.val) i k)

noncomputable def reverseEvaluationMatrix {N : ℕ} (x : Fin N → ℝ) (y : Fin (N + 1) → ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of (fun i j => Fin.lastCases 1
    (fun i => (coordinateDeletePolynomial y j).eval (x i)) i)

theorem det_borderedVandermonde {N : ℕ} (x : Fin N → ℝ) :
    (borderedVandermonde x).det = (Matrix.vandermonde x).det := by
  have hrow (i : Fin N) : borderedVandermonde x (Fin.last N) i.castSucc = 0 := by
    simp [borderedVandermonde]
  have hlast : borderedVandermonde x (Fin.last N) (Fin.last N) = 1 := by
    simp [borderedVandermonde]
  rw [Matrix.det_succ_row _ (Fin.last N), Finset.sum_eq_single (Fin.last N)]
  · rw [hlast, mul_one]
    have hsign : (-1 : ℝ) ^ ((Fin.last N).val + (Fin.last N).val) = 1 := by
      rw [Fin.val_last, pow_add, ← mul_pow]
      norm_num
    rw [hsign, one_mul]
    congr 1
    ext i j
    simp [Matrix.submatrix_apply, Fin.succAbove_last, borderedVandermonde, Matrix.vandermonde_apply]
  · intro j _ hj
    induction j using Fin.lastCases with
    | last => exact (hj rfl).elim
    | cast j => rw [hrow]; simp
  · simp

theorem reverseEvaluationMatrix_factorization {N : ℕ}
    (x : Fin N → ℝ) (y : Fin (N + 1) → ℝ) :
    reverseEvaluationMatrix x y = borderedVandermonde x * rootCoefficientMatrix y := by
  ext i j
  induction i using Fin.lastCases with
  | last =>
    have hcoeff : (coordinateDeletePolynomial y j).coeff N = 1 := by
      have hm : (coordinateDeletePolynomial y j).Monic := Polynomial.monic_prod_X_sub_C y (univ.erase j)
      simpa only [coordinateDeletePolynomial_natDegree, Nat.add_sub_cancel] using hm.coeff_natDegree
    simp [reverseEvaluationMatrix, Matrix.mul_apply, borderedVandermonde,
      rootCoefficientMatrix, hcoeff]
  | cast i =>
    have he := eval_coefficientMatrix (fun _ : Fin (N + 1) => x i) (coordinateDeletePolynomial y)
      (fun k => by rw [coordinateDeletePolynomial_natDegree]; omega)
    have hh := congrArg (fun A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ => A 0 j) he
    simpa [reverseEvaluationMatrix, Matrix.mul_apply, borderedVandermonde,
      rootCoefficientMatrix, Matrix.vandermonde_apply] using hh

noncomputable def reverseRootJacobianMatrix {N : ℕ} (x : Fin N → ℝ) (y : Fin (N + 1) → ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of (fun i j => Fin.lastCases 1 (fun i =>
    (∏ k ∈ univ.erase i, (x i - x k))⁻¹ * (coordinateDeletePolynomial y j).eval (x i)) i)

/-- Neretin Lemma 2.3(c): the larger Vandermonde divided by the fixed smaller
Vandermonde, with the correct absolute determinant and no missing factors. -/
theorem abs_det_reverseRootJacobianMatrix {N : ℕ} (x : Fin N → ℝ) (hx : Function.Injective x)
    (y : Fin (N + 1) → ℝ) (hy : Function.Injective y) :
    |(reverseRootJacobianMatrix x y).det| = |(Matrix.vandermonde y).det| / |(Matrix.vandermonde x).det| := by
  have he : reverseRootJacobianMatrix x y = Matrix.of (fun (i j : Fin (N + 1)) =>
      Fin.lastCases 1 (fun i => (∏ k ∈ univ.erase i, (x i - x k))⁻¹) i *
        reverseEvaluationMatrix x y i j) := by
    ext i j
    induction i using Fin.lastCases <;> simp [reverseRootJacobianMatrix, reverseEvaluationMatrix]
  rw [he, Matrix.det_mul_column, abs_mul, Fin.prod_univ_castSucc]
  simp only [Fin.lastCases_castSucc, Fin.lastCases_last, mul_one]
  rw [Finset.prod_inv_distrib, abs_inv, Finset.abs_prod]
  simp_rw [Finset.abs_prod]
  rw [prod_offDiagonal_abs, reverseEvaluationMatrix_factorization, Matrix.det_mul, abs_mul,
    det_borderedVandermonde, abs_det_rootCoefficientMatrix y hy]
  have hn : |(Matrix.vandermonde x).det| ≠ 0 :=
    abs_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hx)
  field_simp

end OV.Orbital


end WeylSourcePart50

/-! Source section: `OV/ReverseRootDerivative.lean`. -/

/-! # Frechet derivative of Neretin's reverse interlacing map -/

@[expose] public section WeylSourcePart51

open Finset Matrix Polynomial

namespace OV.Orbital

noncomputable def reverseRootDerivative {N : ℕ} (x : Tuple N) (y : Fin (N + 1) → ℝ) :
    (Fin (N + 1) → ℝ) →L[ℝ] (Fin (N + 1) → ℝ) :=
  (Matrix.toLin' (reverseRootJacobianMatrix x.x y)).toContinuousLinearMap

theorem hasFDerivAt_reverseRootMap {N : ℕ} (x : Tuple N) (y : Fin (N + 1) → ℝ) :
    HasFDerivAt (reverseRootMap x) (reverseRootDerivative x y) y := by
  classical
  let dp (i : Fin N) : (Fin (N + 1) → ℝ) →L[ℝ] ℝ :=
    ∑ j : Fin (N + 1), (∏ k ∈ univ.erase j, (x.x i - y k)) •
      (-ContinuousLinearMap.proj (R := ℝ) j)
  have hp (i : Fin N) : HasFDerivAt
      (fun u : Fin (N + 1) → ℝ => ∏ j, (x.x i - u j)) (dp i) y :=
    HasFDerivAt.finsetProd (fun j _ => (hasFDerivAt_apply j y).const_sub (x.x i))
  let ds : (Fin (N + 1) → ℝ) →L[ℝ] ℝ := ∑ j, ContinuousLinearMap.proj (R := ℝ) j
  have hj (j : Fin (N + 1)) : HasFDerivAt
      (fun u : Fin (N + 1) → ℝ => u j) (ContinuousLinearMap.proj (R := ℝ) j) y := hasFDerivAt_apply j y
  have hs : HasFDerivAt (fun u : Fin (N + 1) → ℝ => (∑ j, u j) - ∑ i, x.x i) ds y := by
    simpa only [Finset.sum_apply] using
      (HasFDerivAt.sum (u := univ) (fun j _ => hj j)).sub_const (∑ i, x.x i)
  let dg : Fin (N + 1) → (Fin (N + 1) → ℝ) →L[ℝ] ℝ :=
    Fin.lastCases ds (fun i => (∏ k ∈ univ.erase i, (x.x i - x.x k))⁻¹ • (-dp i))
  have hg : HasFDerivAt (reverseRootMap x) (ContinuousLinearMap.pi dg) y := by
    apply hasFDerivAt_pi.mpr
    intro i
    induction i using Fin.lastCases with
    | last => simpa only [reverseRootMap, Fin.snoc_last, dg, Fin.lastCases_last] using hs
    | cast i =>
      have he := (hp i).neg.const_mul (∏ k ∈ univ.erase i, (x.x i - x.x k))⁻¹
      convert he using 1
      · funext u; simp [reverseRootMap, div_eq_mul_inv, mul_comm]
      · simp [dg]
  apply hg.congr_fderiv
  apply ContinuousLinearMap.coe_injective
  apply LinearMap.toMatrix'.injective
  ext i j
  rw [LinearMap.toMatrix'_apply]
  induction i using Fin.lastCases <;>
    simp [reverseRootDerivative, Matrix.toLin'_apply, reverseRootJacobianMatrix,
      coordinateDeletePolynomial, Polynomial.eval_prod, dg, ds, dp,
      Matrix.mulVec, dotProduct, Pi.single_apply]

theorem abs_det_reverseRootDerivative {N : ℕ} (x : Tuple N) (hx : StrictAnti x.x)
    (y : Fin (N + 1) → ℝ) (hy : y ∈ UpperGapCoordinates x) :
    |(reverseRootDerivative x y).det| = |(Matrix.vandermonde y).det| / |(Matrix.vandermonde x.x).det| := by
  unfold reverseRootDerivative
  rw [LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin']
  exact abs_det_reverseRootJacobianMatrix x.x hx.injective y
    (Fin.strictAnti_iff_succ_lt.mpr (fun i => (hy i).2.trans (hy i).1)).injective

end OV.Orbital


end WeylSourcePart51

/-! Source section: `OV/WeylReverseChart.lean`. -/

/-! # Reverse interlacing coordinates for the one-step Weyl integral -/

@[expose] public section WeylSourcePart52

open Matrix MeasureTheory Set Finset
open scoped ENNReal

namespace OV.Orbital

def HuaDomain (N : ℕ) : Set (Fin (N + 1) → ℝ) := {r | ∀ i : Fin N, 0 < r i.castSucc}

theorem isOpen_upperGapCoordinates {N : ℕ} (x : Tuple N) : IsOpen (UpperGapCoordinates x) := by
  simp only [UpperGapCoordinates, ofPred_forall, ofPred_and]
  exact isOpen_iInter_of_finite (fun i =>
    (isOpen_lt continuous_const (continuous_apply i.castSucc)).inter
      (isOpen_lt (continuous_apply i.succ) continuous_const))

theorem lintegral_reverseRootMap {N : ℕ} (x : Tuple N) (hx : StrictAnti x.x)
    (g : (Fin (N + 1) → ℝ) → ℝ≥0∞) :
    ∫⁻ r in HuaDomain N, g r = ∫⁻ y in UpperGapCoordinates x,
      ENNReal.ofReal (|(Matrix.vandermonde y).det| / |(Matrix.vandermonde x.x).det|) * g (reverseRootMap x y) := by
  have he := lintegral_image_eq_lintegral_abs_det_fderiv_mul
    (μ := (volume : Measure (Fin (N + 1) → ℝ))) (isOpen_upperGapCoordinates x).measurableSet
    (fun y _ => (hasFDerivAt_reverseRootMap x y).hasFDerivWithinAt) (reverseRootMap_injOn x hx) g
  rw [reverseRootMap_image x hx] at he
  rw [show HuaDomain N = {r | ∀ i : Fin N, 0 < r i.castSucc} from rfl]
  rw [he]
  apply setLIntegral_congr_fun (isOpen_upperGapCoordinates x).measurableSet
  intro y hy
  dsimp only
  rw [abs_det_reverseRootDerivative x hx y hy]

end OV.Orbital

namespace OV.MatrixModel

open OV.Orbital

noncomputable def radialBorder {N : ℕ} (x : Tuple N) (r : Fin N → ℝ) (t : ℝ) : Hermitian (N + 1) :=
  borderHermitian (diagonal x) (fun i => (Real.sqrt (r i) : ℂ)) t

theorem continuous_radialBorder (N : ℕ) (x : Tuple N) :
    Continuous (fun p : (Fin N → ℝ) × ℝ => radialBorder x p.1 p.2) := by
  have hv : Continuous (fun p : (Fin N → ℝ) × ℝ => fun i => (Real.sqrt (p.1 i) : ℂ)) := by
    apply continuous_pi
    intro i
    exact Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp ((continuous_apply i).comp continuous_fst))
  exact (continuous_borderHermitian N).comp (continuous_const.prodMk (hv.prodMk continuous_snd))

theorem eigenvalues_border_radial {N : ℕ} (x : Tuple N) (v : Fin N → ℂ) (t : ℝ) :
    eigenvalues (borderHermitian (diagonal x) v t) = eigenvalues (radialBorder x (fun i => ‖v i‖^2) t) := by
  apply eigenvalues_eq_of_charpoly_eq
  rw [charpoly_border_diagonal, radialBorder, charpoly_border_diagonal]
  congr 2
  funext i
  rw [Complex.normSq_ofReal, ← sq, Real.sq_sqrt (sq_nonneg _), Complex.normSq_eq_norm_sq]

theorem radialBorder_reverseRootMap {N : ℕ} (x : Tuple N) (hx : StrictAnti x.x)
    (y : Fin (N + 1) → ℝ) (hy : y ∈ UpperGapCoordinates x) :
    (eigenvalues (radialBorder x (fun i => reverseRootMap x y i.castSucc)
      (reverseRootMap x y (Fin.last N)))).x = y := by
  have hr := reverseRootMap_positive_residues x hx y hy
  have hs (i : Fin N) : Complex.normSq ((Real.sqrt (reverseRootMap x y i.castSucc) : ℝ) : ℂ) =
      reverseRootMap x y i.castSucc := by
    rw [Complex.normSq_ofReal, ← sq, Real.sq_sqrt (hr i).le]
  have hn (i : Fin N) : ((Real.sqrt (reverseRootMap x y i.castSucc) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (hr i)).ne'
  have he := eigenvalues_border_diagonal x hx _ hn (reverseRootMap x y (Fin.last N))
  change (eigenvalues (radialBorder x _ _)) = _ at he
  have hf : (fun i : Fin N => Complex.normSq ((Real.sqrt (reverseRootMap x y i.castSucc) : ℝ) : ℂ)) =
      fun i => reverseRootMap x y i.castSucc := funext hs
  simp only [hf] at he
  exact (congrArg Tuple.x he).trans (borderedRoots_reverseRootMap x hx y hy)

end OV.MatrixModel


end WeylSourcePart52

/-! Source section: `OV/WeylBorderIntegral.lean`. -/

/-! # One-step spectral integral of a Hermitian border -/

@[expose] public section WeylSourcePart53

set_option maxHeartbeats 200000


open Matrix MeasureTheory Set Finset
open scoped ENNReal

namespace OV.MatrixModel

open OV.Orbital

noncomputable def snocMeasurableEquiv (N : ℕ) : ((Fin N → ℝ) × ℝ) ≃ᵐ (Fin (N + 1) → ℝ) :=
  (MeasurableEquiv.prodComm : ((Fin N → ℝ) × ℝ) ≃ᵐ ℝ × (Fin N → ℝ)).trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) => ℝ) (Fin.last N)).symm

theorem snocMeasurableEquiv_apply (N : ℕ) (p : (Fin N → ℝ) × ℝ) :
    snocMeasurableEquiv N p = Fin.snoc p.1 p.2 := by
  funext j
  induction j using Fin.lastCases <;> simp [snocMeasurableEquiv, MeasurableEquiv.piFinSuccAbove] <;> rfl

theorem snocMeasurableEquiv_volume (N : ℕ) : MeasurePreserving (snocMeasurableEquiv N)
    ((volume : Measure (Fin N → ℝ)).prod (volume : Measure ℝ)) volume :=
  ((volume_preserving_piFinSuccAbove (fun _ : Fin (N + 1) => ℝ) (Fin.last N)).symm).comp
    (Measure.measurePreserving_swap)

theorem lintegral_snoc_positive (N : ℕ) (g : (Fin (N + 1) → ℝ) → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ r in HuaDomain N, g r = ∫⁻ v in {v : Fin N → ℝ | ∀ i, 0 < v i}, ∫⁻ t : ℝ, g (Fin.snoc v t) := by
  have hs : MeasurableSet (HuaDomain N) := by
    simp only [HuaDomain, ofPred_forall]
    exact MeasurableSet.iInter (fun i => measurableSet_lt measurable_const (measurable_pi_apply i.castSucc))
  have he := (snocMeasurableEquiv_volume N).lintegral_comp_emb
    (snocMeasurableEquiv N).measurableEmbedding ((HuaDomain N).indicator g)
  rw [lintegral_indicator hs] at he
  rw [← he]
  have hp : MeasurableSet {v : Fin N → ℝ | ∀ i, 0 < v i} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter (fun i => measurableSet_lt measurable_const (measurable_pi_apply i))
  have hf : (fun p : (Fin N → ℝ) × ℝ => (HuaDomain N).indicator g (snocMeasurableEquiv N p)) =
      ({v : Fin N → ℝ | ∀ i, 0 < v i} ×ˢ Set.univ).indicator (fun p => g (Fin.snoc p.1 p.2)) := by
    funext p
    rw [snocMeasurableEquiv_apply]
    by_cases h : ∀ i, 0 < p.1 i <;> simp [Set.indicator, HuaDomain, h]
  have hsnoc : Measurable (fun p : (Fin N → ℝ) × ℝ => (Fin.snoc p.1 p.2 : Fin (N + 1) → ℝ)) := by
    apply Measurable.of_eval
    intro j
    induction j using Fin.lastCases <;> simp only [Fin.snoc_castSucc, Fin.snoc_last] <;> fun_prop
  rw [hf, lintegral_indicator (hp.prod MeasurableSet.univ), setLIntegral_prod]
  · simp only [Measure.restrict_univ]
  · exact (hg.comp hsnoc).aemeasurable

theorem lintegral_snoc_pullback (N : ℕ) (g : ((Fin N → ℝ) × ℝ) → ℝ≥0∞)
    (hg : Measurable g) :
    ∫⁻ r in HuaDomain N, g ((fun i => r i.castSucc), r (Fin.last N)) =
      ∫⁻ r in {r : Fin N → ℝ | ∀ i, 0 < r i}, ∫⁻ t : ℝ, g (r,t) := by
  have hp : Measurable (fun r : Fin (N + 1) → ℝ =>
      ((fun i : Fin N => r i.castSucc), r (Fin.last N))) :=
    (Measurable.of_eval (fun i : Fin N => measurable_pi_apply i.castSucc)).prodMk
      (measurable_pi_apply (Fin.last N))
  rw [lintegral_snoc_positive N (fun r => g ((fun i => r i.castSucc), r (Fin.last N))) (hg.comp hp)]
  apply setLIntegral_congr_fun (by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter (fun i => measurableSet_lt measurable_const (measurable_pi_apply i)))
  intro r _
  apply lintegral_congr
  intro t
  have he : (fun i : Fin N => (Fin.snoc r t : Fin (N + 1) → ℝ) i.castSucc) = r := by
    funext i
    simp only [Fin.snoc_castSucc]
  rw [he, Fin.snoc_last]

theorem lintegral_radialBorder_coordinates {N : ℕ} (x : Tuple N)
    (f : (Fin (N + 1) → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ r in HuaDomain N,
      f (eigenvalues (radialBorder x (fun i => r i.castSucc) (r (Fin.last N)))).x =
    ∫⁻ r in {r : Fin N → ℝ | ∀ i, 0 < r i}, ∫⁻ t : ℝ,
      f (eigenvalues (radialBorder x r t)).x := by
  exact lintegral_snoc_pullback N _
    (hf.comp (Tuple.measurable_x.comp ((measurable_eigenvalues (N + 1)).comp
      (continuous_radialBorder N x).measurable)))

theorem lintegral_border_diagonal_radial {N : ℕ} (x : Tuple N)
    (f : (Fin (N + 1) → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ v : Fin N → ℂ, ∫⁻ t : ℝ, f (eigenvalues (borderHermitian (diagonal x) v t)).x =
      (ENNReal.ofReal Real.pi)^N * ∫⁻ r in HuaDomain N,
        f (eigenvalues (radialBorder x (fun i => r i.castSucc) (r (Fin.last N)))).x := by
  have hg : Measurable (fun p : (Fin N → ℝ) × ℝ => f (eigenvalues (radialBorder x p.1 p.2)).x) :=
    hf.comp (Tuple.measurable_x.comp ((measurable_eigenvalues (N + 1)).comp (continuous_radialBorder N x).measurable))
  have hG : Measurable (fun r : Fin N → ℝ => ∫⁻ t : ℝ, f (eigenvalues (radialBorder x r t)).x) := hg.lintegral_prod_right
  calc
    _ = ∫⁻ v : Fin N → ℂ, ∫⁻ t : ℝ, f (eigenvalues (radialBorder x (fun i => ‖v i‖^2) t)).x := by
      apply lintegral_congr
      intro v
      apply lintegral_congr
      intro t
      rw [eigenvalues_border_radial]
    _ = ∫⁻ r, (∫⁻ t : ℝ, f (eigenvalues (radialBorder x r t)).x)
        ∂(volume : Measure (Fin N → ℂ)).map (fun v : Fin N → ℂ => fun i => ‖v i‖^2) :=
      (lintegral_map hG (by fun_prop)).symm
    _ = (ENNReal.ofReal Real.pi)^N *
        ∫⁻ r in {r : Fin N → ℝ | ∀ i, 0 < r i}, ∫⁻ t : ℝ,
          f (eigenvalues (radialBorder x r t)).x := by
      rw [complex_squaredRadii_volume_explicit, lintegral_smul_measure, smul_eq_mul]
    _ = _ := by rw [lintegral_radialBorder_coordinates x f hf]

/-- The exact one-step Weyl integral at a fixed simple lower spectrum. -/
theorem lintegral_border_diagonal {N : ℕ} (x : Tuple N) (hx : StrictAnti x.x)
    (f : (Fin (N + 1) → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ v : Fin N → ℂ, ∫⁻ t : ℝ, f (eigenvalues (borderHermitian (diagonal x) v t)).x =
      (ENNReal.ofReal Real.pi)^N * ∫⁻ y in UpperGapCoordinates x,
        ENNReal.ofReal (|(Matrix.vandermonde y).det| / |(Matrix.vandermonde x.x).det|) * f y := by
  rw [lintegral_border_diagonal_radial x f hf, lintegral_reverseRootMap x hx]
  congr 1
  apply setLIntegral_congr_fun (isOpen_upperGapCoordinates x).measurableSet
  intro y hy
  dsimp only
  rw [radialBorder_reverseRootMap x hx y hy]

end OV.MatrixModel


end WeylSourcePart53

/-! Source section: `OV/UnitaryExtension.lean`. -/

/-! # Embedding U(N) into U(N+1) by a fixed final coordinate -/

@[expose] public section WeylSourcePart54

open Matrix MeasureTheory

namespace OV.MatrixModel

def reindexComplexStarAlgEquiv {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (e : m ≃ n) :
    Matrix m m ℂ ≃⋆ₐ[ℂ] Matrix n n ℂ :=
  StarAlgEquiv.ofAlgEquiv (Matrix.reindexAlgEquiv ℂ ℂ e)
    (fun A => (Matrix.conjTranspose_reindex e e A).symm)

@[simp] theorem reindexComplexStarAlgEquiv_apply {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (e : m ≃ n) (A : Matrix m m ℂ) :
    reindexComplexStarAlgEquiv e A = Matrix.reindex e e A := rfl

def blockUnitary {N : ℕ} (U : UnitaryMatrix N) :
    unitary (Matrix (Fin N ⊕ Fin 1) (Fin N ⊕ Fin 1) ℂ) :=
  ⟨Matrix.fromBlocks (U : Matrix (Fin N) (Fin N) ℂ) 0 0 (1 : Matrix (Fin 1) (Fin 1) ℂ), by
    apply Matrix.mem_unitaryGroup_iff'.mpr
    change (Matrix.fromBlocks (U : Matrix (Fin N) (Fin N) ℂ) 0 0 (1 : Matrix (Fin 1) (Fin 1) ℂ))ᴴ *
      Matrix.fromBlocks (U : Matrix (Fin N) (Fin N) ℂ) 0 0 (1 : Matrix (Fin 1) (Fin 1) ℂ) = 1
    rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
    have hU : star (U : Matrix (Fin N) (Fin N) ℂ) * (U : Matrix (Fin N) (Fin N) ℂ) = 1 :=
      Unitary.coe_star_mul_self U
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_zero, Matrix.conjTranspose_one,
      Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero, Matrix.one_mul, Matrix.fromBlocks_one] using
      congrArg (fun M : Matrix (Fin N) (Fin N) ℂ => Matrix.fromBlocks M 0 0 (1 : Matrix (Fin 1) (Fin 1) ℂ)) hU⟩

def extendUnitary {N : ℕ} (U : UnitaryMatrix N) : UnitaryMatrix (N + 1) :=
  let e := reindexComplexStarAlgEquiv (finSumFinEquiv : Fin N ⊕ Fin 1 ≃ Fin (N + 1))
  ⟨e (blockUnitary U).val, Unitary.map_mem e (blockUnitary U).property⟩

@[simp] theorem extendUnitary_castSucc {N : ℕ} (U : UnitaryMatrix N) (i j : Fin N) :
    (extendUnitary U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) i.castSucc j.castSucc =
      (U : Matrix (Fin N) (Fin N) ℂ) i j := by
  simp [extendUnitary, blockUnitary, Matrix.reindex_apply,
    finSumFinEquiv_symm_apply_castSucc]

@[simp] theorem extendUnitary_castSucc_last {N : ℕ} (U : UnitaryMatrix N) (i : Fin N) :
    (extendUnitary U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) i.castSucc (Fin.last N) = 0 := by
  simp [extendUnitary, blockUnitary, Matrix.reindex_apply,
    finSumFinEquiv_symm_apply_castSucc, finSumFinEquiv_symm_last]

@[simp] theorem extendUnitary_last_castSucc {N : ℕ} (U : UnitaryMatrix N) (i : Fin N) :
    (extendUnitary U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (Fin.last N) i.castSucc = 0 := by
  simp [extendUnitary, blockUnitary, Matrix.reindex_apply,
    finSumFinEquiv_symm_apply_castSucc, finSumFinEquiv_symm_last]

@[simp] theorem extendUnitary_last_last {N : ℕ} (U : UnitaryMatrix N) :
    (extendUnitary U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (Fin.last N) (Fin.last N) = 1 := by
  simp [extendUnitary, blockUnitary, Matrix.reindex_apply, finSumFinEquiv_symm_last]

theorem restrict_conjugate_extend {N : ℕ} (U : UnitaryMatrix N) (A : Hermitian (N + 1)) :
    restrict (Nat.le_succ N) (conjugate (extendUnitary U) A) =
      conjugate U (restrict (Nat.le_succ N) A) := by
  apply Subtype.ext
  ext i j
  change ((extendUnitary U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) * A.val *
      star (extendUnitary U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)) i.castSucc j.castSucc =
    ((U : Matrix (Fin N) (Fin N) ℂ) * (restrict (Nat.le_succ N) A).val *
      star (U : Matrix (Fin N) (Fin N) ℂ)) i j
  simp only [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_castSucc,
    extendUnitary_castSucc, extendUnitary_castSucc_last, zero_mul, mul_zero,
    star_zero, add_zero]
  rfl

end OV.MatrixModel


end WeylSourcePart54

/-! Source section: `OV/WeylBorderConjugation.lean`. -/

/-! # Diagonalizing the lower block in a spectral border integral -/

@[expose] public section WeylSourcePart55

open Matrix MeasureTheory Set Finset
open scoped ENNReal

namespace OV.MatrixModel

theorem conjugate_border {N : ℕ} (U : UnitaryMatrix N) (A : Hermitian N)
    (v : Fin N → ℂ) (t : ℝ) :
    conjugate (extendUnitary U) (borderHermitian A v t) =
      borderHermitian (conjugate U A) ((U : Matrix (Fin N) (Fin N) ℂ) *ᵥ v) t := by
  apply Subtype.ext
  ext i j
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => simp [conjugate, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_castSucc]
    | cast j =>
      simp [conjugate, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_castSucc,
        Matrix.mulVec, dotProduct, star_sum, star_mul, mul_comm]
  | cast i =>
    induction j using Fin.lastCases with
    | last => simp [conjugate, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_castSucc, Matrix.mulVec, dotProduct]
    | cast j => simp [conjugate, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_castSucc]

theorem lintegral_border_conjugate {N : ℕ} (U : UnitaryMatrix N) (A : Hermitian N)
    (f : (Fin (N + 1) → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ v : Fin N → ℂ, ∫⁻ t : ℝ, f (eigenvalues (borderHermitian (conjugate U A) v t)).x =
      ∫⁻ v : Fin N → ℂ, ∫⁻ t : ℝ, f (eigenvalues (borderHermitian A v t)).x := by
  have hm : Measurable (fun p : (Fin N → ℂ) × ℝ =>
      f (eigenvalues (borderHermitian (conjugate U A) p.1 p.2)).x) := by
    apply hf.comp
    apply Tuple.measurable_x.comp
    apply (measurable_eigenvalues (N + 1)).comp
    exact (continuous_borderHermitian N).measurable.comp (measurable_const.prodMk measurable_id)
  have hG : Measurable (fun v : Fin N → ℂ => ∫⁻ t : ℝ,
      f (eigenvalues (borderHermitian (conjugate U A) v t)).x) := hm.lintegral_prod_right
  have he := lintegral_map (μ := (volume : Measure (Fin N → ℂ))) hG
    (by fun_prop : Measurable (fun v : Fin N → ℂ => (U : Matrix (Fin N) (Fin N) ℂ) *ᵥ v))
  rw [complexVectorVolume_unitary] at he
  rw [he]
  apply lintegral_congr
  intro v
  apply lintegral_congr
  intro t
  rw [← conjugate_border, eigenvalues_conjugate]

theorem lintegral_border_eq_diagonal {N : ℕ} (A : Hermitian N)
    (f : (Fin (N + 1) → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ v : Fin N → ℂ, ∫⁻ t : ℝ, f (eigenvalues (borderHermitian A v t)).x =
      ∫⁻ v : Fin N → ℂ, ∫⁻ t : ℝ, f (eigenvalues (borderHermitian (diagonal (eigenvalues A)) v t)).x := by
  obtain ⟨U, hU⟩ := (eigenvalues_eq_iff_conjugate (diagonal (eigenvalues A)) A).mp (eigenvalues_diagonal _)
  rw [← hU, lintegral_border_conjugate U _ f hf]
  simp only [eigenvalues_conjugate, eigenvalues_diagonal]

end OV.MatrixModel


end WeylSourcePart55
