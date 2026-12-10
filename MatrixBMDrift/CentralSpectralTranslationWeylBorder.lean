module

public import MatrixBMDrift.CentralSpectralTranslationWeylGaussian
public import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
public import Mathlib.Analysis.Polynomial.Order
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.RingTheory.Localization.FractionRing
























/-! Source section: `OV/HermitianBorder.lean`. -/

/-! # Adding a final row and column to a Hermitian matrix -/

@[expose] public section WeylSourcePart29

open Matrix MeasureTheory

namespace OV.MatrixModel

def borderHermitian {N : ℕ} (A : Hermitian N) (v : Fin N → ℂ) (t : ℝ) : Hermitian (N + 1) :=
  ⟨Matrix.of (fun i => Fin.lastCases (Fin.snoc (fun j => star (v j)) (t : ℂ))
    (fun i => Fin.snoc (fun j => A.val i j) (v i)) i), by
    apply Matrix.IsHermitian.ext
    intro i j
    induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
      simp [Matrix.of_apply, Fin.snoc_castSucc, Fin.snoc_last, A.property.apply]⟩

@[simp] theorem borderHermitian_castSucc_castSucc {N : ℕ} (A : Hermitian N) (v : Fin N → ℂ) (t : ℝ)
    (i j : Fin N) : (borderHermitian A v t).val i.castSucc j.castSucc = A.val i j := by simp [borderHermitian]

@[simp] theorem borderHermitian_castSucc_last {N : ℕ} (A : Hermitian N) (v : Fin N → ℂ) (t : ℝ)
    (i : Fin N) : (borderHermitian A v t).val i.castSucc (Fin.last N) = v i := by simp [borderHermitian]

@[simp] theorem borderHermitian_last_castSucc {N : ℕ} (A : Hermitian N) (v : Fin N → ℂ) (t : ℝ)
    (i : Fin N) : (borderHermitian A v t).val (Fin.last N) i.castSucc = star (v i) := by simp [borderHermitian]

@[simp] theorem borderHermitian_last_last {N : ℕ} (A : Hermitian N) (v : Fin N → ℂ) (t : ℝ) :
    (borderHermitian A v t).val (Fin.last N) (Fin.last N) = (t : ℂ) := by simp [borderHermitian]

def borderCoordinates (N : ℕ) (A : Hermitian (N + 1)) : Hermitian N × ((Fin N → ℂ) × ℝ) :=
  (restrict (Nat.le_succ N) A, (fun i => A.val i.castSucc (Fin.last N), (A.val (Fin.last N) (Fin.last N)).re))

@[simp] theorem borderCoordinates_borderHermitian {N : ℕ} (A : Hermitian N) (v : Fin N → ℂ) (t : ℝ) :
    borderCoordinates N (borderHermitian A v t) = (A, (v,t)) := by
  apply Prod.ext
  · apply Subtype.ext
    ext i j
    exact borderHermitian_castSucc_castSucc A v t i j
  · apply Prod.ext <;> simp [borderCoordinates]

@[simp] theorem borderHermitian_borderCoordinates {N : ℕ} (A : Hermitian (N + 1)) :
    borderHermitian (borderCoordinates N A).1 (borderCoordinates N A).2.1 (borderCoordinates N A).2.2 = A := by
  apply Subtype.ext
  ext i j
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => simpa [borderCoordinates] using hermitian_diagonal_real A (Fin.last N)
    | cast j => simpa [borderCoordinates] using A.property.apply (Fin.last N) j.castSucc
  | cast i =>
    induction j using Fin.lastCases <;> simp [borderCoordinates, restrict]
    rfl

theorem continuous_borderHermitian (N : ℕ) :
    Continuous (fun p : Hermitian N × ((Fin N → ℂ) × ℝ) => borderHermitian p.1 p.2.1 p.2.2) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  have hA : Continuous (fun p : Hermitian N × ((Fin N → ℂ) × ℝ) => p.1.val) :=
    continuous_subtype_val.comp continuous_fst
  have hEntry (k l : Fin N) : Continuous (fun p : Hermitian N × ((Fin N → ℂ) × ℝ) => p.1.val k l) :=
    (continuous_apply l).comp ((continuous_apply k).comp hA)
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp only [Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc,
      Fin.snoc_last, Fin.snoc_castSucc] <;> first | exact hEntry _ _ | fun_prop

theorem continuous_borderCoordinates (N : ℕ) : Continuous (borderCoordinates N) := by
  apply Continuous.prodMk
  · exact continuous_restrict (Nat.le_succ N)
  · apply Continuous.prodMk
    · apply continuous_pi
      intro i
      exact (continuous_apply (Fin.last N)).comp
        ((continuous_apply i.castSucc).comp continuous_subtype_val)
    · exact Complex.continuous_re.comp ((continuous_apply (Fin.last N)).comp
        ((continuous_apply (Fin.last N)).comp continuous_subtype_val))

def borderHomeomorph (N : ℕ) : Hermitian (N + 1) ≃ₜ Hermitian N × ((Fin N → ℂ) × ℝ) where
  toFun := borderCoordinates N
  invFun p := borderHermitian p.1 p.2.1 p.2.2
  left_inv := borderHermitian_borderCoordinates
  right_inv p := borderCoordinates_borderHermitian p.1 p.2.1 p.2.2
  continuous_toFun := continuous_borderCoordinates N
  continuous_invFun := continuous_borderHermitian N

theorem hermitianEnergy_border {N : ℕ} (A : Hermitian N) (v : Fin N → ℂ) (t : ℝ) :
    hermitianEnergy (borderHermitian A v t) = hermitianEnergy A + 2 * (∑ i, ‖v i‖^2) + t^2 := by
  rw [hermitianEnergy_eq_sum, Fin.sum_univ_castSucc]
  simp only [Fin.sum_univ_castSucc, borderHermitian_castSucc_castSucc, borderHermitian_castSucc_last,
    borderHermitian_last_castSucc, borderHermitian_last_last, Finset.sum_add_distrib]
  have hs (i : Fin N) : Complex.normSq (star (v i)) = Complex.normSq (v i) := Complex.normSq_conj _
  simp only [hs]
  rw [← hermitianEnergy_eq_sum A]
  simp only [Complex.normSq_eq_norm_sq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  ring

end OV.MatrixModel


end WeylSourcePart29

/-! Source section: `OV/HermitianBorderVolume.lean`. -/

/-! # Entry Lebesgue measure splits exactly under a Hermitian border -/

@[expose] public section WeylSourcePart30

open Matrix MeasureTheory Set
open scoped ENNReal

namespace OV.MatrixModel

def strictUpperSuccIndex {N : ℕ} : StrictUpperIndex N ⊕ Fin N → StrictUpperIndex (N + 1)
  | .inl p => ⟨(p.val.1.castSucc,p.val.2.castSucc), p.property⟩
  | .inr i => ⟨(i.castSucc,Fin.last N), i.isLt⟩

theorem strictUpperSuccIndex_bijective (N : ℕ) : Function.Bijective (@strictUpperSuccIndex N) := by
  constructor
  · intro p q he
    cases p with
    | inl p =>
      cases q with
      | inl q =>
        apply congrArg Sum.inl
        apply Subtype.ext
        have hh := congrArg Subtype.val he
        exact Prod.ext (Fin.castSucc_injective N (congrArg Prod.fst hh))
          (Fin.castSucc_injective N (congrArg Prod.snd hh))
      | inr j =>
        have hh := congrArg (fun p : StrictUpperIndex (N + 1) => p.val.2.val) he
        dsimp [strictUpperSuccIndex] at hh
        have := p.val.2.isLt
        omega
    | inr i =>
      cases q with
      | inl q =>
        have hh := congrArg (fun p : StrictUpperIndex (N + 1) => p.val.2.val) he
        dsimp [strictUpperSuccIndex] at hh
        have := q.val.2.isLt
        omega
      | inr j =>
        exact congrArg Sum.inr (Fin.castSucc_injective N (congrArg (fun p => p.val.1) he))
  · rintro ⟨⟨i,j⟩,hij⟩
    induction j using Fin.lastCases with
    | last =>
      induction i using Fin.lastCases with
      | last => exact (lt_irrefl _ hij).elim
      | cast i => exact ⟨.inr i, rfl⟩
    | cast j =>
      induction i using Fin.lastCases with
      | last => have := j.isLt; simp only [Fin.lt_def, Fin.val_last, Fin.val_castSucc] at hij; omega
      | cast i => exact ⟨.inl ⟨(i,j),hij⟩, rfl⟩

noncomputable def strictUpperSuccEquiv (N : ℕ) : StrictUpperIndex N ⊕ Fin N ≃ StrictUpperIndex (N + 1) :=
  Equiv.ofBijective strictUpperSuccIndex (strictUpperSuccIndex_bijective N)

noncomputable def splitUpperEquiv (N : ℕ) : (StrictUpperIndex (N + 1) → ℂ) ≃ᵐ
    (StrictUpperIndex N → ℂ) × (Fin N → ℂ) :=
  ((MeasurableEquiv.piCongrLeft (fun _ : StrictUpperIndex (N + 1) => ℂ) (strictUpperSuccEquiv N)).symm).trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : StrictUpperIndex N ⊕ Fin N => ℂ))

theorem splitUpperEquiv_apply (N : ℕ) (z : StrictUpperIndex (N + 1) → ℂ) :
    splitUpperEquiv N z = ((fun p => z ⟨(p.val.1.castSucc,p.val.2.castSucc), p.property⟩),
      fun i => z ⟨(i.castSucc,Fin.last N),i.isLt⟩) := rfl

theorem splitUpperEquiv_volume (N : ℕ) : MeasurePreserving (splitUpperEquiv N)
    (volume : Measure (StrictUpperIndex (N + 1) → ℂ))
    ((volume : Measure (StrictUpperIndex N → ℂ)).prod (volume : Measure (Fin N → ℂ))) := by
  exact (volume_measurePreserving_sumPiEquivProdPi (fun _ : StrictUpperIndex N ⊕ Fin N => ℂ)).comp
    ((volume_measurePreserving_piCongrLeft (fun _ : StrictUpperIndex (N + 1) => ℂ)
      (strictUpperSuccEquiv N)).symm)

/-- A cyclic rearrangement of four independent measure blocks. -/
theorem measurePreserving_cycleFour {A B C D : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
    (μ : Measure A) (ν : Measure B) (ρ : Measure C) (τ : Measure D)
    [SFinite μ] [SFinite ν] [SFinite ρ] [SFinite τ] :
    MeasurePreserving (fun p : (A × B) × (C × D) => ((p.1.2,p.2.1),(p.2.2,p.1.1)))
      ((μ.prod ν).prod (ρ.prod τ)) ((ν.prod ρ).prod (τ.prod μ)) := by
  have h1 := measurePreserving_prodAssoc μ ν (ρ.prod τ)
  have h2 := Measure.measurePreserving_swap (μ := μ) (ν := ν.prod (ρ.prod τ))
  have h3 := (measurePreserving_prodAssoc ν ρ τ).symm.prod (MeasurePreserving.id μ)
  have h4 := measurePreserving_prodAssoc (ν.prod ρ) τ μ
  exact h4.comp (h3.comp (h2.comp h1))

noncomputable def splitEntryBorder (N : ℕ) (c : HermitianEntryCoordinates (N + 1)) :
    HermitianEntryCoordinates N × ((Fin N → ℂ) × ℝ) :=
  ((fun i => c.1 i.castSucc, (splitUpperEquiv N c.2).1),
    ((splitUpperEquiv N c.2).2, c.1 (Fin.last N)))

theorem splitEntryBorder_volume (N : ℕ) : MeasurePreserving (splitEntryBorder N)
    (hermitianEntryVolume (N + 1))
    ((hermitianEntryVolume N).prod ((volume : Measure (Fin N → ℂ)).prod (volume : Measure ℝ))) := by
  have h1 := (volume_preserving_piFinSuccAbove (fun _ : Fin (N + 1) => ℝ) (Fin.last N)).prod
    (splitUpperEquiv_volume N)
  have h2 := measurePreserving_cycleFour (volume : Measure ℝ) (volume : Measure (Fin N → ℝ))
    (volume : Measure (StrictUpperIndex N → ℂ)) (volume : Measure (Fin N → ℂ))
  have he : splitEntryBorder N =
      (fun p : (ℝ × (Fin N → ℝ)) × ((StrictUpperIndex N → ℂ) × (Fin N → ℂ)) =>
        ((p.1.2,p.2.1),(p.2.2,p.1.1))) ∘
          Prod.map (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) => ℝ) (Fin.last N)) (splitUpperEquiv N) := by
    funext c
    apply Prod.ext
    · apply Prod.ext
      · funext i; simp [splitEntryBorder, Prod.map, MeasurableEquiv.piFinSuccAbove, Fin.init]
      · rfl
    · rfl
  rw [he]
  exact h2.comp h1

/-- Independent-entry Lebesgue measure has no extra border Jacobian. -/
theorem hermitianLebesgue_borderCoordinates (N : ℕ) :
    (hermitianLebesgue (N + 1)).map (borderCoordinates N) =
      (hermitianLebesgue N).prod ((volume : Measure (Fin N → ℂ)).prod (volume : Measure ℝ)) := by
  rw [hermitianLebesgue, Measure.map_map (continuous_borderCoordinates N).measurable
    (continuous_fromEntryCoordinates (N + 1)).measurable]
  have he : borderCoordinates N ∘ fromEntryCoordinates =
      (fun p : HermitianEntryCoordinates N × ((Fin N → ℂ) × ℝ) => (fromEntryCoordinates p.1,p.2)) ∘
        splitEntryBorder N := by
    funext c
    apply Prod.ext
    · apply (entryCoordinatesHomeomorph N).injective
      change entryCoordinates (restrict (Nat.le_succ N) (fromEntryCoordinates c)) =
        entryCoordinates (fromEntryCoordinates (splitEntryBorder N c).1)
      rw [entryCoordinates_fromEntryCoordinates]
      apply Prod.ext
      · funext i
        change ((fromEntryCoordinates c).val i.castSucc i.castSucc).re = c.1 i.castSucc
        simp
      · funext p
        change (fromEntryCoordinates c).val p.val.1.castSucc p.val.2.castSucc =
          c.2 ⟨(p.val.1.castSucc,p.val.2.castSucc),p.property⟩
        exact fromEntryCoordinates_upper c ⟨(p.val.1.castSucc,p.val.2.castSucc),p.property⟩
    · apply Prod.ext
      · funext i
        change (fromEntryCoordinates c).val i.castSucc (Fin.last N) = c.2 ⟨(i.castSucc,Fin.last N),i.isLt⟩
        exact fromEntryCoordinates_upper c ⟨(i.castSucc,Fin.last N),i.isLt⟩
      · change ((fromEntryCoordinates c).val (Fin.last N) (Fin.last N)).re = c.1 (Fin.last N)
        simp
  have hm : Measurable (fun p : HermitianEntryCoordinates N × ((Fin N → ℂ) × ℝ) =>
      (fromEntryCoordinates p.1,p.2)) :=
    ((continuous_fromEntryCoordinates N).measurable.comp measurable_fst).prodMk measurable_snd
  rw [he, ← Measure.map_map hm (splitEntryBorder_volume N).measurable,
    (splitEntryBorder_volume N).map_eq]
  have hp := Measure.map_prod_map (hermitianEntryVolume N)
    ((volume : Measure (Fin N → ℂ)).prod (volume : Measure ℝ))
    (continuous_fromEntryCoordinates N).measurable measurable_id
  rw [Measure.map_id] at hp
  change _ = ((hermitianEntryVolume N).map fromEntryCoordinates).prod _
  have hf : (fun p : HermitianEntryCoordinates N × ((Fin N → ℂ) × ℝ) => (fromEntryCoordinates p.1,p.2)) =
      Prod.map (@fromEntryCoordinates N) (id : ((Fin N → ℂ) × ℝ) → _) := by funext p; rfl
  exact (congrArg (fun f => Measure.map f ((hermitianEntryVolume N).prod
    ((volume : Measure (Fin N → ℂ)).prod (volume : Measure ℝ)))) hf).trans hp.symm

/-- Fubini in the exact entry normalization, for arbitrary nonnegative Borel
functions, rather than only invariant or spectral functions. -/
theorem lintegral_hermitianLebesgue_border (N : ℕ) (f : Hermitian (N + 1) → ℝ≥0∞)
    (hf : Measurable f) :
    ∫⁻ A, f A ∂hermitianLebesgue (N + 1) =
      ∫⁻ A, (∫⁻ v : Fin N → ℂ, ∫⁻ t : ℝ, f (borderHermitian A v t)) ∂hermitianLebesgue N := by
  have hm : Measurable (fun p : Hermitian N × ((Fin N → ℂ) × ℝ) => f (borderHermitian p.1 p.2.1 p.2.2)) :=
    hf.comp (continuous_borderHermitian N).measurable
  have he : (∫⁻ p, f (borderHermitian p.1 p.2.1 p.2.2)
      ∂(hermitianLebesgue (N + 1)).map (borderCoordinates N)) =
      ∫⁻ A, f A ∂hermitianLebesgue (N + 1) := by
    rw [lintegral_map hm (continuous_borderCoordinates N).measurable]
    apply lintegral_congr
    intro A
    rw [borderHermitian_borderCoordinates]
  calc
    _ = _ := he.symm
    _ = ∫⁻ A, (∫⁻ p : (Fin N → ℂ) × ℝ,
        f (borderHermitian A p.1 p.2) ∂(volume.prod volume)) ∂hermitianLebesgue N := by
      rw [hermitianLebesgue_borderCoordinates]
      exact lintegral_prod _ hm.aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro A
      have hA : Measurable (fun p : (Fin N → ℂ) × ℝ => f (borderHermitian A p.1 p.2)) :=
        hm.comp measurable_prodMk_left
      exact lintegral_prod _ hA.aemeasurable

end OV.MatrixModel


end WeylSourcePart30

/-! Source section: `OV/RadialSquare.lean`. -/

/-! # The radial substitution t=r^2/2, with its exact Jacobian -/

@[expose] public section WeylSourcePart31

open MeasureTheory Set
open scoped ENNReal

namespace OV.MatrixModel

theorem halfSquare_image_Ioi : (fun r : ℝ => r ^ 2 / 2) '' Ioi 0 = Ioi 0 := by
  ext t
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact div_pos (sq_pos_of_pos hr) (by norm_num)
  · intro ht
    change 0 < t at ht
    refine ⟨Real.sqrt (2 * t), Real.sqrt_pos.mpr (by positivity), ?_⟩
    change Real.sqrt (2 * t) ^ 2 / 2 = t
    rw [Real.sq_sqrt (by positivity)]
    ring

theorem lintegral_halfSquare (f : ℝ → ℝ≥0∞) :
    ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * f (r ^ 2 / 2) = ∫⁻ t in Ioi (0 : ℝ), f t := by
  have hd : ∀ r ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun u : ℝ => u ^ 2 / 2) r (Ioi 0) r := by
    intro r _
    convert (((hasDerivAt_id r).pow 2).div_const 2).hasDerivWithinAt using 1 <;> simp
  have hi : InjOn (fun r : ℝ => r ^ 2 / 2) (Ioi 0) := by
    intro r hr s hs he
    have hr0 : 0 < r := hr
    have hs0 : 0 < s := hs
    nlinarith
  have he := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hd hi f
  rw [halfSquare_image_Ioi] at he
  calc
    _ = ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal |r| * f (r ^ 2 / 2) := by
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro r hr
      change ENNReal.ofReal r * f (r ^ 2 / 2) = ENNReal.ofReal |r| * f (r ^ 2 / 2)
      rw [abs_of_pos hr]
    _ = _ := he.symm

end OV.MatrixModel


end WeylSourcePart31

/-! Source section: `OV/ComplexRadial.lean`. -/

/-! # Lebesgue measure under the complex radial square map -/

@[expose] public section WeylSourcePart32

open MeasureTheory Set
open scoped ENNReal

namespace OV.MatrixModel

theorem complex_halfSquare_lintegral {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z : ℂ, f (‖z‖ ^ 2 / 2) =
      ENNReal.ofReal (2 * Real.pi) * ∫⁻ t in Ioi (0 : ℝ), f t := by
  have hm : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal p.1 * f (p.1 ^ 2 / 2)) := by
    fun_prop
  calc
    _ = ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal p.1 * f (p.1 ^ 2 / 2) := by
      rw [← Complex.lintegral_comp_polarCoord_symm]
      apply setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
      intro p _
      change ENNReal.ofReal p.1 * f (‖Complex.polarCoord.symm p‖ ^ 2 / 2) = _
      rw [Complex.norm_polarCoord_symm, sq_abs]
    _ = ∫⁻ r in Ioi (0 : ℝ), ∫⁻ _θ in Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal r * f (r ^ 2 / 2) := setLIntegral_prod _ hm.aemeasurable
    _ = ENNReal.ofReal (2 * Real.pi) *
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * f (r ^ 2 / 2) := by
      simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo,
        sub_neg_eq_add, ← two_mul]
      rw [lintegral_mul_const]
      · exact mul_comm _ _
      · fun_prop
    _ = _ := by rw [lintegral_halfSquare]

end OV.MatrixModel


end WeylSourcePart32

/-! Source section: `OV/ComplexSquaredRadiusVolume.lean`. -/

/-! # Lebesgue measure of complex squared radii

Each complex coordinate contributes exactly pi, not 2*pi, when its squared
modulus (rather than half the squared modulus) is used as a border residue.
-/

@[expose] public section WeylSourcePart33

open Matrix MeasureTheory Set
open scoped ENNReal

namespace OV.MatrixModel

theorem square_image_Ioi : (fun r : ℝ => r^2) '' Ioi 0 = Ioi 0 := by
  ext t
  constructor
  · rintro ⟨r,hr,rfl⟩
    exact sq_pos_of_pos hr
  · intro ht
    exact ⟨Real.sqrt t, Real.sqrt_pos.mpr ht, Real.sq_sqrt ht.le⟩

theorem lintegral_square (f : ℝ → ℝ≥0∞) :
    ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (2*r) * f (r^2) = ∫⁻ t in Ioi (0 : ℝ), f t := by
  have hd : ∀ r ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun u : ℝ => u^2) (2*r) (Ioi 0) r := by
    intro r _
    convert ((hasDerivAt_id r).pow 2).hasDerivWithinAt using 1 <;> first | rfl | simp
  have hi : InjOn (fun r : ℝ => r^2) (Ioi 0) := by
    intro r hr s hs he
    have hr0 : 0 < r := hr
    have hs0 : 0 < s := hs
    nlinarith
  have he := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hd hi f
  rw [square_image_Ioi] at he
  calc
    _ = ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal |2*r| * f (r^2) := by
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro r hr
      dsimp only
      rw [abs_of_pos (mul_pos (by norm_num) hr)]
    _ = _ := he.symm

theorem complex_squaredRadius_lintegral {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z : ℂ, f (‖z‖^2) = ENNReal.ofReal Real.pi * ∫⁻ t in Ioi (0 : ℝ), f t := by
  have hm : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal p.1 * f (p.1^2)) := by fun_prop
  calc
    _ = ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal p.1 * f (p.1^2) := by
      rw [← Complex.lintegral_comp_polarCoord_symm]
      apply setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
      intro p _
      change ENNReal.ofReal p.1 * f (‖Complex.polarCoord.symm p‖^2) = _
      rw [Complex.norm_polarCoord_symm, sq_abs]
    _ = ∫⁻ r in Ioi (0 : ℝ), ∫⁻ _θ in Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal r * f (r^2) := setLIntegral_prod _ hm.aemeasurable
    _ = ENNReal.ofReal (2 * Real.pi) * ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * f (r^2) := by
      simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, sub_neg_eq_add, ← two_mul]
      rw [lintegral_mul_const _ (by fun_prop)]
      exact mul_comm _ _
    _ = ENNReal.ofReal Real.pi * ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (2*r) * f (r^2) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro r hr
      dsimp only
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
        ← mul_assoc, ← ENNReal.ofReal_mul Real.pi_pos.le]
      congr 2
      ring
    _ = _ := by rw [lintegral_square]

theorem complex_squaredRadius_volume :
    (volume : Measure ℂ).map (fun z : ℂ => ‖z‖^2) =
      ENNReal.ofReal Real.pi • (volume : Measure ℝ).restrict (Ioi 0) := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf (by fun_prop), lintegral_smul_measure]
  exact complex_squaredRadius_lintegral hf

/-- Joint squared radii retain the pi factor in every independent coordinate. -/
theorem complex_squaredRadii_volume (N : ℕ) :
    (volume : Measure (Fin N → ℂ)).map (fun v : Fin N → ℂ => fun i => ‖v i‖^2) =
      Measure.pi (fun _ : Fin N => ENNReal.ofReal Real.pi •
        (volume : Measure ℝ).restrict (Ioi 0)) := by
  have : SigmaFinite ((volume : Measure ℂ).map (fun z : ℂ => ‖z‖^2)) := by
    rw [complex_squaredRadius_volume]
    let ν : Measure ℝ := (volume : Measure ℝ).restrict (Ioi 0)
    refine ⟨⟨⟨spanningSets ν, fun _ => trivial, fun n => ?_, iUnion_spanningSets ν⟩⟩⟩
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_spanningSets_lt_top ν n)
  have he := Measure.pi_map_pi (μ := fun _ : Fin N => (volume : Measure ℂ))
    (f := fun _ : Fin N => fun z : ℂ => ‖z‖^2) (fun _ => (by fun_prop : Measurable (fun z : ℂ => ‖z‖^2)).aemeasurable)
  simp_rw [complex_squaredRadius_volume] at he
  exact he

end OV.MatrixModel


end WeylSourcePart33

/-! Source section: `OV/ArrowMatrixDeterminant.lean`. -/

/-! # Determinant of a diagonal matrix with a border -/

@[expose] public section WeylSourcePart34

open Matrix Finset

namespace OV.MatrixModel

noncomputable def arrowMatrix {R : Type*} [Zero R] {N : ℕ}
    (d b c : Fin N → R) (a : R) : Matrix (Fin (N + 1)) (Fin (N + 1)) R :=
  Matrix.of (fun i => Fin.lastCases (Fin.snoc c a)
    (fun i => Fin.snoc (fun j => if i = j then d i else 0) (b i)) i)

theorem arrowMatrix_eq_blocks {R : Type*} [Zero R] {N : ℕ} (d b c : Fin N → R) (a : R) :
    arrowMatrix d b c a = (Matrix.fromBlocks (Matrix.diagonal d)
      (Matrix.of (fun i (_ : Fin 1) => b i)) (Matrix.of (fun (_ : Fin 1) j => c j))
        (Matrix.of (fun (_ _ : Fin 1) => a))).submatrix
          (finSumFinEquiv.symm : Fin (N + 1) → Fin N ⊕ Fin 1) finSumFinEquiv.symm := by
  ext i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp [arrowMatrix, finSumFinEquiv_symm_apply_castSucc, finSumFinEquiv_symm_last, Matrix.diagonal_apply]

theorem det_arrowMatrix_of_ne_zero {K : Type*} [Field K] {N : ℕ}
    (d b c : Fin N → K) (a : K) (hd : ∀ i, d i ≠ 0) :
    (arrowMatrix d b c a).det = a * ∏ i, d i -
      ∑ i, c i * b i * ∏ j ∈ univ.erase i, d j := by
  let D : Matrix (Fin N) (Fin N) K := Matrix.diagonal d
  have hD : IsUnit D.det := by
    change IsUnit ((Matrix.diagonal d).det)
    rw [Matrix.det_diagonal]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr (fun i _ => hd i))
  let : Invertible D := Matrix.invertibleOfIsUnitDet D hD
  have hInv : (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun i => (d i)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst j; simp [hd i]
    · simp [hij]
  have he := Matrix.det_fromBlocks₁₁ D (Matrix.of (fun i (_ : Fin 1) => b i))
    (Matrix.of (fun (_ : Fin 1) j => c j)) (Matrix.of (fun (_ _ : Fin 1) => a))
  rw [arrowMatrix_eq_blocks, Matrix.det_submatrix_equiv_self]
  change (Matrix.fromBlocks D _ _ _).det = _
  rw [he, Matrix.invOf_eq_nonsing_inv]
  dsimp only [D]
  rw [hInv, Matrix.det_diagonal, Matrix.det_fin_one]
  simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.mul_apply, Matrix.diagonal_apply,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true ]
  rw [mul_sub, Finset.mul_sum]
  congr 1
  · ring
  · apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.mul_prod_erase univ d (Finset.mem_univ i)]
    field_simp [hd i]

theorem arrowMatrix_map {R S : Type*} [Semiring R] [Semiring S] {N : ℕ}
    (f : R →+* S) (d b c : Fin N → R) (a : R) :
    (arrowMatrix d b c a).map f = arrowMatrix (fun i => f (d i)) (fun i => f (b i))
      (fun i => f (c i)) (f a) := by
  ext i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp [arrowMatrix, apply_ite f]

theorem det_arrowMatrix_domain {R : Type*} [CommRing R] [IsDomain R] {N : ℕ}
    (d b c : Fin N → R) (a : R) (hd : ∀ i, d i ≠ 0) :
    (arrowMatrix d b c a).det = a * ∏ i, d i -
      ∑ i, c i * b i * ∏ j ∈ univ.erase i, d j := by
  let F := FractionRing R
  let f : R →+* F := algebraMap R F
  have hf : Function.Injective f := IsFractionRing.injective R F
  apply hf
  calc
    f (arrowMatrix d b c a).det = ((arrowMatrix d b c a).map f).det := f.map_det _
    _ = (arrowMatrix (fun i => f (d i)) (fun i => f (b i)) (fun i => f (c i)) (f a)).det := by
      rw [arrowMatrix_map]
    _ = f a * ∏ i, f (d i) - ∑ i, f (c i) * f (b i) * ∏ j ∈ univ.erase i, f (d j) :=
      det_arrowMatrix_of_ne_zero _ _ _ _ (fun i => fun h => hd i (hf (by simpa using h)))
    _ = _ := by simp only [map_sub, map_mul, map_sum, map_prod]

end OV.MatrixModel


end WeylSourcePart34

/-! Source section: `OV/RootCoefficientJacobian.lean`. -/

/-! # Determinant of the root-to-coefficient differential

Evaluation of the delete-one polynomials diagonalizes their coefficient
matrix. This obtains the absolute Vandermonde determinant without assuming
a Cauchy determinant formula or selecting an ordering of polynomial roots.
-/

@[expose] public section WeylSourcePart35

open Finset Polynomial Matrix

namespace OV.Ensembles
def indexPairs (N : ℕ) : Finset (Fin N × Fin N) :=
  Finset.univ.filter (fun p => p.1 < p.2)
end OV.Ensembles

namespace OV.Orbital

noncomputable def coordinateDeletePolynomial {N : ℕ} (x : Fin N → ℝ) (i : Fin N) : ℝ[X] :=
  ∏ k ∈ univ.erase i, (X - C (x k))

noncomputable def rootCoefficientMatrix {N : ℕ} (x : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  fun k i => (coordinateDeletePolynomial x i).coeff k

theorem eval_coefficientMatrix {N : ℕ} (v : Fin N → ℝ) (p : Fin N → ℝ[X])
    (hp : ∀ i, (p i).natDegree < N) :
    Matrix.of (fun i j => (p j).eval (v i)) =
      Matrix.vandermonde v * Matrix.of (fun (i j : Fin N) => (p j).coeff i) := by
  ext i j
  simp_rw [Matrix.mul_apply, Matrix.of_apply, Polynomial.eval, Polynomial.eval₂_eq_sum]
  have hs : (p j).support ⊆ range N := Polynomial.supp_subset_range (hp j)
  rw [Polynomial.sum_eq_of_subset _ (fun k => zero_mul ((v i) ^ k)) hs,
    ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro k _
  simp [Matrix.vandermonde_apply, mul_comm]

theorem coordinateDeletePolynomial_natDegree {N : ℕ} (x : Fin N → ℝ) (i : Fin N) :
    (coordinateDeletePolynomial x i).natDegree = N - 1 := by
  unfold coordinateDeletePolynomial
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun k _ => Polynomial.monic_X_sub_C (x k))]
  simp

theorem vandermonde_mul_rootCoefficientMatrix {N : ℕ} (x : Fin N → ℝ) :
    Matrix.vandermonde x * rootCoefficientMatrix x =
      Matrix.diagonal (fun i => ∏ k ∈ univ.erase i, (x i - x k)) := by
  change Matrix.vandermonde x * Matrix.of (fun (k i : Fin N) => (coordinateDeletePolynomial x i).coeff k) = _
  rw [← eval_coefficientMatrix x (coordinateDeletePolynomial x)
    (fun i => by rw [coordinateDeletePolynomial_natDegree]; have := i.isLt; omega)]
  ext i j
  rw [Matrix.diagonal_apply]
  unfold coordinateDeletePolynomial
  simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  split_ifs with he
  · subst j; rfl
  · change (∏ k ∈ univ.erase j, (x i - x k)) = 0
    exact Finset.prod_eq_zero (i := i) (by simp [he]) (sub_self (x i))

theorem abs_det_vandermonde {N : ℕ} (x : Fin N → ℝ) :
    |(Matrix.vandermonde x).det| = ∏ p ∈ OV.Ensembles.indexPairs N, |x p.1 - x p.2| := by
  rw [Matrix.det_vandermonde, Finset.abs_prod]
  simp_rw [Finset.abs_prod]
  unfold OV.Ensembles.indexPairs
  rw [Finset.prod_filter, Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro i _
  have he : (Finset.univ.filter (fun j : Fin N => i < j)) = Ioi i := by ext j; simp
  rw [← Finset.prod_filter, he]
  exact Finset.prod_congr rfl (fun j _ => abs_sub_comm _ _)

theorem abs_det_vandermonde_of_antitone {N : ℕ} (x : Fin N → ℝ) (hx : Antitone x) :
    |(Matrix.vandermonde x).det| =
      ∏ p ∈ OV.Ensembles.indexPairs N, (x p.1 - x p.2) := by
  rw [abs_det_vandermonde]
  apply Finset.prod_congr rfl
  intro p hp
  have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
  exact abs_of_nonneg (sub_nonneg.mpr (hx hlt.le))

/-- Ordered off-diagonal products are squares of unordered pair products. -/
theorem prod_offDiagonal_abs {N : ℕ} (x : Fin N → ℝ) :
    (∏ i, ∏ j ∈ univ.erase i, |x i - x j|) = |(Matrix.vandermonde x).det| ^ 2 := by
  classical
  have hsplit (i j : Fin N) :
      (if j ≠ i then |x i - x j| else 1) =
        (if i < j then |x i - x j| else 1) *
          (if j < i then |x i - x j| else 1) := by
    rcases lt_trichotomy i j with h | h | h <;> simp [h, ne_of_lt, ne_of_gt, not_lt_of_ge, le_of_lt]
  have herase (i : Fin N) : (univ : Finset (Fin N)).erase i = univ.filter (fun j => j ≠ i) := by
    ext j; simp
  simp_rw [herase, Finset.prod_filter, hsplit, Finset.prod_mul_distrib]
  conv_lhs => arg 2; rw [Finset.prod_comm]
  have hs : (∏ i : Fin N, ∏ j : Fin N, if i < j then |x j - x i| else 1) =
      ∏ i : Fin N, ∏ j : Fin N, if i < j then |x i - x j| else 1 := by
    simp_rw [abs_sub_comm]
  rw [hs, ← sq]
  congr 1
  rw [abs_det_vandermonde]
  unfold OV.Ensembles.indexPairs
  rw [Finset.prod_filter, Fintype.prod_prod_type]

/-- The absolute determinant of the coefficient differential is the
Vandermonde on the roots; only injectivity is needed, not positivity. -/
theorem abs_det_rootCoefficientMatrix {N : ℕ} (x : Fin N → ℝ) (hx : Function.Injective x) :
    |(rootCoefficientMatrix x).det| = |(Matrix.vandermonde x).det| := by
  have hd := congrArg (fun A : Matrix (Fin N) (Fin N) ℝ => |A.det|)
    (vandermonde_mul_rootCoefficientMatrix x)
  rw [Matrix.det_mul, abs_mul, Matrix.det_diagonal, Finset.abs_prod] at hd
  simp_rw [Finset.abs_prod] at hd
  rw [prod_offDiagonal_abs] at hd
  have hn : |(Matrix.vandermonde x).det| ≠ 0 :=
    abs_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hx)
  apply (mul_left_cancel₀ hn)
  simpa only [sq] using hd

end OV.Orbital


end WeylSourcePart35

/-! Source section: `OV/BorderedPolynomial.lean`. -/

/-! # Neretin's reverse interlacing polynomial

For a fixed lower row x, positive residues xi and a real trace increment eta,
the larger row is the root tuple of (X-eta) P_x - sum_i xi_i P_x/(X-x_i).
The construction includes the empty lower row.
-/

@[expose] public section WeylSourcePart36

open Polynomial Finset

namespace OV.Orbital

noncomputable def residuePolynomial {N : ℕ} (x : Tuple N) (ξ : Fin N → ℝ) : ℝ[X] :=
  ∑ i, C (ξ i) * coordinateDeletePolynomial x.x i

noncomputable def borderedPolynomial {N : ℕ} (x : Tuple N) (ξ : Fin N → ℝ) (η : ℝ) : ℝ[X] :=
  (X - C η) * rootPolynomial x - residuePolynomial x ξ

theorem residuePolynomial_natDegree_le {N : ℕ} (x : Tuple N) (ξ : Fin N → ℝ) :
    (residuePolynomial x ξ).natDegree ≤ N - 1 := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i _
  exact (Polynomial.natDegree_C_mul_le _ _).trans_eq (coordinateDeletePolynomial_natDegree x.x i)

theorem borderedPolynomial_isMonicOfDegree {N : ℕ} (x : Tuple N) (ξ : Fin N → ℝ) (η : ℝ) :
    (borderedPolynomial x ξ η).IsMonicOfDegree (N + 1) := by
  apply Polynomial.IsMonicOfDegree.sub
  · have hp : (rootPolynomial x).IsMonicOfDegree N :=
      ⟨rootPolynomial_natDegree x, rootPolynomial_monic x⟩
    simpa only [Nat.add_comm] using (Polynomial.isMonicOfDegree_X_sub_one η).mul hp
  · exact lt_of_le_of_lt (residuePolynomial_natDegree_le x ξ) (by omega)

theorem residuePolynomial_eval_entry {N : ℕ} (x : Tuple N) (ξ : Fin N → ℝ) (i : Fin N) :
    (residuePolynomial x ξ).eval (x.x i) = ξ i * ∏ k ∈ univ.erase i, (x.x i - x.x k) := by
  classical
  simp only [residuePolynomial, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    coordinateDeletePolynomial, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X]
  apply Finset.sum_eq_single i
  · intro j _ hji
    have hi : i ∈ (univ : Finset (Fin N)).erase j := by simp [hji.symm]
    rw [Finset.prod_eq_zero hi (sub_self (x.x i)), mul_zero]
  · simp

theorem rootPolynomial_eval_entry {N : ℕ} (x : Tuple N) (i : Fin N) :
    (rootPolynomial x).eval (x.x i) = 0 := by
  rw [rootPolynomial, Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

theorem borderedPolynomial_eval_entry {N : ℕ} (x : Tuple N) (ξ : Fin N → ℝ) (η : ℝ) (i : Fin N) :
    (borderedPolynomial x ξ η).eval (x.x i) = -ξ i * ∏ k ∈ univ.erase i, (x.x i - x.x k) := by
  simp only [borderedPolynomial, Polynomial.eval_sub, Polynomial.eval_mul, rootPolynomial_eval_entry,
    residuePolynomial_eval_entry, mul_zero, zero_sub]
  ring

/-- The coefficient immediately below the leading term is the negative total
trace; residue perturbations have strictly smaller degree. -/
theorem borderedPolynomial_coeff_trace {N : ℕ} (x : Tuple N) (ξ : Fin N → ℝ) (η : ℝ) :
    (borderedPolynomial x ξ η).coeff N = -(η + ∑ i, x.x i) := by
  cases N with
  | zero => simp [borderedPolynomial, residuePolynomial, rootPolynomial]
  | succ N =>
    have hz : (residuePolynomial x ξ).coeff (N + 1) = 0 := by
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      exact lt_of_le_of_lt (residuePolynomial_natDegree_le x ξ) (by omega)
    have hp : (rootPolynomial x).coeff (N + 1) = 1 := by
      simpa only [rootPolynomial_natDegree] using (rootPolynomial_monic x).coeff_natDegree
    have hn : (rootPolynomial x).coeff N = -∑ i, x.x i := by
      have h := Polynomial.prod_X_sub_C_coeff_card_pred univ x.x (by simp)
      simpa only [Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel, rootPolynomial] using h
    rw [borderedPolynomial, Polynomial.coeff_sub, hz, sub_zero, sub_mul,
      Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul, hp, hn]
    ring

end OV.Orbital


end WeylSourcePart36
