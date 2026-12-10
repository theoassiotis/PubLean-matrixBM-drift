module

public import MatrixBMDrift.Section4LocalTimeCurvatureStrip
public import Mathlib.MeasureTheory.Constructions.Pi

/-! Exact scalar-coordinate product reference for the actual Gibbs law.
The top row remains Dirac at its literal label. -/

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped ENNReal NNReal BigOperators

namespace MatrixBMDrift

/-- Uncurrying a finite dependent product preserves the literal product of
all scalar coordinate measures. -/
theorem measurePreserving_piUncurry
    {ι : Type*} [Fintype ι] {κ : ι → Type*} [∀ i, Fintype (κ i)]
    {A : ∀ i, κ i → Type*} [∀ i j, MeasurableSpace (A i j)]
    (μ : ∀ i j, Measure (A i j)) [∀ i j, SigmaFinite (μ i j)] :
    MeasurePreserving (MeasurableEquiv.piCurry A).symm
      (Measure.pi (fun i => Measure.pi (μ i)))
      (Measure.pi (fun p : Sigma κ => μ p.1 p.2)) := by
  refine ⟨(MeasurableEquiv.piCurry A).symm.measurable,?_⟩
  symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply (MeasurableEquiv.piCurry A).symm.measurable (MeasurableSet.univ_pi hs)]
  have he : (MeasurableEquiv.piCurry A).symm ⁻¹' (univ.pi s) =
      univ.pi (fun i => univ.pi (fun j => s ⟨i,j⟩)) := by
    ext x
    simp only [mem_preimage,mem_univ_pi,MeasurableEquiv.coe_piCurry_symm]
    exact ⟨fun h i j => h ⟨i,j⟩,fun h ⟨i,j⟩ => h i j⟩
  rw [he,Measure.pi_pi]
  simp only [Measure.pi_pi,Fintype.prod_sigma]

/-- Scalar product reference: every lower coordinate is Lebesgue and every
top coordinate is Dirac at the supplied top-row label. -/
def gibbsScalarReference {n : ℕ} (hn : 0 < n) (z : Row n) (j : Particle n) : Measure ℝ :=
  if hk : j.1 = topLevel hn then
    Measure.dirac (z (Fin.cast ((congrArg rowWidth hk).trans (rowWidth_top hn)) j.2))
  else volume

instance sigmaFinite_gibbsScalarReference {n : ℕ} (hn : 0 < n) (z : Row n) (j : Particle n) :
    SigmaFinite (gibbsScalarReference hn z j) := by
  unfold gibbsScalarReference
  split_ifs <;> infer_instance

/-- Flattening the original Gibbs product reference into scalar particles
is an exact equality of measures, retaining all top-label Dirac factors. -/
theorem gibbsReference_map_scalar_coordinates {n : ℕ} (hn : 0 < n) (z : Row n) :
    (gibbsReference hn z).map (MeasurableEquiv.piCurry (fun (k : Level n) (_ : Fin (rowWidth k)) => ℝ)).symm =
      Measure.pi (gibbsScalarReference hn z) := by
  classical
  have he (k : Level n) : gibbsReferenceRow hn z k =
      Measure.pi (fun i : Fin (rowWidth k) => gibbsScalarReference hn z ⟨k,i⟩) := by
    unfold gibbsReferenceRow gibbsScalarReference
    split_ifs with hk
    · symm
      apply Measure.pi_eq
      intro s hs
      rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs)]
      simp only [Measure.dirac_apply',hs]
      let f (i : Fin (rowWidth k)) := z (Fin.cast ((congrArg rowWidth hk).trans (rowWidth_top hn)) i)
      change (univ.pi s).indicator 1 f = ∏ i, (s i).indicator 1 (f i)
      by_cases hmem : ∀ i, f i ∈ s i
      · rw [indicator_of_mem (by simpa using hmem)]
        simp [hmem]
      · rw [indicator_of_notMem (by simpa using hmem)]
        obtain ⟨i,hi⟩ := not_forall.mp hmem
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    · exact volume_pi.symm
  have hprod : gibbsReference hn z =
      Measure.pi (fun k : Level n => Measure.pi (fun i => gibbsScalarReference hn z ⟨k,i⟩)) :=
    congrArg Measure.pi (funext he)
  rw [hprod]
  exact (measurePreserving_piUncurry (fun k i => gibbsScalarReference hn z ⟨k,i⟩)).map_eq

/-- Every selected scalar coordinate strictly below the top level really
has Lebesgue reference measure, including at all contact configurations. -/
theorem gibbsScalarReference_lower {n : ℕ} (hn : 0 < n) (z : Row n) (j : Particle n)
    (hj : j.1.val < (topLevel hn).val) : gibbsScalarReference hn z j = volume := by
  have hne : j.1 ≠ topLevel hn := fun he => (ne_of_lt hj) (congrArg Fin.val he)
  exact dite_eq_right hne

/-- The selected two scalar labels in their specified order. -/
def twoCoordinateIndexEquiv {ι : Type*} [DecidableEq ι] (i j : ι) (hij : i ≠ j) :
    Fin 2 ≃ {k : ι // k=i ∨ k=j} :=
  Equiv.ofBijective (fun f => if f=0 then ⟨i,Or.inl rfl⟩ else ⟨j,Or.inr rfl⟩) (by
    constructor
    · intro f g h
      fin_cases f <;> fin_cases g
      all_goals first | rfl | have he := congrArg Subtype.val h; simp at he; exact (hij he).elim | have he := congrArg Subtype.val h; simp at he; exact (hij he.symm).elim
    · rintro ⟨k,hk|hk⟩
      · exact ⟨0,Subtype.ext (by simpa using hk.symm)⟩
      · exact ⟨1,Subtype.ext (by simpa using hk.symm)⟩)

/-- Separate any two distinct scalar coordinates, preserving their literal
labels; all remaining coordinates retain their original reference factors. -/
def twoCoordinateSplit {ι : Type*} [DecidableEq ι] (i j : ι) (hij : i ≠ j) :
    (ι → ℝ) ≃ᵐ (ℝ × ℝ) × ({k : ι // ¬(k=i ∨ k=j)} → ℝ) :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℝ) (fun k => k=i ∨ k=j)).trans
    (((MeasurableEquiv.piCongrLeft (fun _ : {k : ι // k=i ∨ k=j} => ℝ)
      (twoCoordinateIndexEquiv i j hij)).symm.trans (MeasurableEquiv.piFinTwo (fun _ => ℝ))).prodCongr
      (MeasurableEquiv.refl _))

theorem measurePreserving_twoCoordinateSplit
    {ι : Type*} [Fintype ι] [DecidableEq ι] (μ : ι → Measure ℝ) [∀ i, SigmaFinite (μ i)]
    (i j : ι) (hij : i ≠ j) :
    MeasurePreserving (twoCoordinateSplit i j hij) (Measure.pi μ)
      (((μ i).prod (μ j)).prod (Measure.pi (fun k : {k : ι // ¬(k=i ∨ k=j)} => μ k.val))) := by
  have hp := measurePreserving_piEquivPiSubtypeProd μ (fun k => k=i ∨ k=j)
  have hi := measurePreserving_piCongrLeft (fun k : {k : ι // k=i ∨ k=j} => μ k.val)
    (twoCoordinateIndexEquiv i j hij)
  have hs := MeasurePreserving.symm _ hi
  have ht := (measurePreserving_piFinTwo (fun f : Fin 2 =>
    μ (twoCoordinateIndexEquiv i j hij f).val)).comp hs
  have hmeas : MeasurePreserving
      ((MeasurableEquiv.piCongrLeft (fun _ : {k : ι // k=i ∨ k=j} => ℝ)
        (twoCoordinateIndexEquiv i j hij)).symm.trans (MeasurableEquiv.piFinTwo (fun _ => ℝ)))
      (Measure.pi (fun k : {k : ι // k=i ∨ k=j} => μ k.val)) ((μ i).prod (μ j)) := by
    simpa [twoCoordinateIndexEquiv,MeasurableEquiv.coe_trans] using ht
  exact (hmeas.prod (MeasurePreserving.id _)).comp hp

/-- Exact scalar-product Fubini with the two selected coordinates displayed
as ordinary Lebesgue variables whenever their factors are Lebesgue. -/
theorem lintegral_twoCoordinateSplit
    {ι : Type*} [Fintype ι] [DecidableEq ι] (μ : ι → Measure ℝ) [∀ i, SigmaFinite (μ i)]
    (i j : ι) (hij : i ≠ j) (hi : μ i=volume) (hj : μ j=volume)
    (f : (ι → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f x ∂Measure.pi μ) =
      ∫⁻ r, (∫⁻ y : ℝ, ∫⁻ z : ℝ, f ((twoCoordinateSplit i j hij).symm ((z,y),r)))
        ∂Measure.pi (fun k : {k : ι // ¬(k=i ∨ k=j)} => μ k.val) := by
  let e := twoCoordinateSplit i j hij
  have hp := measurePreserving_twoCoordinateSplit μ i j hij
  rw [hi,hj] at hp
  have hm : Measurable (fun p => f (e.symm p)) := hf.comp e.symm.measurable
  have he := e.measurableEmbedding.lintegral_map (μ := Measure.pi μ) (f := fun p => f (e.symm p))
  simp only [MeasurableEquiv.symm_apply_apply] at he
  rw [hp.map_eq] at he
  rw [← he,lintegral_prod _ hm.aemeasurable]
  rw [lintegral_lintegral_swap hm.aemeasurable]
  apply lintegral_congr
  intro r
  have hmr : Measurable (fun p : ℝ × ℝ => f (e.symm (p,r))) :=
    hm.comp (measurable_id.prodMk measurable_const)
  calc
    _ = ∫⁻ z : ℝ, ∫⁻ y : ℝ, f (e.symm ((z,y),r)) := lintegral_prod _ hmr.aemeasurable
    _ = _ := lintegral_lintegral_swap hmr.aemeasurable

/-- Every scalar box factor is bounded uniformly in the supplied top label. -/
theorem gibbsScalarReference_Icc_le {n : ℕ} (hn : 0 < n) (label : Row n)
    (j : Particle n) (B : ℝ) :
    gibbsScalarReference hn label j (Icc (-B) B) ≤ ENNReal.ofReal (max 1 (2*B)) := by
  unfold gibbsScalarReference
  split_ifs
  · exact prob_le_one.trans (by
      simpa using ENNReal.ofReal_le_ofReal (le_max_left 1 (2*B)))
  · rw [Real.volume_Icc]
    apply ENNReal.ofReal_le_ofReal
    linarith [le_max_right (1 : ℝ) (2*B)]

/-- The remaining scalar-coordinate box has uniformly bounded reference
mass; Dirac top factors contribute at most one. -/
theorem gibbsScalarReference_box_le {n : ℕ} (hn : 0 < n) (label : Row n)
    {ι : Type*} [Fintype ι] (index : ι → Particle n) (B : ℝ) :
    (Measure.pi (fun i => gibbsScalarReference hn label (index i)))
      (univ.pi (fun _ => Icc (-B) B)) ≤
        (ENNReal.ofReal (max 1 (2*B))) ^ Fintype.card ι := by
  rw [Measure.pi_pi]
  calc
    _ ≤ ∏ _i : ι, ENNReal.ofReal (max 1 (2*B)) :=
      Finset.prod_le_prod fun i hi => gibbsScalarReference_Icc_le hn label (index i) B
    _ = _ := by simp

end MatrixBMDrift
