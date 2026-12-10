module

public import InfiniteDyson.DenseWegnerSpectralHit
public import InfiniteDyson.DenseWegnerDysonBridge
public import InfiniteDyson.FiniteNaturalRestartAgreement

/-! The exact final model correspondence from native spectral law images.
Finite simple rows are encoded by their checked increasing enumeration. -/

@[expose] public section
open Set Filter MeasureTheory Matrix Polynomial ProbabilityTheory
open InterlacingDiffusions
open scoped Topology BigOperators ENNReal NNReal
namespace InfiniteDyson
noncomputable section

/-- A strict chamber representative of the original finite simple row. -/
structure DenseWegnerStrictEncoding (ξ : Configuration) where
  size : ℕ
  point : StrictY size
  configuration_eq : Configuration.ofTuple point.val=ξ

theorem exists_denseWegnerStrictEncoding
    (ξ : Configuration) (hs : ξ.Simple) {P : ConfigurationLaw} (hf : FiniteDysonLaw ξ P) :
    Nonempty (DenseWegnerStrictEncoding ξ) := by
  obtain ⟨n,hn,_⟩ := hf.2.2
  obtain ⟨I,x,hx,hmass⟩ := ξ.exists_ordered_countingMeasure_of_hasCardinality hs hn
  let e : Fin I.card ≃o I := I.orderIsoOfFin rfl
  let y : StrictY I.card := ⟨fun k => x (e k), by
    intro i j hij
    exact hx (e i).property (e j).property (e.strictMono hij)⟩
  refine ⟨⟨I.card,y,Configuration.ext_mass ?_⟩⟩
  change (∑ i : Fin I.card, Measure.dirac (x (e i)))=ξ.mass
  rw [hmass]
  calc
    _ = ∑ j : I, Measure.dirac (x j) := Equiv.sum_comp e.toEquiv _
    _ = _ := Finset.sum_coe_sort I (fun j => Measure.dirac (x j))

def denseWegnerStrictEncoding
    (ξ : Configuration) (hs : ξ.Simple) {P : ConfigurationLaw} (hf : FiniteDysonLaw ξ P) :
    DenseWegnerStrictEncoding ξ := Classical.choice (exists_denseWegnerStrictEncoding ξ hs hf)

/-- Equality of the actual native spectral image with the one-time Dyson
law implies equality of the literal closed hit events for any backed model. -/
theorem denseWegnerModel_hit_correspondence_of_spectral_image
    {ξ : Configuration} {P : ConfigurationLaw} (hf : FiniteDysonLaw ξ P)
    {t : ℝ} (ht : 0 < t) (M : DenseWegnerNormalizedMatrixModel ξ t)
    {n : ℕ} (y : StrictY n) (hy : Configuration.ofTuple y.val=ξ)
    (H : Matrix (Fin M.size) (Fin M.size) ℂ → CauchyMoments.HermitianMatrix M.size)
    (hH : Measurable H) (hPhysical : ∀ᵐ ω ∂M.law, (H ω : Matrix (Fin M.size) (Fin M.size) ℂ)=M.physical ω)
    (hImage : denseWegnerSpectralImage (M.law.map H)=
      (gaussianDyson n t.toNNReal y).map strictChamberConfiguration) (E δ : ℝ) :
    P {z | (z t).mass (Icc (E-δ) (E+δ)) ≠ 0}=
      M.law {ω | denseMatrixSpectralHit (M.physical ω-(E:ℂ) • 1) δ} := by
  let A : Set Configuration := {ζ | ζ.mass (Icc (E-δ) (E+δ)) ≠ 0}
  have hA : MeasurableSet A :=
    (measurableSet_eq_fun (measurable_configuration_mass_apply measurableSet_Icc) measurable_const).compl
  have hP : FiniteDysonLaw (Configuration.ofTuple y.val) P := hy.symm ▸ hf
  have hEval := FiniteDysonLaw.map_eval_eq_gaussian_configuration y hP ht
  have hHit : MeasurableSet {B : CauchyMoments.HermitianMatrix M.size |
      denseMatrixSpectralHit ((B : Matrix (Fin M.size) (Fin M.size) ℂ)-(E:ℂ) • 1) δ} :=
    (measurableSet_denseMatrixSpectralHit δ).preimage
      ((show Continuous (fun B : CauchyMoments.HermitianMatrix M.size =>
        (B : Matrix (Fin M.size) (Fin M.size) ℂ)-(E:ℂ) • 1) by fun_prop).measurable)
  calc
    _ = (P.map (fun z => z t)) A :=
      (Measure.map_apply (measurable_pi_apply t) hA).symm
    _ = ((gaussianDyson n t.toNNReal y).map strictChamberConfiguration) A := by rw [hEval]
    _ = denseWegnerSpectralImage (M.law.map H) A := by rw [hImage]
    _ = (M.law.map H) {B | denseMatrixSpectralHit
        ((B : Matrix (Fin M.size) (Fin M.size) ℂ)-(E:ℂ) • 1) δ} :=
      denseWegnerSpectralImage_interval_hit (M.law.map H) E δ
    _ = M.law {ω | denseMatrixSpectralHit
        ((H ω : Matrix (Fin M.size) (Fin M.size) ℂ)-(E:ℂ) • 1) δ} :=
      Measure.map_apply hH hHit
    _ = _ := measure_congr (hPhysical.mono fun ω hω => by simp only [Set.mem_setOf_eq,hω])

/-- Generic final assembly. The input is a native one-time spectral law
for the actual physical matrix, and every finite row representative and
hit-event transport is derived. -/
theorem denseWegnerMatrixSpectralCorrespondence_of_native_spectral_images
    (models : DenseWegnerMatrixModels)
    (hImage : ∀ (ξ : Configuration) (P : ConfigurationLaw) (hs : ξ.Simple) (hf : FiniteDysonLaw ξ P)
      (t : ℝ) (ht : 0 < t),
      let e := denseWegnerStrictEncoding ξ hs hf
      let M := models ξ P hs hf t ht
      ∃ H : Matrix (Fin M.size) (Fin M.size) ℂ → CauchyMoments.HermitianMatrix M.size,
        Measurable H ∧ (∀ᵐ ω ∂M.law, (H ω : Matrix (Fin M.size) (Fin M.size) ℂ)=M.physical ω) ∧
        denseWegnerSpectralImage (M.law.map H)=
          (gaussianDyson e.size t.toNNReal e.point).map strictChamberConfiguration) :
    DenseWegnerMatrixSpectralCorrespondence models := by
  intro ξ P hs hf t ht E δ _hδ
  obtain ⟨H,hH,hPhysical,hSpectrum⟩ := hImage ξ P hs hf t ht
  let e := denseWegnerStrictEncoding ξ hs hf
  exact denseWegnerModel_hit_correspondence_of_spectral_image hf ht (models ξ P hs hf t ht)
    e.point e.configuration_eq H hH hPhysical hSpectrum E δ

end
end InfiniteDyson
