module

public import InfiniteDyson.ConfigurationStandardBorel
public import InfiniteDyson.Wiener.GaussianProjectiveExtensionContent
public import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal

/-! Projective extension for configuration-valued finite-dimensional laws.
A standard Borel real code has a total measurable decoder. Encoding finite
laws, extending them in the reals, and decoding coordinatewise preserves every
finite marginal; no simultaneous support claim over an uncountable index is used. -/

@[expose] public section

open Set Function MeasureTheory

namespace InfiniteDyson

/-- A standard Borel state space has a measurable real code and a total measurable
decoder which is its inverse on the code image. -/
theorem exists_real_code_decoder (E : Type*) [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E] :
    ∃ e : E → ℝ, ∃ d : ℝ → E, MeasurableEmbedding e ∧ Measurable d ∧
      ∀ x, d (e x) = x := by
  let e := embeddingReal E
  have he : MeasurableEmbedding e := measurableEmbedding_embeddingReal E
  obtain ⟨d, hd, hde⟩ := he.exists_measurable_extend (g := id) measurable_id
    (fun _ => inferInstance)
  exact ⟨e, d, he, hd, fun x => congrFun hde x⟩

/-- Kolmogorov extension for a probability projective family in any nonempty
standard Borel state space, with an arbitrary index set. -/
theorem exists_standardBorel_projectiveLimit
    {ι E : Type*} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
    (P : (I : Finset ι) → Measure (I → E)) [∀ I, IsProbabilityMeasure (P I)]
    (hP : IsProjectiveMeasureFamily (α := fun _ : ι => E) P) :
    ∃ μ : Measure (ι → E), IsProbabilityMeasure μ ∧ IsProjectiveLimit μ P := by
  classical
  obtain ⟨e, d, he, hd, hde⟩ := exists_real_code_decoder E
  let encode := fun (I : Finset ι) (x : I → E) (i : I) => e (x i)
  let decode := fun (I : Finset ι) (x : I → ℝ) (i : I) => d (x i)
  have hencode (I : Finset ι) : Measurable (encode I) :=
    Measurable.of_eval fun i => he.measurable.comp (measurable_pi_apply i)
  have hdecode (I : Finset ι) : Measurable (decode I) :=
    Measurable.of_eval fun i => hd.comp (measurable_pi_apply i)
  let Q := fun I : Finset ι => (P I).map (encode I)
  let (I : Finset ι) : IsProbabilityMeasure (Q I) := by
    dsimp only [Q]
    infer_instance
  have hQ : IsProjectiveMeasureFamily (α := fun _ : ι => ℝ) Q := by
    intro I J hJI
    change (P J).map (encode J) = ((P I).map (encode I)).map
      (Finset.restrict₂ (π := fun _ : ι => ℝ) hJI)
    rw [hP I J hJI,
      Measure.map_map (hencode J) (Finset.measurable_restrict₂ (X := fun _ : ι => E) hJI),
      Measure.map_map (Finset.measurable_restrict₂ (X := fun _ : ι => ℝ) hJI) (hencode I)]
    rfl
  let R := LaguerreGeneral.Internal.GaussianProjectiveExtension.realProjectiveLimit hQ
  have hR : IsProjectiveLimit R Q :=
    LaguerreGeneral.Internal.GaussianProjectiveExtension.isProjectiveLimit_realProjectiveLimit hQ
  let decodeAll := fun (x : ι → ℝ) (i : ι) => d (x i)
  have hdecodeAll : Measurable decodeAll :=
    Measurable.of_eval fun i => hd.comp (measurable_pi_apply i)
  let μ := R.map decodeAll
  have hμ : IsProjectiveLimit μ P := by
    intro I
    change (R.map decodeAll).map I.restrict = P I
    rw [Measure.map_map (Finset.measurable_restrict I) hdecodeAll]
    calc
      _ = (R.map I.restrict).map (decode I) := by
        rw [Measure.map_map (hdecode I) (Finset.measurable_restrict I)]
        rfl
      _ = (Q I).map (decode I) := by rw [hR I]
      _ = P I := by
        change ((P I).map (encode I)).map (decode I) = P I
        rw [Measure.map_map (hdecode I) (hencode I)]
        have hcomp : decode I ∘ encode I = id := by
          funext x i
          exact hde (x i)
        rw [hcomp, Measure.map_id]
  exact ⟨μ, hμ.isProbabilityMeasure, hμ⟩

/-- A consistent family of finite-dimensional configuration probabilities has a
probability projective extension on the original configuration sigma-field. -/
theorem exists_configuration_projectiveLimit
    {ι : Type*} (P : (I : Finset ι) → Measure (I → Configuration))
    [∀ I, IsProbabilityMeasure (P I)]
    (hP : IsProjectiveMeasureFamily (α := fun _ : ι => Configuration) P) :
    ∃ μ : Measure (ι → Configuration), IsProbabilityMeasure μ ∧ IsProjectiveLimit μ P := by
  let : Nonempty Configuration := ⟨Configuration.ofTuple (n := 0) Fin.elim0⟩
  exact exists_standardBorel_projectiveLimit P hP



theorem exists_configurationLaw_of_projectiveFamily
    (P : (J : Finset ℝ) → Measure (J → Configuration))
    [∀ J, IsProbabilityMeasure (P J)]
    (hP : IsProjectiveMeasureFamily (α := fun _ : ℝ => Configuration) P) :
    ∃ μ : ConfigurationLaw, IsProbabilityMeasure μ ∧ ∀ J, marginals J μ = P J := by
  obtain ⟨μ, hμ, hlim⟩ := exists_configuration_projectiveLimit P hP
  exact ⟨μ, hμ, hlim⟩

end InfiniteDyson
