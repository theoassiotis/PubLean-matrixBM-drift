module

public import InfiniteDyson.ConfigurationCountDetermination
public import InfiniteDyson.DeterminantalSimplicity

/-! Rational-window hitting codes determine simple configurations and their laws. -/

@[expose] public section

open MeasureTheory MeasurableSpace Set Filter Topology TopologicalSpace
open scoped Classical ENNReal BigOperators

namespace InfiniteDyson
noncomputable section
namespace Configuration

/-- Singleton masses determine locally finite integer-valued configurations. -/
theorem ext_singletons {ξ η : Configuration} (h : ∀ y : ℝ, ξ.mass {y} = η.mass {y}) : ξ = η := by
  apply rationalIntervalCounts_injective
  funext a
  let A := Icc (a.1 : ℝ) (a.2 : ℝ)
  let ξA := ξ.restrict A measurableSet_Icc
  let ηA := η.restrict A measurableSet_Icc
  obtain ⟨X, _, _, hX⟩ := ξA.exists_finset_sum_smul_dirac_of_inside measurableSet_Icc
    (ξ.restrict_inside measurableSet_Icc) (ξ.restrict_fibre measurableSet_Icc (Metric.isBounded_Icc _ _)).2
  obtain ⟨Y, _, _, hY⟩ := ηA.exists_finset_sum_smul_dirac_of_inside measurableSet_Icc
    (η.restrict_inside measurableSet_Icc) (η.restrict_fibre measurableSet_Icc (Metric.isBounded_Icc _ _)).2
  have hsing (y : ℝ) : ξA.mass {y} = ηA.mass {y} := by
    by_cases hy : y ∈ A
    · simpa [ξA, ηA, restrict, Measure.restrict_apply, hy, singleton_inter_of_mem] using h y
    · simp [ξA, ηA, restrict, Measure.restrict_apply, hy, singleton_inter_of_notMem]
  have hξ : ∀ᵐ y ∂ξA.mass, y ∈ X ∪ Y :=
    (Measure.ae_mem_finset_iff.mpr hX).mono fun y hy => Finset.mem_union_left Y hy
  have hη : ∀ᵐ y ∂ηA.mass, y ∈ X ∪ Y :=
    (Measure.ae_mem_finset_iff.mpr hY).mono fun y hy => Finset.mem_union_right X hy
  have he : ξA.mass = ηA.mass := by
    rw [Measure.ae_mem_finset_iff.mp hξ, Measure.ae_mem_finset_iff.mp hη]
    simp_rw [hsing]
  have hm := congrArg (fun μ : Measure ℝ => μ A) he
  simp only [ξA, ηA, restrict, Measure.restrict_apply_self] at hm
  change ⌊(ξ.mass A).toReal⌋₊ = ⌊(η.mass A).toReal⌋₊
  rw [hm]

/-- A rational closed interval within a neighborhood, still surrounding its center. -/
theorem exists_rational_Icc_mem_nhds_subset {y : ℝ} {U : Set ℝ} (hU : U ∈ 𝓝 y) :
    ∃ a b : ℚ, Icc (a : ℝ) (b : ℝ) ∈ 𝓝 y ∧ Icc (a : ℝ) (b : ℝ) ⊆ U := by
  obtain ⟨⟨l, r⟩, hlr, hsub⟩ := (nhds_basis_Ioo y).mem_iff.mp hU
  obtain ⟨a, hla, hay⟩ := exists_rat_btwn hlr.1
  obtain ⟨b, hyb, hbr⟩ := exists_rat_btwn hlr.2
  refine ⟨a, b, Icc_mem_nhds hay hyb, ?_⟩
  exact (Icc_subset_Ioo hla hbr).trans hsub

/-- Rational-window void observations determine the topological support. -/
theorem support_eq_of_rational_voids {ξ η : Configuration}
    (h : ∀ a b : ℚ, ξ.mass (Icc (a : ℝ) (b : ℝ)) = 0 ↔
      η.mass (Icc (a : ℝ) (b : ℝ)) = 0) : ξ.mass.support = η.mass.support := by
  have hsub (γ δ : Configuration)
      (hz : ∀ a b : ℚ, γ.mass (Icc (a : ℝ) (b : ℝ)) = 0 ↔
        δ.mass (Icc (a : ℝ) (b : ℝ)) = 0) : γ.mass.support ⊆ δ.mass.support := by
    intro y hy
    by_contra hn
    obtain ⟨U, hU, hU0⟩ := Measure.notMem_support_iff_exists.mp hn
    obtain ⟨a, b, hab, habU⟩ := exists_rational_Icc_mem_nhds_subset hU
    have hδ : δ.mass (Icc (a : ℝ) (b : ℝ)) = 0 := measure_mono_null habU hU0
    have hγ := (Measure.mem_support_iff_forall y).mp hy _ hab
    rw [(hz a b).mpr hδ] at hγ
    exact lt_irrefl _ hγ
  exact subset_antisymm (hsub ξ η h) (hsub η ξ fun a b => (h a b).symm)

/-- Void observations determine a simple configuration, without altering multiplicity in the type. -/
theorem eq_of_simple_rational_voids {ξ η : Configuration} (hξ : ξ.Simple) (hη : η.Simple)
    (h : ∀ a b : ℚ, ξ.mass (Icc (a : ℝ) (b : ℝ)) = 0 ↔
      η.mass (Icc (a : ℝ) (b : ℝ)) = 0) : ξ = η := by
  have hs := support_eq_of_rational_voids h
  apply ext_singletons
  intro y
  by_cases hy : y ∈ ξ.mass.support
  · have hy' : y ∈ η.mass.support := hs ▸ hy
    exact (le_antisymm (hξ y) (ξ.one_le_measure_singleton_of_mem_support hy)).trans
      (le_antisymm (hη y) (η.one_le_measure_singleton_of_mem_support hy')).symm
  · have hy' : y ∉ η.mass.support := hs ▸ hy
    obtain ⟨U, hU, hU0⟩ := Measure.notMem_support_iff_exists.mp hy
    obtain ⟨V, hV, hV0⟩ := Measure.notMem_support_iff_exists.mp hy'
    rw [measure_mono_null (singleton_subset_iff.mpr (mem_of_mem_nhds hU)) hU0,
      measure_mono_null (singleton_subset_iff.mpr (mem_of_mem_nhds hV)) hV0]

/-- True means that the rational closed window is empty. -/
def rationalVoidCode (ξ : Configuration) (a : ℚ × ℚ) : Bool :=
  decide (ξ.mass (Icc (a.1 : ℝ) (a.2 : ℝ)) = 0)

theorem measurable_rationalVoidCode : Measurable rationalVoidCode := by
  apply measurable_pi_iff.mpr
  intro a
  apply measurable_to_bool
  convert (measurable_configuration_mass_apply (A := Icc (a.1 : ℝ) (a.2 : ℝ)) measurableSet_Icc)
      (measurableSet_singleton (0 : ℝ≥0∞)) using 1
  ext ξ
  simp [rationalVoidCode]

theorem rationalVoidCode_injOn_simple : Set.InjOn rationalVoidCode {ξ | ξ.Simple} := by
  intro ξ hξ η hη he
  apply eq_of_simple_rational_voids hξ hη
  intro a b
  have hh := congrFun he (a, b)
  simpa [rationalVoidCode] using hh

end Configuration

/-- A finite family of coordinates is simultaneously true. -/
def trueCylinder {ι : Type*} (I : Finset ι) : Set (ι → Bool) :=
  {z | ∀ i ∈ I, z i = true}

theorem measurableSet_trueCylinder {ι : Type*} (I : Finset ι) :
    MeasurableSet (trueCylinder I) := by
  convert Finset.measurableSet_biInter I (fun i _ =>
    (measurable_pi_apply i) (measurableSet_singleton true)) using 1
  ext z
  simp [trueCylinder]

/-- The all-true cylinders form a determining pi-system for binary product laws. -/
theorem bool_product_law_eq_of_trueCylinders {ι : Type*}
    (μ ν : Measure (ι → Bool)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ I : Finset ι, μ (trueCylinder I) = ν (trueCylinder I)) : μ = ν := by
  let C : Set (Set (ι → Bool)) := range trueCylinder
  have hgen : (inferInstance : MeasurableSpace (ι → Bool)) = .generateFrom C := by
    apply le_antisymm
    · suffices hid : @Measurable (ι → Bool) (ι → Bool) (.generateFrom C) inferInstance id by
        simpa only [MeasurableSpace.comap_id] using hid.comap_le
      apply (@measurable_pi_iff (ι → Bool) ι (fun _ => Bool) (.generateFrom C)
        (fun _ => inferInstance) id).mpr
      intro i
      apply measurable_to_bool
      have hc : @MeasurableSet (ι → Bool) (.generateFrom C) (trueCylinder {i}) :=
        measurableSet_generateFrom (mem_range_self {i})
      convert hc using 1
      ext z
      simp [trueCylinder]
    · exact generateFrom_le fun A hA => by
        obtain ⟨I, rfl⟩ := hA
        exact measurableSet_trueCylinder I
  have hpi : IsPiSystem C := by
    rintro A ⟨I, rfl⟩ B ⟨J, rfl⟩ _
    refine ⟨I ∪ J, ?_⟩
    ext z
    simp only [trueCylinder, mem_ofPred_eq, Finset.mem_union, mem_inter_iff]
    aesop
  apply ext_of_generate_finite C hgen hpi
  · rintro A ⟨I, rfl⟩
    exact h I
  · simp

/-- Equality of code laws reflects to the original laws when the code is injective
on a common almost-sure predicate in a standard Borel space. -/
theorem measure_eq_of_ae_injective_code {E F : Type*} [MeasurableSpace E] [StandardBorelSpace E]
    [Nonempty E] [MeasurableSpace F] [CountablySeparated F]
    (μ ν : Measure E) (f : E → F) (hf : Measurable f) (A : Set E)
    (hA : Set.InjOn f A) (hμ : ∀ᵐ x ∂μ, x ∈ A) (hν : ∀ᵐ x ∂ν, x ∈ A)
    (hmap : μ.map f = ν.map f) : μ = ν := by
  obtain ⟨B, hAB, hB, hB0⟩ := exists_measurable_superset_of_null (ae_iff.mp hμ)
  obtain ⟨D, hAD, hD, hD0⟩ := exists_measurable_superset_of_null (ae_iff.mp hν)
  let G : Set E := Bᶜ ∪ Dᶜ
  have hG : MeasurableSet G := hB.compl.union hD.compl
  have hGA : G ⊆ A := by
    intro x hx
    rcases hx with hx | hx
    · exact not_not.mp fun hn => hx (hAB hn)
    · exact not_not.mp fun hn => hx (hAD hn)
  have hμG : ∀ᵐ x ∂μ, x ∈ G :=
    (show ∀ᵐ x ∂μ, x ∈ Bᶜ from compl_mem_ae_iff.mpr hB0).mono fun _ hx => Or.inl hx
  have hνG : ∀ᵐ x ∂ν, x ∈ G :=
    (show ∀ᵐ x ∂ν, x ∈ Dᶜ from compl_mem_ae_iff.mpr hD0).mono fun _ hx => Or.inr hx
  have : StandardBorelSpace G := hG.standardBorel
  have he : MeasurableEmbedding (fun x : G => f x) :=
    (hf.comp measurable_subtype_coe).measurableEmbedding (fun x y hxy =>
      Subtype.ext (hA (hGA x.property) (hGA y.property) hxy))
  obtain ⟨g, hg, hgf⟩ := he.exists_measurable_extend (g := fun x : G => (x : E))
    measurable_subtype_coe (fun _ => inferInstance)
  have hgfG (x : E) (hx : x ∈ G) : g (f x) = x := congrFun hgf ⟨x, hx⟩
  calc
    μ = μ.map (g ∘ f) := by
      exact ((Measure.map_congr (f := g ∘ f) (g := id)
        (hμG.mono fun x hx => hgfG x hx)).trans (Measure.map_id)).symm
    _ = (μ.map f).map g := (Measure.map_map hg hf).symm
    _ = (ν.map f).map g := by rw [hmap]
    _ = ν.map (g ∘ f) := Measure.map_map hg hf
    _ = ν := by
      exact (Measure.map_congr (f := g ∘ f) (g := id)
        (hνG.mono fun x hx => hgfG x hx)).trans (Measure.map_id)

/-- The countable rational void code for a finite configuration product. -/
def jointRationalVoidCode (J : Finset ℝ) (x : J → Configuration) (a : J × (ℚ × ℚ)) : Bool :=
  Configuration.rationalVoidCode (x a.1) a.2

theorem measurable_jointRationalVoidCode (J : Finset ℝ) : Measurable (jointRationalVoidCode J) :=
  measurable_pi_iff.mpr fun a => (measurable_pi_apply a.2).comp
    (Configuration.measurable_rationalVoidCode.comp (measurable_pi_apply a.1))

theorem jointRationalVoidCode_injOn_simple (J : Finset ℝ) :
    Set.InjOn (jointRationalVoidCode J) {x | ∀ t : J, (x t).Simple} := by
  intro x hx y hy he
  funext t
  apply Configuration.rationalVoidCode_injOn_simple (hx t) (hy t)
  funext a
  exact congrFun he (t, a)



theorem configuration_product_law_eq_of_joint_rational_voids (J : Finset ℝ)
    (μ ν : Measure (J → Configuration)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ x ∂μ, ∀ t : J, (x t).Simple) (hν : ∀ᵐ x ∂ν, ∀ t : J, (x t).Simple)
    (hvoid : ∀ I : Finset (J × (ℚ × ℚ)),
      μ {x | ∀ a ∈ I, (x a.1).mass (Icc (a.2.1 : ℝ) (a.2.2 : ℝ)) = 0} =
      ν {x | ∀ a ∈ I, (x a.1).mass (Icc (a.2.1 : ℝ) (a.2.2 : ℝ)) = 0}) : μ = ν := by
  let : Nonempty (J → Configuration) := ⟨fun _ => Configuration.ofTuple (n := 0) Fin.elim0⟩
  apply measure_eq_of_ae_injective_code μ ν (jointRationalVoidCode J)
    (measurable_jointRationalVoidCode J) {x | ∀ t : J, (x t).Simple}
    (jointRationalVoidCode_injOn_simple J) hμ hν
  apply bool_product_law_eq_of_trueCylinders
  intro I
  rw [Measure.map_apply (measurable_jointRationalVoidCode J) (measurableSet_trueCylinder I),
    Measure.map_apply (measurable_jointRationalVoidCode J) (measurableSet_trueCylinder I)]
  simpa only [trueCylinder, preimage_ofPred_eq, jointRationalVoidCode,
    Configuration.rationalVoidCode, decide_eq_true_eq] using hvoid I

end
end InfiniteDyson
