module

public import InfiniteDyson.FiniteDysonLawExistence
public import InfiniteDyson.FiniteDysonEntranceLimits
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

















@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal Topology Classical

namespace InfiniteDyson

noncomputable section

/-- One common increasing integer label set for every row of length n. -/
def finiteEntranceLabelEmbedding (n : ℕ) : Fin n ↪ ℤ :=
  ⟨fun k => (k.val : ℤ), fun _ _ hij => Fin.ext (Int.ofNat.inj hij)⟩

def finiteEntranceLabels (n : ℕ) : Finset ℤ := Finset.univ.map (finiteEntranceLabelEmbedding n)

/-- The finite tuple is extended by zero outside its common active labels. -/
def finiteEntranceRow {n : ℕ} (x : Fin n → ℝ) : ℤ → ℝ :=
  Function.extend (finiteEntranceLabelEmbedding n) x (fun _ => 0)

@[simp] theorem finiteEntranceRow_apply {n : ℕ} (x : Fin n → ℝ) (k : Fin n) :
    finiteEntranceRow x (finiteEntranceLabelEmbedding n k) = x k :=
  (finiteEntranceLabelEmbedding n).injective.extend_apply _ _ k

theorem finiteEntranceRow_monotone {n : ℕ} {x : Fin n → ℝ} (hx : Monotone x) :
    MonotoneOn (finiteEntranceRow x) (↑(finiteEntranceLabels n) : Set ℤ) := by
  intro i hi j hj hij
  change i ∈ Finset.univ.map (finiteEntranceLabelEmbedding n) at hi
  obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hi
  change j ∈ Finset.univ.map (finiteEntranceLabelEmbedding n) at hj
  obtain ⟨l, _, rfl⟩ := Finset.mem_map.mp hj
  rw [finiteEntranceRow_apply, finiteEntranceRow_apply]
  apply hx
  change (k.val : ℤ) ≤ l.val at hij
  exact_mod_cast hij

theorem finiteEntranceRow_strictMono {n : ℕ} {x : Fin n → ℝ} (hx : StrictMono x) :
    StrictMonoOn (finiteEntranceRow x) (↑(finiteEntranceLabels n) : Set ℤ) := by
  intro i hi j hj hij
  change i ∈ Finset.univ.map (finiteEntranceLabelEmbedding n) at hi
  obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hi
  change j ∈ Finset.univ.map (finiteEntranceLabelEmbedding n) at hj
  obtain ⟨l, _, rfl⟩ := Finset.mem_map.mp hj
  rw [finiteEntranceRow_apply, finiteEntranceRow_apply]
  apply hx
  change (k.val : ℤ) < l.val at hij
  exact_mod_cast hij

theorem finiteEntranceRow_countingMeasure {n : ℕ} (x : Fin n → ℝ) :
    countingMeasure (finiteEntranceLabels n) (finiteEntranceRow x) = (Configuration.ofTuple x).mass := by
  simp only [countingMeasure, finiteEntranceLabels, Finset.sum_map, finiteEntranceRow_apply]
  rfl

theorem finiteEntranceRow_tendsto {n : ℕ} {xs : ℕ → Fin n → ℝ} {x : Fin n → ℝ}
    (h : Tendsto xs atTop (𝓝 x)) : ∀ i ∈ finiteEntranceLabels n,
      Tendsto (fun N => finiteEntranceRow (xs N) i) atTop (𝓝 (finiteEntranceRow x i)) := by
  intro i hi
  change i ∈ Finset.univ.map (finiteEntranceLabelEmbedding n) at hi
  obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hi
  simpa only [finiteEntranceRow_apply] using (tendsto_pi_nhds.mp h k)

/-- Simplicity of a fixed tuple configuration forces distinct tuple coordinates. -/
theorem injective_of_simple_ofTuple {n : ℕ} {x : Fin n → ℝ} (hx : (Configuration.ofTuple x).Simple) :
    Function.Injective x := by
  intro i j hij
  let A := Finset.univ.filter (fun k : Fin n => x k ∈ ({x i} : Set ℝ))
  have hcard : A.card ≤ 1 := by
    have hm := hx (x i)
    rw [Configuration.ofTuple_mass_eq_card x (measurableSet_singleton _)] at hm
    exact_mod_cast hm
  apply Finset.card_le_one_iff.mp hcard
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hij]⟩

/-- The measurable configuration path associated with any fixed finite labelled process. -/
def finiteEntranceConfigurationPath {Ω : Type*} (I : Finset ℤ) (X : Particles Ω) :
    Ω → ℝ → Configuration := fun ω t =>
  finiteParticleConfiguration I (fun i => X i t.toNNReal ω)

theorem measurable_finiteEntranceConfigurationPath {Ω : Type*} [m : MeasurableSpace Ω]
    {F : Filtration Time m} {I : Finset ℤ} {X : Particles Ω}
    (hX : ∀ i ∈ I, Adapted F (X i)) : Measurable (finiteEntranceConfigurationPath I X) := by
  apply measurable_pi_iff.mpr
  intro t
  apply (Configuration.continuous_ofTuple I.card).measurable.comp
  exact Measurable.of_eval fun k =>
    ((hX (I.equivFin.symm k) (I.equivFin.symm k).property t.toNNReal).mono
      (F.le t.toNNReal) le_rfl)

 
theorem finiteSimpleDysonLaw_map_of_solution
    {μ : Measure CountableBrownianBasis.Sample} [IsProbabilityMeasure μ]
    {F : Filtration Time (inferInstance : MeasurableSpace CountableBrownianBasis.Sample)}
    {X : Particles CountableBrownianBasis.Sample} {I : Finset ℤ} {x : ℤ → ℝ}
    {ξ : Configuration} (hB : BrownianFamily μ F (fun i t ω => ω i t))
    (hx : StrictMonoOn x (↑I : Set ℤ)) (hξ : ξ.mass = countingMeasure I x)
    (hX : FiniteDysonSolution μ F (fun i t ω => ω i t) 2 I x X) :
    FiniteSimpleDysonLaw ξ (μ.map (finiteEntranceConfigurationPath I X)) := by
  have hf := measurable_finiteEntranceConfigurationPath hX.1
  refine ⟨(Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance,
    ξ.simple_of_ordered_countingMeasure I x hx hξ, I, x, hx, hξ,
    μ, inferInstance, F, X, finiteEntranceConfigurationPath I X, hB, hX, hf, ?_, ?_⟩
  · exact Eventually.of_forall fun ω t => by
      simpa only [finiteEntranceConfigurationPath, Real.toNNReal_coe] using
        finiteParticleConfiguration_mass I (fun i => X i t ω)
  · intro J _
    rfl

/-- The time-zero configuration is literal, including all original multiplicities. -/
theorem ae_finiteEntranceConfigurationPath_initial {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {I : Finset ℤ} {x : ℤ → ℝ} {X : Particles Ω} {ξ : Configuration}
    (hξ : ξ.mass = countingMeasure I x)
    (h0 : ∀ᵐ ω ∂μ, ∀ i, X i 0 ω = x i) :
    ∀ᵐ ω ∂μ, finiteEntranceConfigurationPath I X ω 0 = ξ := by
  filter_upwards [h0] with ω hω
  apply Configuration.ext_mass
  rw [show (finiteEntranceConfigurationPath I X ω 0).mass = countingMeasure I (fun i => X i 0 ω) by
    simpa only [finiteEntranceConfigurationPath, Real.toNNReal_zero] using
      finiteParticleConfiguration_mass I (fun i => X i 0 ω), hξ]
  simp only [hω]



theorem ae_tendsto_finiteEntranceConfigurationPath {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {I : Finset ℤ} {XN : ℕ → Particles Ω} {X : Particles Ω}
    (h : ∀ᵐ ω ∂μ, ∀ i ∈ I, ∀ t : Time,
      Tendsto (fun N => XN N i t ω) atTop (𝓝 (X i t ω))) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ,
      Tendsto (fun N => finiteEntranceConfigurationPath I (XN N) ω t) atTop
        (𝓝 (finiteEntranceConfigurationPath I X ω t)) := by
  filter_upwards [h] with ω hω t
  apply (Configuration.continuous_ofTuple I.card).continuousAt.tendsto.comp
  apply tendsto_pi_nhds.mpr
  intro k
  exact hω (I.equivFin.symm k) (I.equivFin.symm k).property t.toNNReal

/-- Equality on the active labels gives equality of the full configuration path pushforwards. -/
theorem ae_eq_finiteEntranceConfigurationPath {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {I : Finset ℤ} {X Y : Particles Ω}
    (h : ∀ᵐ ω ∂μ, ∀ i ∈ I, ∀ t : Time, X i t ω = Y i t ω) :
    finiteEntranceConfigurationPath I X =ᵐ[μ] finiteEntranceConfigurationPath I Y := by
  filter_upwards [h] with ω hω
  funext t
  apply Configuration.ext_mass
  rw [show (finiteEntranceConfigurationPath I X ω t).mass =
      countingMeasure I (fun i => X i t.toNNReal ω) from finiteParticleConfiguration_mass _ _,
    show (finiteEntranceConfigurationPath I Y ω t).mass =
      countingMeasure I (fun i => Y i t.toNNReal ω) from finiteParticleConfiguration_mass _ _]
  apply Finset.sum_congr rfl
  intro i hi
  exact congrArg Measure.dirac (hω i hi t.toNNReal)



theorem marginalsConverge_maps_of_ae_tendsto {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {fN : ℕ → Ω → ℝ → Configuration}
    {f : Ω → ℝ → Configuration} (hN : ∀ N, Measurable (fN N)) (hf : Measurable f)
    {S : Set ℝ} (h : ∀ᵐ ω ∂μ, ∀ t ∈ S,
      Tendsto (fun N => fN N ω t) atTop (𝓝 (f ω t))) :
    MarginalsConverge atTop S (fun N => μ.map (fN N)) (μ.map f) := by
  intro J hJ φ
  let res : (ℝ → Configuration) → J → Configuration := fun η j => η j
  have hmres : Measurable res := Measurable.of_eval (fun j => measurable_pi_apply (j : ℝ))
  have hmN (N : ℕ) : Measurable (res ∘ fN N) := hmres.comp (hN N)
  have hmf : Measurable (res ∘ f) := hmres.comp hf
  have heN (N : ℕ) : marginals J (μ.map (fN N)) = μ.map (res ∘ fN N) :=
    Measure.map_map hmres (hN N)
  have hef : marginals J (μ.map f) = μ.map (res ∘ f) := Measure.map_map hmres hf
  simp_rw [heN, hef, integral_map (hmN _).aemeasurable φ.continuous.measurable.aestronglyMeasurable]
  rw [integral_map hmf.aemeasurable φ.continuous.measurable.aestronglyMeasurable]
  apply tendsto_integral_of_dominated_convergence (fun _ => ‖φ‖)
  · intro N
    exact (φ.continuous.measurable.comp (hmN N)).aestronglyMeasurable
  · exact integrable_const _
  · intro N
    exact Eventually.of_forall (fun ω => φ.norm_coe_le_norm _)
  · filter_upwards [h] with ω hω
    apply φ.continuous.continuousAt.tendsto.comp
    apply tendsto_pi_nhds.mpr
    intro j
    exact hω j (hJ j.property)

/-- Every simple-law approximation converges to the same fixed common-driver entrance push.
Only the displayed simple-law FDD uniqueness premise is used to replace its chosen laws. -/
theorem finiteEntrance_marginalsConverge_of_simple_unique
    (hUnique : ∀ (ξ : Configuration) (P Q : ConfigurationLaw),
      FiniteSimpleDysonLaw ξ P → FiniteSimpleDysonLaw ξ Q → SameLawOn (Ici 0) P Q)
    {μ : Measure CountableBrownianBasis.Sample} [IsProbabilityMeasure μ]
    {F : Filtration Time (inferInstance : MeasurableSpace CountableBrownianBasis.Sample)}
    (hB : BrownianFamily μ F (fun i t ω => ω i t))
    {n : ℕ} {x : Fin n → ℝ} (hx : Monotone x)
    {x₀N : ℕ → ℤ → ℝ} {X₀N : ℕ → Particles CountableBrownianBasis.Sample}
    (hX₀ : ∀ N, FiniteDysonSolution μ F (fun i t ω => ω i t) 2
      (finiteEntranceLabels n) (x₀N N) (X₀N N))
    (hx₀ : ∀ i ∈ finiteEntranceLabels n, Tendsto (fun N => x₀N N i) atTop (𝓝 (finiteEntranceRow x i)))
    {ξN : ℕ → Configuration} {PN : ℕ → ConfigurationLaw}
    (hN : ∀ N, HasCardinality (ξN N) n ∧ FiniteSimpleDysonLaw (ξN N) (PN N))
    (hlim : Tendsto ξN atTop (𝓝 (Configuration.ofTuple x))) :
    MarginalsConverge atTop (Ioi 0) PN
      (μ.map (finiteEntranceConfigurationPath (finiteEntranceLabels n)
        (finiteLabelEntrance (finiteEntranceLabels n) (finiteEntranceRow x) X₀N))) := by
  obtain ⟨y, ys, hy, hyeq, hys, hyt⟩ := Configuration.exists_tendsto_monotoneTuples_of_fixed_cardinality
    hlim (Configuration.hasCardinality_ofTuple x) (fun N => (hN N).1)
  have hyx : y = x := Configuration.ofTuple_inj_of_monotone hy hx hyeq
  subst y
  have hstrict (N : ℕ) : StrictMono (ys N) := by
    apply (hys N).1.strictMono_of_injective
    apply injective_of_simple_ofTuple
    rw [(hys N).2]
    exact (hN N).2.2.1
  choose YN hYN using fun N => exists_finite_strong_dyson hB
    (finiteEntranceLabels n) 2 (by norm_num) (finiteEntranceRow (ys N))
    (finiteEntranceRow_strictMono (hstrict N))
  have hyrow := finiteEntranceRow_tendsto hyt
  have hU := ae_finiteLabelEntrance_uniform (by norm_num : (0 : ℝ) ≤ 2)
    (fun N => (hYN N).1) hyrow
  have hEq := ae_finiteLabelEntrance_eq_of_common_driver (by norm_num : (0 : ℝ) ≤ 2)
    hX₀ hx₀ (fun N => (hYN N).1) hyrow
  have hpoint : ∀ᵐ ω ∂μ, ∀ i ∈ finiteEntranceLabels n, ∀ t : Time,
      Tendsto (fun N => YN N i t ω) atTop
        (𝓝 (finiteLabelEntrance (finiteEntranceLabels n) (finiteEntranceRow x) X₀N i t ω)) := by
    filter_upwards [hU, hEq] with ω hω he i hi t
    rw [he i t]
    exact (hω i hi).1.tendsto_at t
  have hfN (N : ℕ) : Measurable (finiteEntranceConfigurationPath (finiteEntranceLabels n) (YN N)) :=
    measurable_finiteEntranceConfigurationPath (hYN N).1.1
  have hf : Measurable (finiteEntranceConfigurationPath (finiteEntranceLabels n)
      (finiteLabelEntrance (finiteEntranceLabels n) (finiteEntranceRow x) X₀N)) :=
    measurable_finiteEntranceConfigurationPath (fun i _ => finiteLabelEntrance_adapted hX₀ i)
  have hweak := marginalsConverge_maps_of_ae_tendsto hfN hf (S := Ioi 0)
    ((ae_tendsto_finiteEntranceConfigurationPath hpoint).mono (fun ω hω t _ => hω t))
  have hLaw (N : ℕ) : FiniteSimpleDysonLaw (ξN N)
      (μ.map (finiteEntranceConfigurationPath (finiteEntranceLabels n) (YN N))) := by
    apply finiteSimpleDysonLaw_map_of_solution hB (finiteEntranceRow_strictMono (hstrict N))
      _ (hYN N).1
    rw [← (hys N).2]
    exact (finiteEntranceRow_countingMeasure _).symm
  intro J hJ φ
  have he (N : ℕ) := hUnique (ξN N) (PN N)
    (μ.map (finiteEntranceConfigurationPath (finiteEntranceLabels n) (YN N))) (hN N).2 (hLaw N)
    J (fun t ht => le_of_lt (hJ ht))
  simpa only [he] using hweak J hJ φ



theorem exists_finiteDysonLaw_of_hasCardinality_of_simple_unique
    (hUnique : ∀ (ξ : Configuration) (P Q : ConfigurationLaw),
      FiniteSimpleDysonLaw ξ P → FiniteSimpleDysonLaw ξ Q → SameLawOn (Ici 0) P Q)
    (ξ : Configuration) {n : ℕ} (hn : HasCardinality ξ n) :
    ∃ P : ConfigurationLaw, FiniteDysonLaw ξ P := by
  obtain ⟨x, hx, hrep⟩ := Configuration.exists_monotoneTuple_of_hasCardinality hn
  let I := finiteEntranceLabels n
  let z := finiteEntranceRow x
  let μ := CountableBrownianBasis.productMeasure scalarWienerLaw
  let F := CountableBrownianBasis.jointFiltration
  have hB : BrownianFamily μ F (fun i t ω => ω i t) := scalarWienerLaw_countableBrownianFamily
  have hmass : ξ.mass = countingMeasure I z := by
    rw [← hrep]
    exact (finiteEntranceRow_countingMeasure x).symm
  obtain ⟨zN, hzN, hzlim⟩ := exists_strictRow_approximation (finiteEntranceRow_monotone hx)
  choose XN hXN using fun N => exists_finite_strong_dyson hB I 2 (by norm_num) (zN N) (hzN N)
  have hsol : ∀ N, FiniteDysonSolution μ F (fun i t ω => ω i t) 2 I (zN N) (XN N) :=
    fun N => (hXN N).1
  let X := finiteLabelEntrance I z XN
  let f := finiteEntranceConfigurationPath I X
  have hf : Measurable f :=
    measurable_finiteEntranceConfigurationPath (fun i _ => finiteLabelEntrance_adapted hsol i)
  let P : ConfigurationLaw := μ.map f
  have hP : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  have hzero : ∀ᵐ η ∂P, η 0 = ξ := by
    have h0 := ae_finiteLabelEntrance_initial hB (by norm_num : (0 : ℝ) ≤ 2) hsol hzlim
    have hpath := ae_finiteEntranceConfigurationPath_initial hmass h0
    apply (ae_map_iff hf.aemeasurable ?_).mpr hpath
    exact measurableSet_eq_fun (measurable_pi_apply 0) measurable_const
  have hsimple : ξ.Simple → FiniteSimpleDysonLaw ξ P := by
    intro hs
    have hxstrict : StrictMono x := by
      apply hx.strictMono_of_injective
      apply injective_of_simple_ofTuple
      rw [hrep]
      exact hs
    have hzstrict : StrictMonoOn z (↑I : Set ℤ) := finiteEntranceRow_strictMono hxstrict
    obtain ⟨Y, hY, _hStrong⟩ := exists_finite_strong_dyson hB I 2 (by norm_num) z hzstrict
    have hconst : ∀ i ∈ I, Tendsto (fun _ : ℕ => z i) atTop (𝓝 (z i)) :=
      fun _ _ => tendsto_const_nhds
    have heq := ae_finiteLabelEntrance_eq_of_common_driver (by norm_num : (0 : ℝ) ≤ 2)
      hsol hzlim (fun _ : ℕ => hY) hconst
    have hlim (i : ℤ) (hi : i ∈ I) (t : Time) (ω : CountableBrownianBasis.Sample) :
        finiteLabelEntrance I z (fun _ : ℕ => Y) i t ω = Y i t ω := by
      simp only [finiteLabelEntrance, ite_eq_left hi]
      exact (tendsto_const_nhds : Tendsto (fun _ : ℕ => Y i t ω) atTop (𝓝 (Y i t ω))).limUnder_eq
    have hpaths : f =ᵐ[μ] finiteEntranceConfigurationPath I Y := by
      apply ae_eq_finiteEntranceConfigurationPath
      filter_upwards [heq] with ω hω i hi t
      exact (hω i t).trans (hlim i hi t ω)
    have hmaps : P = μ.map (finiteEntranceConfigurationPath I Y) := Measure.map_congr hpaths
    rw [hmaps]
    exact finiteSimpleDysonLaw_map_of_solution hB hzstrict hmass hY
  refine ⟨P, hP, hzero, n, hn, hsimple, exists_finiteSimpleDysonLaw_approximation hn, ?_⟩
  intro ξN PN hN hlim
  have hlim' : Tendsto ξN atTop (𝓝 (Configuration.ofTuple x)) := by simpa only [hrep] using hlim
  exact finiteEntrance_marginalsConverge_of_simple_unique hUnique hB hx hsol hzlim hN hlim'

 
theorem exists_finiteDysonLaw_of_simple_unique
    (hUnique : ∀ (ξ : Configuration) (P Q : ConfigurationLaw),
      FiniteSimpleDysonLaw ξ P → FiniteSimpleDysonLaw ξ Q → SameLawOn (Ici 0) P Q)
    (ξ : Configuration) [IsFiniteMeasure ξ.mass] : ∃ P : ConfigurationLaw, FiniteDysonLaw ξ P := by
  obtain ⟨n, hn⟩ := ξ.exists_hasCardinality_of_isFiniteMeasure
  exact exists_finiteDysonLaw_of_hasCardinality_of_simple_unique hUnique ξ hn

end
end InfiniteDyson
