module

public import InfiniteDyson.RestartNaturalTruncations

/-! Measurable transition tests for the restart argument in Definition 6.6. -/

@[expose] public section

noncomputable section

open Set Filter Function MeasureTheory ProbabilityTheory Topology TopologicalSpace
open InterlacingDiffusions
open scoped BigOperators Classical ENNReal NNReal Topology BoundedContinuousFunction

namespace InfiniteDyson

/-- Natural ordered representatives include repeated finite starts. -/
abbrev MonotoneFiniteTuple (n : ℕ) := {x : Fin n → ℝ // Monotone x}

private theorem isClosed_monotoneTuples (n : ℕ) : IsClosed {x : Fin n → ℝ | Monotone x} := by
  have he : {x : Fin n → ℝ | Monotone x} =
      ⋂ i : Fin n, ⋂ j : Fin n, ⋂ _ : i ≤ j, {x : Fin n → ℝ | x i ≤ x j} := by
    ext x
    simp only [mem_ofPred_eq, mem_iInter, Monotone]
  rw [he]
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_le (continuous_apply i) (continuous_apply j)

theorem measurableEmbedding_monotoneTupleConfiguration (n : ℕ) :
    MeasurableEmbedding (fun y : MonotoneFiniteTuple n => Configuration.ofTuple y.val) := by
  let : StandardBorelSpace (MonotoneFiniteTuple n) := (isClosed_monotoneTuples n).measurableSet.standardBorel
  apply ((Configuration.continuous_ofTuple n).comp continuous_subtype_val).measurable.measurableEmbedding
  intro y z hyz
  exact Subtype.ext (Configuration.ofTuple_inj_of_monotone y.property z.property hyz)

private def strictifyMonotoneTuple {n : ℕ} (N : ℕ) (y : MonotoneFiniteTuple n) : StrictY n :=
  ⟨fun i => y.val i + (1 / ((N : ℝ) + 1)) * (i.val : ℝ), by
    intro i j hij
    apply add_lt_add_of_le_of_lt (y.property hij.le)
    apply mul_lt_mul_of_pos_left
    · exact_mod_cast hij
    · positivity⟩

private theorem measurable_strictifyMonotoneTuple {n : ℕ} (N : ℕ) :
    Measurable (@strictifyMonotoneTuple n N) := by
  apply Measurable.subtype_mk
  apply measurable_pi_iff.mpr
  intro i
  exact ((measurable_pi_apply i).comp measurable_subtype_coe).add_const _

private theorem tendsto_strictifyMonotoneTuple {n : ℕ} (y : MonotoneFiniteTuple n) :
    Tendsto (fun N => (strictifyMonotoneTuple N y).val) atTop (𝓝 y.val) := by
  apply tendsto_pi_nhds.mpr
  intro i
  have h := tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (i.val : ℝ)
  simpa only [strictifyMonotoneTuple, zero_mul, add_zero] using
    (tendsto_const_nhds (x := y.val i)).add h

theorem MarginalsConverge.tendsto_integral_single_time
    {PN : ℕ → ConfigurationLaw} {P : ConfigurationLaw} {S : Set ℝ} {t : ℝ}
    (h : MarginalsConverge atTop S PN P) (ht : t ∈ S) (φ : Configuration →ᵇ ℝ) :
    Tendsto (fun N => ∫ x, φ (x t) ∂PN N) atTop (𝓝 (∫ x, φ (x t) ∂P)) := by
  let J : Finset ℝ := {t}
  let j : J := ⟨t, Finset.mem_singleton_self t⟩
  let f : (J → Configuration) →ᵇ ℝ := φ.compContinuous ⟨fun x => x j, continuous_apply _⟩
  have hMap : Measurable (fun x : ℝ → Configuration => fun j : J => x j) :=
    measurable_pi_iff.mpr fun j => measurable_pi_apply (j : ℝ)
  have he (Q : ConfigurationLaw) : (∫ y, f y ∂marginals J Q) = ∫ x, φ (x t) ∂Q := by
    unfold marginals
    rw [integral_map hMap.aemeasurable f.continuous.measurable.aestronglyMeasurable]
    rfl
  simpa only [he] using h J (by simpa [J, Set.singleton_subset_iff] using ht) f

/-- Strict-start transition tests with the exact finite-law identity extend
measurably across all repeated finite starts. The limit at a repeated row
is determined by its actual universal entrance law. -/
theorem exists_measurable_finiteDysonTransition_of_strict {t : Time} (ht : 0 < t)
    (φ : Configuration →ᵇ ℝ)
    (T : (n : ℕ) → StrictY n → ℝ) (hT : ∀ n, Measurable (T n))
    (hStrict : ∀ (n : ℕ) (y : StrictY n) (P : ConfigurationLaw),
      FiniteDysonLaw (Configuration.ofTuple y.val) P →
        T n y = ∫ x, φ (x t) ∂P) :
    ∃ F : Configuration → ℝ, Measurable F ∧
      ∀ ξ P, FiniteDysonLaw ξ P → F ξ = ∫ x, φ (x t) ∂P := by
  let G (n : ℕ) (y : MonotoneFiniteTuple n) :=
    limUnder atTop (fun N => T n (strictifyMonotoneTuple N y))
  have hG (n : ℕ) (y : MonotoneFiniteTuple n) (P : ConfigurationLaw)
      (hP : FiniteDysonLaw (Configuration.ofTuple y.val) P) :
      Tendsto (fun N => T n (strictifyMonotoneTuple N y)) atTop
        (𝓝 (∫ x, φ (x t) ∂P)) := by
    let ξN (N : ℕ) := Configuration.ofTuple (strictifyMonotoneTuple N y).val
    have hcard (N : ℕ) : HasCardinality (ξN N) n := Configuration.hasCardinality_ofTuple _
    have hSimple (N : ℕ) : (ξN N).Simple :=
      Configuration.simple_ofTuple_of_injective (strictifyMonotoneTuple N y).property.injective
    have hP0 (N : ℕ) : ∃ Q : ConfigurationLaw, FiniteDysonLaw (ξN N) Q := by
      have : IsFiniteMeasure (ξN N).mass := ⟨by rw [hcard N]; exact ENNReal.natCast_lt_top _⟩
      exact exists_finiteDysonLaw_of_finite_mass (ξN N)
    choose PN hPN using hP0
    obtain ⟨k, hk, _, _, hlim⟩ := hP.2.2
    have hkn : k = n := by
      exact_mod_cast hk.symm.trans (Configuration.hasCardinality_ofTuple y.val)
    subst k
    have hξ : Tendsto ξN atTop (𝓝 (Configuration.ofTuple y.val)) :=
      (Configuration.continuous_ofTuple n).continuousAt.tendsto.comp (tendsto_strictifyMonotoneTuple y)
    have hconv := hlim ξN PN (fun N =>
      ⟨hcard N, (hPN N).2.2.choose_spec.2.1 (hSimple N)⟩) hξ
    have htr := hconv.tendsto_integral_single_time (t := (t : ℝ)) (by exact_mod_cast ht) φ
    simpa only [← hStrict n (strictifyMonotoneTuple _ y) _ (hPN _)] using htr
  have hGm (n : ℕ) : Measurable (G n) := by
    apply measurable_of_tendsto_metrizable (fun N => (hT n).comp (measurable_strictifyMonotoneTuple N))
    apply tendsto_pi_nhds.mpr
    intro y
    have : IsFiniteMeasure (Configuration.ofTuple y.val).mass := ⟨by
      rw [Configuration.hasCardinality_ofTuple y.val]
      exact ENNReal.natCast_lt_top _⟩
    obtain ⟨P, hP⟩ := exists_finiteDysonLaw_of_finite_mass (Configuration.ofTuple y.val)
    have hl := hG n y P hP
    rwa [show G n y = ∫ x, φ (x t) ∂P from hl.limUnder_eq]
  have hex (n : ℕ) :
      ∃ E : Configuration → ℝ, Measurable E ∧
        ∀ y : MonotoneFiniteTuple n, E (Configuration.ofTuple y.val) = G n y := by
    let e := fun y : MonotoneFiniteTuple n => Configuration.ofTuple y.val
    refine ⟨extend e (G n) (fun _ => 0), ?_, ?_⟩
    · exact (measurableEmbedding_monotoneTupleConfiguration n).measurable_extend
        (hGm n) measurable_const
    · exact (measurableEmbedding_monotoneTupleConfiguration n).injective.extend_apply _ _
  choose E hE using hex
  let F (ξ : Configuration) := E (ξ.count univ) ξ
  have hF : Measurable F := by
    intro A hA
    have he : F ⁻¹' A = ⋃ n : ℕ, ({ξ | ξ.count univ = n} ∩ E n ⁻¹' A) := by
      ext ξ
      simp only [F, mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
      exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨_, hn, h⟩ => hn.symm ▸ h⟩
    rw [he]
    exact MeasurableSet.iUnion fun n =>
      (measurableSet_eq_fun (Configuration.measurable_count MeasurableSet.univ)
        measurable_const).inter ((hE n).1 hA)
  refine ⟨F, hF, ?_⟩
  intro ξ P hP
  obtain ⟨n, hn, _, _, _⟩ := hP.2.2
  obtain ⟨y, hy, hξ⟩ := Configuration.exists_monotoneTuple_of_hasCardinality hn
  have hcount : ξ.count univ = n := by
    unfold Configuration.count
    rw [hn, ENNReal.toReal_natCast, Nat.floor_natCast]
  change E (ξ.count univ) ξ = _
  rw [hcount, ← hξ, (hE n).2 ⟨y, hy⟩]
  exact (hG n ⟨y, hy⟩ P (hξ.symm ▸ hP)).limUnder_eq

theorem measurable_configuration_restrict {A : Set ℝ} (hA : MeasurableSet A) :
    Measurable (fun ξ : Configuration => ξ.restrict A hA) := by
  apply measurable_configuration_iff_evaluations.mpr
  intro B hB
  change Measurable (fun ξ : Configuration => (ξ.mass.restrict A) B)
  simp only [Measure.restrict_apply hB]
  exact measurable_configuration_mass_apply (hB.inter hA)

/-- Finite configurations are exactly recovered by sufficiently large integer
closed cutoffs, including the case of repeated atoms. -/
theorem Configuration.eventually_restrict_integerWindow_eq_of_hasCardinality
    (ξ : Configuration) {n : ℕ} (hn : HasCardinality ξ n) :
    ∀ᶠ N : ℕ in atTop, ξ.restrict (Icc (-(N : ℝ)) (N : ℝ)) measurableSet_Icc = ξ := by
  obtain ⟨y, _, hy⟩ := Configuration.exists_monotoneTuple_of_hasCardinality hn
  have hMass : ξ.mass = ∑ i, Measure.dirac (y i) := by
    rw [← hy]
    rfl
  obtain ⟨K, hK⟩ := exists_nat_gt (∑ i, |y i|)
  filter_upwards [eventually_ge_atTop K] with N hN
  let W := Icc (-(N : ℝ)) (N : ℝ)
  have hW (i : Fin n) : y i ∈ W := by
    apply abs_le.mp
    exact (Finset.single_le_sum (fun j _ => abs_nonneg (y j)) (Finset.mem_univ i)).trans
      (hK.le.trans (by exact_mod_cast hN))
  apply Configuration.ext_mass
  change ξ.mass.restrict W = ξ.mass
  apply Measure.restrict_eq_self_of_ae_mem
  rw [ae_iff]
  change ξ.mass Wᶜ = 0
  rw [hMass, Measure.finsetSum_apply]
  exact Finset.sum_eq_zero (fun i _ => by simp [Measure.dirac_apply, hW i])

/-- The natural transition is the Borel limit of the finite-start transition
tests. It agrees with every finite Dyson law on finite initial configurations. -/
theorem TheoremAConstruction.exists_measurable_naturalTransition_of_finiteBorel
    {Xi : DysonFamily} (hXi : TheoremAConstruction Xi)
    (hFin : ∀ (t : Time), 0 < t → ∀ φ : Configuration →ᵇ ℝ,
      ∃ F : Configuration → ℝ, Measurable F ∧
        ∀ ξ P, FiniteDysonLaw ξ P → F ξ = ∫ x, φ (x t) ∂P) :
    ∃ transition : ℝ → (Configuration →ᵇ ℝ) → Configuration → ℝ,
      (∀ t > 0, ∀ φ, Measurable (transition t φ)) ∧
      (∀ t > 0, ∀ φ (η : Configuration) (b : ℝ) (v : ExtendedInitial b),
        NaturalData η v → transition t φ η = ∫ x, φ (x t) ∂Xi b v) ∧
      (∀ t > 0, ∀ φ ξ P, FiniteDysonLaw ξ P → transition t φ ξ = ∫ x, φ (x t) ∂P) := by
  let G (t : ℝ) (φ : Configuration →ᵇ ℝ) : Configuration → ℝ :=
    if ht : 0 < t then Classical.choose (hFin t.toNNReal (Real.toNNReal_pos.mpr ht) φ)
    else fun _ => 0
  let Gm (t : ℝ) (φ : Configuration →ᵇ ℝ) (N : ℕ) (ξ : Configuration) :=
    G t φ (ξ.restrict (Icc (-(N : ℝ)) (N : ℝ)) measurableSet_Icc)
  let transition (t : ℝ) (φ : Configuration →ᵇ ℝ) (ξ : Configuration) :=
    limUnder atTop (fun N => Gm t φ N ξ)
  have hG (t : ℝ) (ht : 0 < t) (φ : Configuration →ᵇ ℝ) :
      Measurable (G t φ) ∧ ∀ ξ P, FiniteDysonLaw ξ P → G t φ ξ = ∫ x, φ (x t) ∂P := by
    have h := Classical.choose_spec (hFin t.toNNReal (Real.toNNReal_pos.mpr ht) φ)
    simpa only [G, dite_eq_left ht, Real.coe_toNNReal t ht.le] using h
  have hLim (t : ℝ) (ht : 0 < t) (φ : Configuration →ᵇ ℝ) (ξ : Configuration)
      (b : ℝ) (v : ExtendedInitial b) (h : NaturalData ξ v) :
      Tendsto (fun N => Gm t φ N ξ) atTop (𝓝 (∫ x, φ (x t) ∂Xi b v)) := by
    obtain ⟨k, hk⟩ := exists_nat_gt b
    let N (n : ℕ) := n + k
    have hN (n : ℕ) : b < (N n : ℝ) := hk.trans_le
      (by dsimp [N]; exact_mod_cast Nat.le_add_left k n)
    obtain ⟨vN, hvN, hvLim⟩ := h.exists_closedTruncations_natural_and_converge
      (tendsto_add_atTop_nat k) hN
    have hconv := ((hXi b h.1.1 v).2.2.2 vN hvLim).2.tendsto_integral_single_time
      (t := t) (by rw [h.times_eq_positive]; exact ht) φ
    apply (tendsto_add_atTop_iff_nat k).mp
    apply hconv.congr'
    filter_upwards with n
    let ξN := ξ.restrict (Icc (-(N n : ℝ)) (N n : ℝ)) measurableSet_Icc
    have hfin : IsFiniteMeasure ξN.mass := by
      let : IsLocallyFiniteMeasure ξ.mass := ξ.locallyFinite
      refine ⟨?_⟩
      change (ξ.mass.restrict (Icc (-(N n : ℝ)) (N n : ℝ))) univ < ⊤
      rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
      exact isCompact_Icc.measure_lt_top
    obtain ⟨P, hP, hEq⟩ := hXi.sameLawOn_finiteNatural (hvN n) hfin
    change (∫ x, φ (x t) ∂Xi b (vN n)) = G t φ ξN
    rw [(hG t ht φ).2 ξN P hP]
    let τ : Fin 1 → ℝ := fun _ => t
    let f (x : Fin 1 → Configuration) : ℂ := φ (x 0)
    have hfm : Measurable f := Complex.continuous_ofReal.measurable.comp
      (φ.continuous.measurable.comp (measurable_pi_apply (0 : Fin 1)))
    have eqC := hEq.integral_configuration_grid τ (fun _ => ht) f hfm
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal, ← integral_complex_ofReal]
    exact eqC
  refine ⟨transition, ?_, ?_, ?_⟩
  · intro t ht φ
    exact (StronglyMeasurable.limUnder (l := atTop) (f := fun N => Gm t φ N)
      (fun N => ((hG t ht φ).1.comp
        (measurable_configuration_restrict measurableSet_Icc)).stronglyMeasurable)).measurable
  · intro t ht φ ξ b v h
    exact (hLim t ht φ ξ b v h).limUnder_eq
  · intro t ht φ ξ P hP
    obtain ⟨n, hn, _, _, _⟩ := hP.2.2
    have hh : Tendsto (fun N => Gm t φ N ξ) atTop (𝓝 (G t φ ξ)) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [ξ.eventually_restrict_integerWindow_eq_of_hasCardinality hn] with N hN
      exact congrArg (G t φ) hN.symm
    exact hh.limUnder_eq.trans ((hG t ht φ).2 ξ P hP)

end InfiniteDyson
