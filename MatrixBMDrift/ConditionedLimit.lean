module

public import MatrixBMDrift.Conditioned
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.Topology.Instances.EReal.Lemmas
public import InterlacingDiffusions.Stochastic.RandomInitialDriverTiltStrictSupport

/-! The asymptotic-ordering and infinite-horizon reductions in Proposition 3.1.
Pairwise ordering controls the complement of the full endpoint chamber by a finite union.
Compact-horizon open-state measurability detects boundary contacts between observations,
and continuity from above then identifies eternal survival with the finite-horizon limit. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace MatrixBMDrift

/-- Every two distinct coordinates of the independent path law have the required product law. -/
theorem independentLaw_pair_map {n : ℕ} (laws : Fin n → ℝ → Measure RealPath)
    (x : Row n) [∀ i, IsProbabilityMeasure (laws i (x i))]
    {i j : Fin n} (hij : i ≠ j) :
    (independentLaw laws x).map (fun w => (w i, w j)) =
      (laws i (x i)).prod (laws j (x j)) := by
  have hInd := iIndepFun_pi (μ := fun i => laws i (x i))
    (X := fun _ => id) (fun _ => aemeasurable_id)
  have h := (hInd.indepFun hij).map_prod_eq_prod_map_map
    (measurable_pi_apply i).aemeasurable (measurable_pi_apply j).aemeasurable
  simpa only [id_eq, (measurePreserving_eval (fun i => laws i (x i)) i).map_eq,
    (measurePreserving_eval (fun i => laws i (x i)) j).map_eq, independentLaw] using h

theorem independentLaw_pair_lt {n : ℕ} (laws : Fin n → ℝ → Measure RealPath)
    (x : Row n) [∀ i, IsProbabilityMeasure (laws i (x i))]
    {i j : Fin n} (hij : i ≠ j) (t : Time) :
    independentLaw laws x {w | observe t w i < observe t w j} =
      ((laws i (x i)).prod (laws j (x j))) {w | w.1.val t < w.2.val t} := by
  rw [← independentLaw_pair_map laws x hij]
  rw [Measure.map_apply ((measurable_pi_apply i).prodMk (measurable_pi_apply j))]
  · rfl
  · exact measurableSet_lt
      ((measurable_pi_apply t).comp (measurable_subtype_coe.comp measurable_fst))
      ((measurable_pi_apply t).comp (measurable_subtype_coe.comp measurable_snd))

theorem measurable_observe {n : ℕ} (t : Time) : Measurable (observe (n := n) t) := by
  exact Measurable.of_eval fun i =>
    (measurable_pi_apply t).comp (measurable_subtype_coe.comp (measurable_pi_apply i))

theorem continuous_observe {n : ℕ} (w : EnsemblePath n) :
    Continuous (fun t => observe t w) := by
  exact continuous_pi fun i => (w i).property

theorem DiffusionFamily.IsAdmissibleAt.isProbabilityMeasure {D : DiffusionFamily}
    {rate x : ℝ} (hD : D.IsAdmissibleAt rate) (hx : x ∈ D.interval) :
    IsProbabilityMeasure (D.paths rate x) :=
  (hD.2.2.2 x hx).2.1.1

theorem independentLaw_isProbabilityMeasure {n : ℕ} {D : DiffusionFamily} {rate x : Row n}
    (hD : D.IsAdmissible) (hr : ∀ i, 0 ≤ rate i) (hx : ∀ i, x i ∈ D.interval) :
    IsProbabilityMeasure (independentLaw (fun i => D.paths (rate i)) x) := by
  let (i : Fin n) : IsProbabilityMeasure (D.paths (rate i) (x i)) :=
    (hD.2 (rate i) (hr i)).isProbabilityMeasure (hx i)
  unfold independentLaw
  infer_instance

/-- Scalar boundary support transfers simultaneously to all coordinates of the product law. -/
theorem independentLaw_ae_mem_interval {n : ℕ} {D : DiffusionFamily} {rate x : Row n}
    (hD : D.IsAdmissible) (hr : ∀ i, 0 ≤ rate i) (hx : ∀ i, x i ∈ D.interval) :
    ∀ᵐ w ∂independentLaw (fun i => D.paths (rate i)) x,
      ∀ i, ∀ t : Time, observe t w i ∈ D.interval := by
  let (i : Fin n) : IsProbabilityMeasure (D.paths (rate i) (x i)) :=
    (hD.2 (rate i) (hr i)).isProbabilityMeasure (hx i)
  apply ae_all_iff.mpr
  intro i
  have h := (measurePreserving_eval (fun i => D.paths (rate i) (x i)) i).quasiMeasurePreserving.ae
    ((hD.2 (rate i) (hr i)).2.2.2 (x i) (hx i)).1
  filter_upwards [h] with w hw
  exact hw.2

/-- The pairwise asymptotic ordering assumption and scalar boundary support imply
that the independent endpoint misses the full chamber with probability tending to zero.
The starting coordinates need only be interior, so this applies to every permutation. -/
theorem tendsto_independentLaw_unordered {n : ℕ} {D : DiffusionFamily}
    {rate x : Row n} (hD : D.IsAdmissible) (hAO : D.AsymptoticallyOrdered)
    (hstrict : StrictMono rate) (hr : ∀ i, 0 ≤ rate i)
    (hx : ∀ i, x i ∈ D.interval) :
    Tendsto (fun t : Time => independentLaw (fun i => D.paths (rate i)) x
      {w | observe t w ∉ orderedIn D.interval n}) atTop (𝓝 0) := by
  classical
  let laws : Fin n → ℝ → Measure RealPath := fun i => D.paths (rate i)
  let P := independentLaw laws x
  let (i : Fin n) : IsProbabilityMeasure (laws i (x i)) :=
    (hD.2 (rate i) (hr i)).isProbabilityMeasure (hx i)
  let : IsProbabilityMeasure P := by
    dsimp [P, independentLaw]
    infer_instance
  let bad (t : Time) (p : Fin n × Fin n) : Set (EnsemblePath n) :=
    {w | p.1 < p.2 ∧ ¬observe t w p.1 < observe t w p.2}
  have hbad (p : Fin n × Fin n) :
      Tendsto (fun t : Time => P (bad t p)) atTop (𝓝 0) := by
    by_cases hp : p.1 < p.2
    · have hpair := hAO (rate p.1) (rate p.2) (hr p.1) (hstrict hp)
        (x p.1) (hx p.1) (x p.2) (hx p.2)
      have heq (t : Time) : P (bad t p) =
          1 - ((laws p.1 (x p.1)).prod (laws p.2 (x p.2)))
            {w | w.1.val t < w.2.val t} := by
        simp only [bad, hp, true_and]
        change P ({w | observe t w p.1 < observe t w p.2}ᶜ) = _
        have hm : MeasurableSet {w : EnsemblePath n | observe t w p.1 < observe t w p.2} :=
          measurableSet_lt
            ((measurable_pi_apply p.1).comp (measurable_observe t))
            ((measurable_pi_apply p.2).comp (measurable_observe t))
        rw [prob_compl_eq_one_sub (μ := P) hm]
        change 1 - independentLaw laws x {w | observe t w p.1 < observe t w p.2} = _
        rw [independentLaw_pair_lt laws x (ne_of_lt hp)]
      simp_rw [heq]
      simpa only [tsub_self] using
        ENNReal.Tendsto.sub tendsto_const_nhds hpair (Or.inl ENNReal.one_ne_top)
    · have heq (t : Time) : bad t p = ∅ := by simp [bad, hp]
      simp_rw [heq, measure_empty]
      exact tendsto_const_nhds
  have hsum : Tendsto (fun t : Time => ∑ p : Fin n × Fin n, P (bad t p)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ (fun p _ => hbad p)
  have hbound (t : Time) : P {w | observe t w ∉ orderedIn D.interval n} ≤
      ∑ p : Fin n × Fin n, P (bad t p) := by
    have hsupport : P {w | ¬∀ i, observe t w i ∈ D.interval} = 0 := by
      apply ae_iff.mp
      filter_upwards [independentLaw_ae_mem_interval hD hr hx] with w hw
      exact fun i => hw i t
    have hsub : {w | observe t w ∉ orderedIn D.interval n} ⊆
        {w | ¬∀ i, observe t w i ∈ D.interval} ∪ ⋃ p, bad t p := by
      intro w hw
      by_cases hs : ∀ i, observe t w i ∈ D.interval
      · right
        have hmono : ¬StrictMono (observe t w) := fun hm => hw ⟨hs, hm⟩
        simp only [StrictMono, not_forall] at hmono
        obtain ⟨i, j, hij, hnot⟩ := hmono
        exact Set.mem_iUnion.mpr ⟨(i, j), hij, hnot⟩
      · exact Or.inl hs
    exact (measure_mono hsub).trans <|
      (measure_union_le _ _).trans <| by
        rw [hsupport, zero_add]
        exact measure_iUnion_fintype_le P (bad t)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => bot_le) hbound

theorem isOpen_orderedIn {n : ℕ} {I : Set ℝ} (hI : IsOpen I) :
    IsOpen (orderedIn I n) := by
  have he : orderedIn I n =
      (⋂ i, (fun x : Row n => x i) ⁻¹' I) ∩
      ⋂ (i : Fin n) (j : Fin n), {x : Row n | i < j → x i < x j} := by
    ext x
    simp [orderedIn, StrictMono]
  rw [he]
  refine (isOpen_iInter_of_finite fun i => hI.preimage (continuous_apply i)).inter ?_
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
  by_cases h : i < j
  · simpa [h] using isOpen_lt (continuous_apply i) (continuous_apply j)
  · simp [h]

theorem DiffusionFamily.isOpen_interval (D : DiffusionFamily) : IsOpen D.interval := by
  exact (isOpen_lt continuous_const continuous_coe_real_ereal).inter
    (isOpen_lt continuous_coe_real_ereal continuous_const)

/-- The unordered mass of the endpoint law vanishes for any permuted interior start. -/
theorem tendsto_independentLaw_unordered_permuted {n : ℕ} {D : DiffusionFamily}
    {rate x : Row n} (hD : D.IsAdmissible) (hAO : D.AsymptoticallyOrdered)
    (hstrict : StrictMono rate) (hr : ∀ i, 0 ≤ rate i)
    (hx : x ∈ orderedIn D.interval n) (σ : Equiv.Perm (Fin n)) :
    Tendsto (fun t : Time =>
      ((independentLaw (fun i => D.paths (rate i)) (x ∘ σ)).map (observe t))
        (orderedIn D.interval n)ᶜ) atTop (𝓝 0) := by
  have h := tendsto_independentLaw_unordered (x := x ∘ σ)
    hD hAO hstrict hr (fun i => hx.1 (σ i))
  have heq (t : Time) :
      ((independentLaw (fun i => D.paths (rate i)) (x ∘ σ)).map (observe t))
        (orderedIn D.interval n)ᶜ =
      independentLaw (fun i => D.paths (rate i)) (x ∘ σ)
        {w | observe t w ∉ orderedIn D.interval n} :=
    Measure.map_apply (measurable_observe t)
      ((isOpen_orderedIn D.isOpen_interval).measurableSet.compl)
  simpa only [heq] using h

/-- Equivalently, the ordered endpoint has probability tending to one. -/
theorem tendsto_independentLaw_ordered_permuted {n : ℕ} {D : DiffusionFamily}
    {rate x : Row n} (hD : D.IsAdmissible) (hAO : D.AsymptoticallyOrdered)
    (hstrict : StrictMono rate) (hr : ∀ i, 0 ≤ rate i)
    (hx : x ∈ orderedIn D.interval n) (σ : Equiv.Perm (Fin n)) :
    Tendsto (fun t : Time =>
      ((independentLaw (fun i => D.paths (rate i)) (x ∘ σ)).map (observe t))
        (orderedIn D.interval n)) atTop (𝓝 1) := by
  let P := independentLaw (fun i => D.paths (rate i)) (x ∘ σ)
  let : IsProbabilityMeasure P := independentLaw_isProbabilityMeasure hD hr (fun i => hx.1 (σ i))
  have heq (t : Time) : (P.map (observe t)) (orderedIn D.interval n) =
      1 - (P.map (observe t)) (orderedIn D.interval n)ᶜ := by
    simpa only [compl_compl] using prob_compl_eq_one_sub (μ := P.map (observe t))
      ((isOpen_orderedIn D.isOpen_interval).measurableSet.compl)
  simp_rw [show independentLaw (fun i => D.paths (rate i)) (x ∘ σ) = P from rfl, heq]
  simpa only [tsub_zero] using ENNReal.Tendsto.sub tendsto_const_nhds
    (tendsto_independentLaw_unordered_permuted hD hAO hstrict hr hx σ)
    (Or.inl ENNReal.one_ne_top)

/-- Survival in the open chamber through the deterministic horizon, including its endpoint. -/
def chamberSurvival {n : ℕ} (I : Set ℝ) (T : Time) : Set (EnsemblePath n) :=
  {w | ∀ t : Time, t ≤ T → observe t w ∈ orderedIn I n}

theorem chamberSurvival_antitone {n : ℕ} (I : Set ℝ) :
    Antitone (chamberSurvival (n := n) I) := by
  intro S T hST w hw t ht
  exact hw t (ht.trans hST)

theorem measurableSet_chamberSurvival {n : ℕ} {I : Set ℝ} (hI : IsOpen I)
    (T : Time) : MeasurableSet (chamberSurvival (n := n) I T) := by
  have hIcc : Set.Icc (0 : Time) T = Set.Iic T := by
    ext t
    simp
  let : CompactSpace (Set.Iic T) :=
    isCompact_iff_compactSpace.mp (hIcc ▸ isCompact_Icc)
  have h := InterlacingDiffusions.Stochastic.measurableSet_forall_mem_open_of_continuous_paths
    (fun (t : Set.Iic T) (w : EnsemblePath n) => observe t.val w)
    (fun t => measurable_observe t.val)
    (fun w => (continuous_observe w).comp continuous_subtype_val)
    (isOpen_orderedIn hI)
  convert h using 1
  ext w
  simp [chamberSurvival]

/-- Finite-horizon survival is already measurable in the observation history at that horizon. -/
theorem measurableSet_chamberSurvival_naturalPast {n : ℕ} {I : Set ℝ} (hI : IsOpen I)
    (T : Time) :
    MeasurableSet[naturalPast (observe (n := n)) T] (chamberSurvival I T) := by
  let : MeasurableSpace (EnsemblePath n) := naturalPast (observe (n := n)) T
  have hIcc : Set.Icc (0 : Time) T = Set.Iic T := by
    ext t
    simp
  let : CompactSpace (Set.Iic T) :=
    isCompact_iff_compactSpace.mp (hIcc ▸ isCompact_Icc)
  have hEval (t : Set.Iic T) : Measurable (observe (n := n) t.val) := by
    apply Measurable.of_comap_le
    exact le_iSup (fun r : Set.Iic T => MeasurableSpace.comap (observe r.val) inferInstance) t
  have h := InterlacingDiffusions.Stochastic.measurableSet_forall_mem_open_of_continuous_paths
    (fun (t : Set.Iic T) (w : EnsemblePath n) => observe t.val w) hEval
    (fun w => (continuous_observe w).comp continuous_subtype_val)
    (isOpen_orderedIn hI)
  convert h using 1
  ext w
  simp [chamberSurvival]

theorem iInter_chamberSurvival_nat {n : ℕ} (I : Set ℝ) :
    (⋂ k : ℕ, chamberSurvival (n := n) I (k : Time)) = noCollision I := by
  ext w
  simp only [Set.mem_iInter, chamberSurvival, noCollision, Set.mem_ofPred_eq]
  constructor
  · intro h t
    obtain ⟨k, hk⟩ := exists_nat_ge t
    exact h k t hk
  · intro h k t _
    exact h t

theorem iInter_chamberSurvival {n : ℕ} (I : Set ℝ) :
    (⋂ T : Time, chamberSurvival (n := n) I T) = noCollision I := by
  ext w
  simp only [Set.mem_iInter, chamberSurvival, noCollision, Set.mem_ofPred_eq]
  exact ⟨fun h t => h t t le_rfl, fun h _ t _ => h t⟩

theorem measurableSet_noCollision {n : ℕ} {I : Set ℝ} (hI : IsOpen I) :
    MeasurableSet (noCollision (n := n) I) := by
  rw [← iInter_chamberSurvival_nat]
  exact MeasurableSet.iInter fun k => measurableSet_chamberSurvival hI _

/-- The decreasing finite-horizon survival probabilities recover the infinite-horizon event. -/
theorem tendsto_chamberSurvival_nat {n : ℕ} {I : Set ℝ} (hI : IsOpen I)
    (P : Measure (EnsemblePath n)) [IsFiniteMeasure P] :
    Tendsto (fun k : ℕ => P (chamberSurvival I (k : Time))) atTop
      (𝓝 (P (noCollision I))) := by
  have hanti : Antitone (fun k : ℕ => chamberSurvival (n := n) I (k : Time)) :=
    (chamberSurvival_antitone I).comp_monotone (fun _ _ h => by exact_mod_cast h)
  have h := tendsto_measure_iInter_atTop (μ := P)
    (fun k : ℕ => (measurableSet_chamberSurvival (n := n) hI (k : Time)).nullMeasurableSet)
    hanti ⟨0, measure_ne_top _ _⟩
  simpa only [Function.comp_def, iInter_chamberSurvival_nat] using h

/-- Continuity from above for arbitrary deterministic horizons tending to infinity. -/
theorem tendsto_chamberSurvival {n : ℕ} {I : Set ℝ} (hI : IsOpen I)
    (P : Measure (EnsemblePath n)) [IsFiniteMeasure P] :
    Tendsto (fun T : Time => P (chamberSurvival I T)) atTop
      (𝓝 (P (noCollision I))) := by
  have h := tendsto_measure_iInter_atTop (μ := P)
    (fun T : Time => (measurableSet_chamberSurvival (n := n) hI T).nullMeasurableSet)
    (chamberSurvival_antitone I) ⟨0, measure_ne_top _ _⟩
  simpa only [Function.comp_def, iInter_chamberSurvival] using h

theorem tendsto_independentLaw_chamberSurvival {n : ℕ} {D : DiffusionFamily}
    {rate x : Row n} (hD : D.IsAdmissible) (hr : ∀ i, 0 ≤ rate i)
    (hx : ∀ i, x i ∈ D.interval) :
    Tendsto (fun T : Time => independentLaw (fun i => D.paths (rate i)) x
      (chamberSurvival D.interval T)) atTop
      (𝓝 (independentLaw (fun i => D.paths (rate i)) x (noCollision D.interval))) := by
  let : IsProbabilityMeasure (independentLaw (fun i => D.paths (rate i)) x) :=
    independentLaw_isProbabilityMeasure hD hr hx
  exact tendsto_chamberSurvival D.isOpen_interval _

/-- A finite-horizon evaluation identifies the probability of eternal chamber survival. -/
theorem noCollision_measure_eq_of_tendsto_chamberSurvival {n : ℕ} {I : Set ℝ}
    (hI : IsOpen I) (P : Measure (EnsemblePath n)) [IsFiniteMeasure P] {a : ℝ≥0∞}
    (h : Tendsto (fun T : Time => P (chamberSurvival I T)) atTop (𝓝 a)) :
    P (noCollision I) = a :=
  tendsto_nhds_unique (tendsto_chamberSurvival hI P) h

end MatrixBMDrift
