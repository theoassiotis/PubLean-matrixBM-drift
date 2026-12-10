module

public import InfiniteDyson.FactorialCompactTests
public import Mathlib.MeasureTheory.Measure.GiryMonad




@[expose] public section
open Filter Set MeasureTheory
open scoped BigOperators ENNReal CompactlySupported Topology Classical
namespace InfiniteDyson
noncomputable section

/-- Every configuration's actual factorial counting measure is finite on
compact sets, including configurations with coincident atoms. -/
instance factorialCountingMeasure_finiteOnCompacts
    (J : Finset ℝ) (x : ℝ → Configuration) (n : ℕ) :
    IsFiniteMeasureOnCompacts (factorialCountingMeasure J x n) := by
  constructor
  intro K hK
  let E : Set ℝ := ⋃ i : Fin n, (fun u : Fin n → J × ℝ => (u i).2) '' K
  have hEc : IsCompact E := isCompact_iUnion fun i =>
    hK.image (continuous_snd.comp (continuous_apply i))
  obtain ⟨R, hR⟩ := hEc.exists_bound_of_continuousOn continuous_id.continuousOn
  let W : J → Set ℝ := fun _ => Icc (-R) R
  have hKW : K ⊆ windowTuples W n := by
    intro u hu i
    have hE : (u i).2 ∈ E := mem_iUnion.mpr ⟨i, mem_image_of_mem _ hu⟩
    have hb := hR _ hE
    rw [Real.norm_eq_abs] at hb
    exact abs_le.mp hb
  have hfin : factorialCountingMeasure J x n (windowTuples W n) < ⊤ := by
    rw [factorialCountingMeasure_apply J x n
      (measurableSet_windowTuples W (fun _ => measurableSet_Icc) n),
      factorialCount_windowTuples_eq_descFactorial W (fun _ => measurableSet_Icc)
        (fun _ => Metric.isBounded_Icc _ _) x n]
    exact ENNReal.natCast_lt_top _
  exact (measure_mono hKW).trans_lt hfin

/-- Measurability of a real compact tensor on tuple coordinates. -/
theorem measurable_real_tupleCompactProduct {J : Finset ℝ} {n : ℕ}
    (f : Fin n → J → C_c(ℝ, ℝ)) :
    Measurable (fun u : Fin n → J × ℝ => ∏ i, f i (u i).1 (u i).2) := by
  apply Finset.measurable_prod
  intro i hi
  have hm : Measurable (fun p : J × ℝ => f i p.1 p.2) :=
    measurable_from_prod_countable_right fun t => (f i t).continuous.measurable
  exact hm.comp (measurable_pi_apply i)

/-- Actual real integrals of nonnegative compact tensors are the already
checked factorial compact tests. -/
theorem integral_factorialCountingMeasure_tupleCompactProduct
    (J : Finset ℝ) (x : ℝ → Configuration) {n : ℕ} (f : Fin n → J → C_c(ℝ, ℝ))
    (hf : ∀ i t y, 0 ≤ f i t y) :
    (∫ u, ∏ i, f i (u i).1 (u i).2 ∂factorialCountingMeasure J x n) =
      factorialCompactTest f (fun t : J => x t) := by
  have hn (u : Fin n → J × ℝ) : 0 ≤ ∏ i, f i (u i).1 (u i).2 :=
    Finset.prod_nonneg fun i hi => hf i _ _
  have htest : 0 ≤ factorialCompactTest f (fun t : J => x t) := by
    unfold factorialCompactTest labelledFactorialSum
    exact tsum_nonneg fun e => Finset.prod_nonneg fun i hi => hf i _ _
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hn)
    (measurable_real_tupleCompactProduct f).aestronglyMeasurable]
  have he (u : Fin n → J × ℝ) : ENNReal.ofReal (∏ i, f i (u i).1 (u i).2) = tupleCompactProduct f u :=
    ENNReal.ofReal_prod_of_nonneg (fun i hi => hf i _ _)
  simp_rw [he]
  rw [factorialCountingMeasure_integral_tupleCompactProduct J x f hf,
    ENNReal.toReal_ofReal htest]

/-- Compact tensor evaluations of the actual family are measurable on the
original full-path product measurable space. -/
theorem measurable_integral_factorialCountingMeasure_tupleCompactProduct
    (J : Finset ℝ) {n : ℕ} (f : Fin n → J → C_c(ℝ, ℝ))
    (hf : ∀ i t y, 0 ≤ f i t y) :
    Measurable (fun x : ℝ → Configuration =>
      ∫ u, ∏ i, f i (u i).1 (u i).2 ∂factorialCountingMeasure J x n) := by
  simp_rw [integral_factorialCountingMeasure_tupleCompactProduct J _ f hf]
  exact (continuous_factorialCompactTest f).measurable.comp
    (Measurable.of_eval fun t => measurable_pi_apply (t : ℝ))

/-- Every closed bounded tensor rectangle has a measurable factorial mass. -/
theorem measurable_factorialCountingMeasure_closedRectangle
    (J : Finset ℝ) (n : ℕ) (B : Fin n → Set J) (a b : Fin n → ℝ) :
    Measurable (fun x : ℝ → Configuration =>
      factorialCountingMeasure J x n (factorialClosedRectangle B a b)) := by
  have hreal : Measurable (fun x : ℝ → Configuration =>
      (factorialCountingMeasure J x n (factorialClosedRectangle B a b)).toReal) := by
    apply measurable_of_tendsto_metrizable
      (fun k => measurable_integral_factorialCountingMeasure_tupleCompactProduct J
        (factorialRectangleTests B a b k) (factorialRectangleTests_nonneg B a b k))
    exact tendsto_pi_nhds.mpr fun x =>
      tendsto_integral_factorialRectangleTests (factorialCountingMeasure J x n) B a b
  have hcompact : IsCompact (factorialClosedRectangle B a b) := by
    apply isCompact_univ_pi
    intro i
    exact (Set.toFinite (B i)).isCompact.prod isCompact_Icc
  have he (x : ℝ → Configuration) :
      ENNReal.ofReal ((factorialCountingMeasure J x n (factorialClosedRectangle B a b)).toReal) =
        factorialCountingMeasure J x n (factorialClosedRectangle B a b) :=
    ENNReal.ofReal_toReal hcompact.measure_ne_top
  simpa only [he] using hreal.ennreal_ofReal


private def factorialCube (J : Finset ℝ) (n k : ℕ) : Set (Fin n → J × ℝ) :=
  factorialClosedRectangle (fun _ => univ) (fun _ => -(k : ℝ)) (fun _ => (k : ℝ))

private theorem compact_factorialCube (J : Finset ℝ) (n k : ℕ) :
    IsCompact (factorialCube J n k) := isCompact_univ_pi fun _ => isCompact_univ.prod isCompact_Icc

private theorem factorialCube_mono (J : Finset ℝ) (n : ℕ) : Monotone (factorialCube J n) := by
  intro k l hkl u hu i hi
  have hb := (hu i hi).2
  refine ⟨mem_univ _, ?_, ?_⟩ <;> have hkl' : (k : ℝ) ≤ l := by exact_mod_cast hkl
  · linarith [hb.1]
  · linarith [hb.2]

private theorem factorialCube_cover (J : Finset ℝ) (n : ℕ) :
    (⋃ k : ℕ, factorialCube J n k) = univ := by
  apply eq_univ_of_forall
  intro u
  obtain ⟨k, hk⟩ := exists_nat_gt (∑ i : Fin n, |(u i).2|)
  refine mem_iUnion.mpr ⟨k, fun i hi => ⟨mem_univ _, ?_⟩⟩
  apply abs_le.mp
  exact (Finset.single_le_sum (fun j hj => abs_nonneg _) (Finset.mem_univ i)).trans hk.le

private theorem rectangle_inter_factorialCube (J : Finset ℝ) (n k : ℕ)
    (B : Fin n → Set J) (a b : Fin n → ℝ) :
    factorialClosedRectangle B a b ∩ factorialCube J n k =
      factorialClosedRectangle B (fun i => max (a i) (-(k : ℝ))) (fun i => min (b i) (k : ℝ)) := by
  ext u
  simp only [mem_inter_iff, factorialClosedRectangle, factorialCube, mem_univ_pi, mem_prod,
    mem_Icc, mem_univ, true_and, max_le_iff, le_min_iff]
  aesop

/-- The entire actual factorial counting-measure family is Giry measurable.
No probability law, simplicity, or representation assumption is required. -/
theorem measurable_factorialCountingMeasure (J : Finset ℝ) (n : ℕ) :
    Measurable (fun x : ℝ → Configuration => factorialCountingMeasure J x n) := by
  have hrestr (k : ℕ) : Measurable (fun x : ℝ → Configuration =>
      (factorialCountingMeasure J x n).restrict (factorialCube J n k)) := by
    let μ := fun x : ℝ → Configuration =>
      (factorialCountingMeasure J x n).restrict (factorialCube J n k)
    have (x : ℝ → Configuration) : IsFiniteMeasure (μ x) := by
      apply isFiniteMeasure_restrict.mpr
      exact (compact_factorialCube J n k).measure_ne_top
    apply Measurable.measure_of_isPiSystem
      (generateFrom_factorialRectangleGenerator J n).symm (isPiSystem_factorialRectangleGenerator J n)
    · intro A hA
      obtain ⟨W, hW, rfl⟩ := hA
      have hW' (i : Fin n) : ∃ B : Set J, ∃ a b : ℝ,
          a ≤ b ∧ B ×ˢ Icc a b = W i := by
        obtain ⟨B, hB, V, ⟨a, b, hab, rfl⟩, heq⟩ := hW i (mem_univ i)
        exact ⟨B, a, b, hab, heq⟩
      choose B a b hab heq using hW'
      have hside : W = fun i => B i ×ˢ Icc (a i) (b i) := funext fun i => (heq i).symm
      rw [hside]
      change Measurable (fun x : ℝ → Configuration =>
        (factorialCountingMeasure J x n).restrict (factorialCube J n k) (factorialClosedRectangle B a b))
      simp_rw [Measure.restrict_apply (measurableSet_factorialClosedRectangle B a b),
        rectangle_inter_factorialCube]
      exact measurable_factorialCountingMeasure_closedRectangle J n B _ _
    · change Measurable (fun x : ℝ → Configuration =>
        (factorialCountingMeasure J x n).restrict (factorialCube J n k) univ)
      simp only [Measure.restrict_apply_univ]
      exact measurable_factorialCountingMeasure_closedRectangle J n _ _ _
  apply Measure.measurable_of_measurable_coe
  intro A hA
  have hlim (x : ℝ → Configuration) : Tendsto (fun k =>
      (factorialCountingMeasure J x n).restrict (factorialCube J n k) A) atTop
      (𝓝 (factorialCountingMeasure J x n A)) := by
    simp_rw [Measure.restrict_apply hA]
    have hu : (⋃ k : ℕ, A ∩ factorialCube J n k) = A := by
      rw [← inter_iUnion, factorialCube_cover, inter_univ]
    simpa only [hu, Function.comp_def] using
      (tendsto_measure_iUnion_atTop (μ := factorialCountingMeasure J x n)
        (fun k l hkl => inter_subset_inter_right A (factorialCube_mono J n hkl)))
  exact measurable_of_tendsto_metrizable
    (fun k => (Measure.measurable_coe hA).comp (hrestr k)) (tendsto_pi_nhds.mpr hlim)

/-- Arbitrary Borel-set factorial evaluations are actually measurable. -/
theorem measurable_factorialCountingMeasure_apply (J : Finset ℝ) (n : ℕ)
    {A : Set (Fin n → J × ℝ)} (hA : MeasurableSet A) :
    Measurable (fun x : ℝ → Configuration => factorialCountingMeasure J x n A) :=
  (Measure.measurable_coe hA).comp (measurable_factorialCountingMeasure J n)

/-- The actual expected factorial measure, defined by measure-valued integration. -/
def expectedFactorialMeasure (P : ConfigurationLaw) (J : Finset ℝ) (n : ℕ) :
    Measure (Fin n → J × ℝ) := P.bind (fun x => factorialCountingMeasure J x n)

theorem expectedFactorialMeasure_apply (P : ConfigurationLaw) (J : Finset ℝ) (n : ℕ)
    {A : Set (Fin n → J × ℝ)} (hA : MeasurableSet A) :
    expectedFactorialMeasure P J n A = ∫⁻ x, factorialCount J x n A ∂P := by
  rw [expectedFactorialMeasure, Measure.bind_apply hA
    (measurable_factorialCountingMeasure J n).aemeasurable]
  simp_rw [factorialCountingMeasure_apply J _ n hA]

/-- The expected measure integrates every nonnegative measurable tuple test
by its actual expectation under the configuration law. -/
theorem lintegral_expectedFactorialMeasure (P : ConfigurationLaw) (J : Finset ℝ) (n : ℕ)
    (H : (Fin n → J × ℝ) → ℝ≥0∞) (hH : Measurable H) :
    (∫⁻ u, H u ∂expectedFactorialMeasure P J n) =
      ∫⁻ x, ∫⁻ u, H u ∂factorialCountingMeasure J x n ∂P :=
  Measure.lintegral_bind (measurable_factorialCountingMeasure J n).aemeasurable hH.aemeasurable



theorem Determinantal.expectedFactorialMeasure_eq_withDensity
    {S : Set ℝ} {P : ConfigurationLaw} {K : CorrelationKernel} (h : Determinantal S P K)
    (J : Finset ℝ) (hJ : ↑J ⊆ S) (n : ℕ) :
    expectedFactorialMeasure P J n = (spaceTimeReference J n).withDensity
      (fun u => ENNReal.ofReal (correlationDet K J n u).re) := by
  apply Measure.ext
  intro A hA
  rw [expectedFactorialMeasure_apply P J n hA, ((h.2.2 J hJ n).2 A hA).2,
    withDensity_apply _ hA]


/-- A fixed measurable extension of a finite observation vector. Values away
from the observation set are the empty configuration and do not affect its
factorial measures. -/
def extendJointConfiguration (J : Finset ℝ) (x : J → Configuration) : ℝ → Configuration :=
  fun t => if ht : t ∈ J then x ⟨t, ht⟩ else Configuration.ofTuple (Fin.elim0 : Fin 0 → ℝ)

theorem restrict_extendJointConfiguration (J : Finset ℝ) (x : J → Configuration) :
    (fun t : J => extendJointConfiguration J x t) = x := by
  funext t
  simp only [extendJointConfiguration, dite_eq_left t.property]

theorem measurable_extendJointConfiguration (J : Finset ℝ) :
    Measurable (extendJointConfiguration J) := by
  apply Measurable.of_eval
  intro t
  by_cases ht : t ∈ J
  · simpa only [extendJointConfiguration, dite_eq_left ht] using
      (measurable_pi_apply (⟨t, ht⟩ : J))
  · simpa only [extendJointConfiguration, dite_eq_right ht] using
      (measurable_const (a := Configuration.ofTuple (Fin.elim0 : Fin 0 → ℝ)))

/-- The actual factorial measure of a finite observation vector, with all
multiplicity labels retained. -/
def jointFactorialCountingMeasure (J : Finset ℝ) (n : ℕ) (x : J → Configuration) :
    Measure (Fin n → J × ℝ) := factorialCountingMeasure J (extendJointConfiguration J x) n

instance jointFactorialCountingMeasure_finiteOnCompacts
    (J : Finset ℝ) (n : ℕ) (x : J → Configuration) :
    IsFiniteMeasureOnCompacts (jointFactorialCountingMeasure J n x) :=
  factorialCountingMeasure_finiteOnCompacts _ _ _

theorem measurable_jointFactorialCountingMeasure (J : Finset ℝ) (n : ℕ) :
    Measurable (jointFactorialCountingMeasure J n) :=
  (measurable_factorialCountingMeasure J n).comp (measurable_extendJointConfiguration J)

theorem measurable_jointFactorialCountingMeasure_apply (J : Finset ℝ) (n : ℕ)
    {A : Set (Fin n → J × ℝ)} (hA : MeasurableSet A) :
    Measurable (fun x : J → Configuration => jointFactorialCountingMeasure J n x A) :=
  (Measure.measurable_coe hA).comp (measurable_jointFactorialCountingMeasure J n)

/-- Expected factorial measure on the actual finite-product law, avoiding
any choice of a global process lift. -/
def expectedJointFactorialMeasure {J : Finset ℝ} (ν : Measure (J → Configuration)) (n : ℕ) :
    Measure (Fin n → J × ℝ) := ν.bind (jointFactorialCountingMeasure J n)

theorem expectedJointFactorialMeasure_apply {J : Finset ℝ} (ν : Measure (J → Configuration)) (n : ℕ)
    {A : Set (Fin n → J × ℝ)} (hA : MeasurableSet A) :
    expectedJointFactorialMeasure ν n A = ∫⁻ x, jointFactorialCountingMeasure J n x A ∂ν :=
  Measure.bind_apply hA (measurable_jointFactorialCountingMeasure J n).aemeasurable

theorem lintegral_expectedJointFactorialMeasure {J : Finset ℝ}
    (ν : Measure (J → Configuration)) (n : ℕ)
    (H : (Fin n → J × ℝ) → ℝ≥0∞) (hH : Measurable H) :
    (∫⁻ u, H u ∂expectedJointFactorialMeasure ν n) =
      ∫⁻ x, ∫⁻ u, H u ∂jointFactorialCountingMeasure J n x ∂ν :=
  Measure.lintegral_bind (measurable_jointFactorialCountingMeasure J n).aemeasurable hH.aemeasurable

/-- The exact nonnegative tensor interface for identifying an expected
factorial measure from a finite-dimensional weak limit. -/
theorem lintegral_expectedJointFactorialMeasure_tupleCompactProduct {J : Finset ℝ}
    (ν : Measure (J → Configuration)) {n : ℕ} (f : Fin n → J → C_c(ℝ, ℝ))
    (hf : ∀ i t y, 0 ≤ f i t y) :
    (∫⁻ u, tupleCompactProduct f u ∂expectedJointFactorialMeasure ν n) =
      ∫⁻ x, ENNReal.ofReal (factorialCompactTest f x) ∂ν := by
  rw [lintegral_expectedJointFactorialMeasure ν n _ (measurable_tupleCompactProduct f)]
  have he (x : J → Configuration) :
      (∫⁻ u, tupleCompactProduct f u ∂jointFactorialCountingMeasure J n x) =
        ENNReal.ofReal (factorialCompactTest f x) := by
    rw [jointFactorialCountingMeasure, factorialCountingMeasure_integral_tupleCompactProduct J _ f hf,
      restrict_extendJointConfiguration]
  simp_rw [he]


 
theorem measurable_factorialCount (J : Finset ℝ) (n : ℕ)
    {A : Set (Fin n → J × ℝ)} (hA : MeasurableSet A) :
    Measurable (fun x : ℝ → Configuration => factorialCount J x n A) := by
  simpa only [factorialCountingMeasure_apply J _ n hA] using
    measurable_factorialCountingMeasure_apply J n hA

/-- Direct tensor expectation interface for a global process law. -/
theorem lintegral_expectedFactorialMeasure_tupleCompactProduct
    (P : ConfigurationLaw) (J : Finset ℝ) {n : ℕ} (f : Fin n → J → C_c(ℝ, ℝ))
    (hf : ∀ i t y, 0 ≤ f i t y) :
    (∫⁻ u, tupleCompactProduct f u ∂expectedFactorialMeasure P J n) =
      ∫⁻ x, ENNReal.ofReal (factorialCompactTest f (fun t : J => x t)) ∂P := by
  rw [lintegral_expectedFactorialMeasure P J n _ (measurable_tupleCompactProduct f)]
  simp_rw [factorialCountingMeasure_integral_tupleCompactProduct J _ f hf]

/-- The finite-product factorial measure counts the actual bounded window
labels, with the ordered falling-factorial normalization. -/
theorem jointFactorialCountingMeasure_windowTuples {J : Finset ℝ} (W : J → Set ℝ)
    (hW : ∀ t, MeasurableSet (W t)) (hWb : ∀ t, Bornology.IsBounded (W t))
    (x : J → Configuration) (n : ℕ) :
    jointFactorialCountingMeasure J n x (windowTuples W n) =
      ((finiteWindowCount W x).descFactorial n : ℝ≥0∞) := by
  rw [jointFactorialCountingMeasure, factorialCountingMeasure_apply J _ n
    (measurableSet_windowTuples W hW n), factorialCount_windowTuples_eq_descFactorial W hW hWb]
  have hcount : spaceTimeWindowCount W (extendJointConfiguration J x) = finiteWindowCount W x := by
    unfold spaceTimeWindowCount finiteWindowCount
    apply Finset.sum_congr rfl
    intro t ht
    simp only [extendJointConfiguration, dite_eq_left t.property]
  rw [hcount]


/-- Fixed-time spatial kernel continuity gives continuity of the full
mixed-time determinant, since the finite time labels are discrete. -/
theorem continuous_correlationDet_of_slices {J : Finset ℝ} {K : CorrelationKernel}
    (hK : ∀ s t : J, Continuous (fun p : ℝ × ℝ => K s p.1 t p.2)) (n : ℕ) :
    Continuous (correlationDet K J n) := by
  have hfield : Continuous (fun p : (J × J) × (ℝ × ℝ) =>
      K p.1.1 p.2.1 p.1.2 p.2.2) :=
    continuous_prod_of_discrete_left.mpr fun st => hK st.1 st.2
  apply Continuous.matrix_det
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact hfield.comp
    ((((continuous_fst.comp (continuous_apply i)).prodMk
      (continuous_fst.comp (continuous_apply j))).prodMk
      ((continuous_snd.comp (continuous_apply i)).prodMk
        (continuous_snd.comp (continuous_apply j)))))

/-- The determinant-density measure is finite on compacts whenever all its
fixed finite-time spatial kernel slices are continuous. No law is assumed. -/
theorem correlationDet_withDensity_finiteOnCompacts {J : Finset ℝ} {K : CorrelationKernel}
    (hK : ∀ s t : J, Continuous (fun p : ℝ × ℝ => K s p.1 t p.2)) (n : ℕ) :
    IsFiniteMeasureOnCompacts ((spaceTimeReference J n).withDensity
      (fun u => ENNReal.ofReal (correlationDet K J n u).re)) := by
  have href : IsFiniteMeasureOnCompacts (spaceTimeReference J n) := by
    unfold spaceTimeReference
    infer_instance
  constructor
  intro A hA
  have hc := continuous_correlationDet_of_slices hK n
  obtain ⟨C, hC⟩ := hA.exists_bound_of_continuousOn hc.continuousOn
  rw [withDensity_apply _ hA.measurableSet]
  calc
    (∫⁻ u in A, ENNReal.ofReal (correlationDet K J n u).re ∂spaceTimeReference J n) ≤
        ∫⁻ _u in A, ENNReal.ofReal C ∂spaceTimeReference J n := by
      apply setLIntegral_mono' hA.measurableSet
      intro u hu
      exact ENNReal.ofReal_le_ofReal ((Complex.re_le_norm _).trans (hC u hu))
    _ = ENNReal.ofReal C * spaceTimeReference J n A := by simp
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hA.measure_lt_top

end
end InfiniteDyson
