module

public import InfiniteDyson.FiniteRootStrictification
public import InfiniteDyson.FiniteConfigurationConvergence

/-! Fixed labelled finite arrays representing strict finite root perturbations,
with all zero multiplicities retained in the limiting positive inner array. -/

@[expose] public section

open MeasureTheory Filter Set Finset
open scoped BigOperators Topology NNReal ENNReal

namespace InfiniteDyson
noncomputable section

/-- A finite labelled family, with multiplicities preserved. -/
def configurationOfFiniteFamily {ι : Type*} [Fintype ι] (x : ι → ℝ) : Configuration :=
  Configuration.ofTuple (fun k : Fin (Fintype.card ι) => x ((Fintype.equivFin ι).symm k))

theorem configurationOfFiniteFamily_mass {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    (configurationOfFiniteFamily x).mass = ∑ i, Measure.dirac (x i) :=
  (Fintype.equivFin ι).symm.sum_comp (fun i => Measure.dirac (x i))

theorem configurationOfFiniteFamily_card {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    HasCardinality (configurationOfFiniteFamily x) (Fintype.card ι) :=
  Configuration.hasCardinality_ofTuple _

theorem configurationOfFiniteFamily_simple {ι : Type*} [Fintype ι] {x : ι → ℝ}
    (hx : Function.Injective x) : (configurationOfFiniteFamily x).Simple :=
  Configuration.simple_ofTuple_of_injective (hx.comp (Fintype.equivFin ι).symm.injective)

theorem continuous_configurationOfFiniteFamily {ι : Type*} [Fintype ι] :
    Continuous (@configurationOfFiniteFamily ι _) :=
  (Configuration.continuous_ofTuple _).comp (continuous_pi (fun _k => continuous_apply _))

abbrev FiniteRootArrayIndex {b : ℝ} (v : ExtendedInitial b)
    (hp : ∀ᶠ j in atTop, v.posTail.value j = 0)
    (hn : ∀ᶠ j in atTop, v.negTail.value j = 0) :=
  (Fin v.posInner.degree ⊕ Fin v.negInner.degree) ⊕
    (Fin (v.posTail.asFiniteInner hp).degree ⊕ Fin (v.negTail.asFiniteInner hn).degree)

/-- The fixed base array includes the original positive zero multiplicity. -/
def ExtendedInitial.finiteRootBasePoint {b : ℝ} (v : ExtendedInitial b)
    (hp : ∀ᶠ j in atTop, v.posTail.value j = 0)
    (hn : ∀ᶠ j in atTop, v.negTail.value j = 0) : FiniteRootArrayIndex v hp hn → ℝ
  | Sum.inl (Sum.inl i) => v.posInner.value i
  | Sum.inl (Sum.inr i) => -v.negInner.value i
  | Sum.inr (Sum.inl i) => (v.posTail.value i)⁻¹
  | Sum.inr (Sum.inr i) => -(v.negTail.value i)⁻¹

/-- The corresponding finite strict array at perturbation N. -/
def ExtendedInitial.finiteRootStrictPoint {b : ℝ} (v : ExtendedInitial b)
    (hp : ∀ᶠ j in atTop, v.posTail.value j = 0)
    (hn : ∀ᶠ j in atTop, v.negTail.value j = 0) (N : ℕ) : FiniteRootArrayIndex v hp hn → ℝ
  | Sum.inl (Sum.inl i) => (v.posInner.strictify N).value i
  | Sum.inl (Sum.inr i) => -(v.negInner.strictify N).value i
  | Sum.inr (Sum.inl i) => ((v.posTail.strictify hp N).value i)⁻¹
  | Sum.inr (Sum.inr i) => -((v.negTail.strictify hn N).value i)⁻¹

theorem ReciprocalTail.asFiniteInner_pos {b : ℝ} (a : ReciprocalTail b)
    (hz : ∀ᶠ j in atTop, a.value j = 0) (i : Fin (a.asFiniteInner hz).degree) : 0 < a.value i := by
  apply ((a.asFiniteInner hz).positive_iff_lt_card i).mpr
  simpa only [InnerRoots.degree, ReciprocalTail.asFiniteInner, add_zero] using i.isLt

theorem ExtendedInitial.finiteRootStrictPoint_tendsto {b : ℝ} (v : ExtendedInitial b)
    (hp : ∀ᶠ j in atTop, v.posTail.value j = 0)
    (hn : ∀ᶠ j in atTop, v.negTail.value j = 0) :
    Tendsto (v.finiteRootStrictPoint hp hn) atTop (𝓝 (v.finiteRootBasePoint hp hn)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  rcases i with (i | i) | (i | i)
  · exact v.posInner.strictify_tendsto i
  · exact (v.negInner.strictify_tendsto i).neg
  · exact (v.posTail.strictify_tendsto hp i).inv₀ (v.posTail.asFiniteInner_pos hp i).ne'
  · exact ((v.negTail.strictify_tendsto hn i).inv₀ (v.negTail.asFiniteInner_pos hn i).ne').neg

/-- Finite reciprocal indices are the same finite inner-coordinate carrier. -/
theorem ReciprocalTail.finiteIndices_eq_asFiniteInner {b : ℝ} (a : ReciprocalTail b)
    (hz : ∀ᶠ j in atTop, a.value j = 0) : a.finiteIndices hz = (a.asFiniteInner hz).indices := by
  ext j
  simp only [ReciprocalTail.mem_finiteIndices, InnerRoots.indices, Set.Finite.mem_toFinset,
    Set.mem_ofPred_eq, ReciprocalTail.asFiniteInner]

theorem ReciprocalTail.countingMeasure_eq_sum_fin {b : ℝ} (a : ReciprocalTail b)
    (hz : ∀ᶠ j in atTop, a.value j = 0) (sign : ℝ) :
    a.countingMeasure sign = ∑ i : Fin (a.asFiniteInner hz).degree,
      Measure.dirac (sign * (a.value i)⁻¹) := by
  rw [a.countingMeasure_eq_sum_finiteIndices sign hz, a.finiteIndices_eq_asFiniteInner hz,
    (a.asFiniteInner hz).indices_eq_initialSegment]
  convert! (Fin.sum_univ_eq_sum_range (fun j => Measure.dirac (sign * (a.value j)⁻¹))
      (a.asFiniteInner hz).indices.card).symm using 1

/-- Inner degree padding is exactly the original inner measure plus its zero multiplicity. -/
theorem InnerRoots.sum_fin_degree_dirac {b : ℝ} (a : InnerRoots b) (sign : ℝ) :
    (∑ i : Fin a.degree, Measure.dirac (sign * a.value i)) =
      (∑ j ∈ a.indices, Measure.dirac (sign * a.value j)) +
        (a.zeroCount : ℝ≥0∞) • Measure.dirac (0 : ℝ) := by
  rw [Fin.sum_univ_eq_sum_range (fun j => Measure.dirac (sign * a.value j)) a.degree,
    InnerRoots.degree, sum_range_add, a.indices_eq_initialSegment]
  simp only [card_range]
  congr 1
  have he (j : ℕ) : a.value (a.indices.card + j) = 0 :=
    a.value_eq_zero_of_card_le (Nat.le_add_right _ _)
  simp only [he, mul_zero, Finset.sum_const, card_range]
  exact (Nat.cast_smul_eq_nsmul ℝ≥0∞ a.zeroCount (Measure.dirac (0 : ℝ))).symm

/-- The original finite base array represents the full root multiset exactly. -/
theorem ExtendedInitial.rootMeasure_eq_sum_finiteRootBasePoint {b : ℝ} (v : ExtendedInitial b)
    (hp : ∀ᶠ j in atTop, v.posTail.value j = 0)
    (hn : ∀ᶠ j in atTop, v.negTail.value j = 0) :
    v.rootMeasure = ∑ i : FiniteRootArrayIndex v hp hn, Measure.dirac (v.finiteRootBasePoint hp hn i) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [ExtendedInitial.finiteRootBasePoint]
  have hP := v.posInner.sum_fin_degree_dirac 1
  have hN := v.negInner.sum_fin_degree_dirac (-1)
  simp only [one_mul, neg_one_mul] at hP hN
  rw [hP, hN]
  have hTP := v.posTail.countingMeasure_eq_sum_fin hp 1
  have hTN := v.negTail.countingMeasure_eq_sum_fin hn (-1)
  simp only [one_mul, neg_one_mul] at hTP hTN
  rw [← hTP, ← hTN]
  simp only [ExtendedInitial.rootMeasure, ReciprocalTail.countingMeasure, one_mul, neg_one_mul,
    Nat.cast_add, add_smul]
  abel

/-- The active labels of every strict reciprocal perturbation are exactly
its original finite support cardinality. -/
theorem ReciprocalTail.strictify_finiteIndices {b : ℝ} (a : ReciprocalTail b)
    (hz : ∀ᶠ j in atTop, a.value j = 0) (N : ℕ) :
    (a.strictify hz N).finiteIndices (a.strictify_eventually_zero hz N) =
      range (a.asFiniteInner hz).degree := by
  ext j
  rw [ReciprocalTail.mem_finiteIndices, Finset.mem_range]
  exact finiteStrictRootValue_positive_iff a.nonneg a.belowCutoff (a.asFiniteInner hz).degree N j

theorem ReciprocalTail.strictify_countingMeasure_eq_sum_fin {b : ℝ} (a : ReciprocalTail b)
    (hz : ∀ᶠ j in atTop, a.value j = 0) (N : ℕ) (sign : ℝ) :
    (a.strictify hz N).countingMeasure sign = ∑ i : Fin (a.asFiniteInner hz).degree,
      Measure.dirac (sign * ((a.strictify hz N).value i)⁻¹) := by
  rw [(a.strictify hz N).countingMeasure_eq_sum_finiteIndices sign
    (a.strictify_eventually_zero hz N), a.strictify_finiteIndices hz N]
  exact (Fin.sum_univ_eq_sum_range
    (fun j => Measure.dirac (sign * ((a.strictify hz N).value j)⁻¹)) (a.asFiniteInner hz).degree).symm

/-- The same fixed array labels represent every strictified root configuration. -/
theorem ExtendedInitial.strictifyFinite_rootMeasure_eq_sum {b : ℝ} (v : ExtendedInitial b)
    (hp : ∀ᶠ j in atTop, v.posTail.value j = 0)
    (hn : ∀ᶠ j in atTop, v.negTail.value j = 0) (N : ℕ) :
    (v.strictifyFinite hp hn N).rootMeasure =
      ∑ i : FiniteRootArrayIndex v hp hn, Measure.dirac (v.finiteRootStrictPoint hp hn N i) := by
  have he : (v.strictifyFinite hp hn N).rootMeasure =
      (∑ j ∈ (v.posInner.strictify N).indices, Measure.dirac ((v.posInner.strictify N).value j)) +
      (∑ j ∈ (v.negInner.strictify N).indices, Measure.dirac (-(v.negInner.strictify N).value j)) +
      (v.posTail.strictify hp N).countingMeasure 1 +
      (v.negTail.strictify hn N).countingMeasure (-1) := by
    simp only [ExtendedInitial.rootMeasure, ExtendedInitial.strictifyFinite, InnerRoots.strictify,
      ReciprocalTail.countingMeasure, one_mul, neg_one_mul, zero_add, Nat.cast_zero, zero_smul]
    rfl
  rw [he, v.posInner.strictify_indices, v.negInner.strictify_indices,
    v.posTail.strictify_countingMeasure_eq_sum_fin hp N 1,
    v.negTail.strictify_countingMeasure_eq_sum_fin hn N (-1)]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [ExtendedInitial.finiteRootStrictPoint, one_mul, neg_one_mul]
  rw [Fin.sum_univ_eq_sum_range (fun j => Measure.dirac ((v.posInner.strictify N).value j)) v.posInner.degree,
    Fin.sum_univ_eq_sum_range (fun j => Measure.dirac (-(v.negInner.strictify N).value j)) v.negInner.degree]
  abel

/-- The actual finite strict root configurations have fixed mass and converge
vaguely to the original root configuration, retaining zero multiplicities. -/
theorem ExtendedInitial.strictifyFinite_rootConfiguration_tendsto {b : ℝ} (v : ExtendedInitial b)
    (hp : ∀ᶠ j in atTop, v.posTail.value j = 0)
    (hn : ∀ᶠ j in atTop, v.negTail.value j = 0) :
    Tendsto (fun N => (v.strictifyFinite hp hn N).rootConfiguration) atTop
      (𝓝 v.rootConfiguration) := by
  have he (N : ℕ) : (v.strictifyFinite hp hn N).rootConfiguration =
      configurationOfFiniteFamily (v.finiteRootStrictPoint hp hn N) := by
    apply Configuration.ext_mass
    rw [ExtendedInitial.rootConfiguration_mass, configurationOfFiniteFamily_mass]
    exact v.strictifyFinite_rootMeasure_eq_sum hp hn N
  have he0 : v.rootConfiguration = configurationOfFiniteFamily (v.finiteRootBasePoint hp hn) := by
    apply Configuration.ext_mass
    rw [ExtendedInitial.rootConfiguration_mass, configurationOfFiniteFamily_mass]
    exact v.rootMeasure_eq_sum_finiteRootBasePoint hp hn
  simp_rw [he, he0]
  exact continuous_configurationOfFiniteFamily.continuousAt.tendsto.comp
    (v.finiteRootStrictPoint_tendsto hp hn)

theorem ExtendedInitial.strictifyFinite_hasCardinality {b : ℝ} (v : ExtendedInitial b)
    (hp : ∀ᶠ j in atTop, v.posTail.value j = 0)
    (hn : ∀ᶠ j in atTop, v.negTail.value j = 0) (N : ℕ) :
    HasCardinality (v.strictifyFinite hp hn N).rootConfiguration
      (Fintype.card (FiniteRootArrayIndex v hp hn)) := by
  have he : (v.strictifyFinite hp hn N).rootConfiguration =
      configurationOfFiniteFamily (v.finiteRootStrictPoint hp hn N) := by
    apply Configuration.ext_mass
    rw [ExtendedInitial.rootConfiguration_mass, configurationOfFiniteFamily_mass]
    exact v.strictifyFinite_rootMeasure_eq_sum hp hn N
  rw [he]
  exact configurationOfFiniteFamily_card _

theorem ExtendedInitial.rootConfiguration_hasCardinality {b : ℝ} (v : ExtendedInitial b)
    (hp : ∀ᶠ j in atTop, v.posTail.value j = 0)
    (hn : ∀ᶠ j in atTop, v.negTail.value j = 0) :
    HasCardinality v.rootConfiguration (Fintype.card (FiniteRootArrayIndex v hp hn)) := by
  have he : v.rootConfiguration = configurationOfFiniteFamily (v.finiteRootBasePoint hp hn) := by
    apply Configuration.ext_mass
    rw [ExtendedInitial.rootConfiguration_mass, configurationOfFiniteFamily_mass]
    exact v.rootMeasure_eq_sum_finiteRootBasePoint hp hn
  rw [he]
  exact configurationOfFiniteFamily_card _

private theorem injective_sum_elim_real {α β : Type*} {f : α → ℝ} {g : β → ℝ}
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hfg : ∀ a b, f a ≠ g b) : Function.Injective (Sum.elim f g) := by
  intro a b h
  cases a with
  | inl a =>
    cases b with
    | inl b => exact congrArg Sum.inl (hf h)
    | inr b => exact (hfg a b h).elim
  | inr a =>
    cases b with
    | inl b => exact (hfg b a h.symm).elim
    | inr b => exact congrArg Sum.inr (hg h)

private theorem innerStrict_fin_injective {b : ℝ} (a : InnerRoots b) (N : ℕ) :
    Function.Injective (fun i : Fin a.degree => (a.strictify N).value i) := by
  intro i j h
  apply Fin.ext
  apply a.strictify_injective_positive N
  · rw [a.strictify_indices]
    exact mem_range.mpr i.isLt
  · rw [a.strictify_indices]
    exact mem_range.mpr j.isLt
  · exact h

/-- The strictified actual finite root array is collision-free across all
four sign/cutoff sectors. -/
theorem ExtendedInitial.finiteRootStrictPoint_injective {b : ℝ} (v : ExtendedInitial b)
    (hp : ∀ᶠ j in atTop, v.posTail.value j = 0)
    (hn : ∀ᶠ j in atTop, v.negTail.value j = 0) (N : ℕ) :
    Function.Injective (v.finiteRootStrictPoint hp hn N) := by
  have hb : 0 < b := (v.posInner.nonneg 0).trans_lt v.posInner.belowCutoff
  have hP (i : Fin v.posInner.degree) :
      0 < (v.posInner.strictify N).value i ∧ (v.posInner.strictify N).value i < b :=
    ⟨finiteStrictRootValue_pos v.posInner.nonneg v.posInner.belowCutoff i.isLt,
      ((v.posInner.strictify N).ordered (Nat.zero_le _)).trans_lt (v.posInner.strictify N).belowCutoff⟩
  have hN (i : Fin v.negInner.degree) :
      0 < (v.negInner.strictify N).value i ∧ (v.negInner.strictify N).value i < b :=
    ⟨finiteStrictRootValue_pos v.negInner.nonneg v.negInner.belowCutoff i.isLt,
      ((v.negInner.strictify N).ordered (Nat.zero_le _)).trans_lt (v.negInner.strictify N).belowCutoff⟩
  have hTP (i : Fin (v.posTail.asFiniteInner hp).degree) :
      b < ((v.posTail.strictify hp N).value i)⁻¹ :=
    (v.posTail.strictify hp N).cutoff_lt_inv hb
      (finiteStrictRootValue_pos v.posTail.nonneg v.posTail.belowCutoff i.isLt)
  have hTN (i : Fin (v.negTail.asFiniteInner hn).degree) :
      b < ((v.negTail.strictify hn N).value i)⁻¹ :=
    (v.negTail.strictify hn N).cutoff_lt_inv hb
      (finiteStrictRootValue_pos v.negTail.nonneg v.negTail.belowCutoff i.isLt)
  have hpinj := innerStrict_fin_injective v.posInner N
  have hnin : Function.Injective (fun i : Fin v.negInner.degree => -(v.negInner.strictify N).value i) :=
    neg_injective.comp (innerStrict_fin_injective v.negInner N)
  have htpinj : Function.Injective (fun i : Fin (v.posTail.asFiniteInner hp).degree =>
      ((v.posTail.strictify hp N).value i)⁻¹) :=
    inv_injective.comp (innerStrict_fin_injective (v.posTail.asFiniteInner hp) N)
  have htninj : Function.Injective (fun i : Fin (v.negTail.asFiniteInner hn).degree =>
      -((v.negTail.strictify hn N).value i)⁻¹) :=
    neg_injective.comp (inv_injective.comp (innerStrict_fin_injective (v.negTail.asFiniteInner hn) N))
  have he : v.finiteRootStrictPoint hp hn N = Sum.elim
    (Sum.elim (fun i : Fin v.posInner.degree => (v.posInner.strictify N).value i) (fun i : Fin v.negInner.degree => -(v.negInner.strictify N).value i))
    (Sum.elim (fun i : Fin (v.posTail.asFiniteInner hp).degree => ((v.posTail.strictify hp N).value i)⁻¹)
      (fun i : Fin (v.negTail.asFiniteInner hn).degree => -((v.negTail.strictify hn N).value i)⁻¹)) := by
    funext i
    rcases i with (i | i) | (i | i) <;> rfl
  rw [he]
  apply injective_sum_elim_real
  · exact injective_sum_elim_real hpinj hnin (fun i j h => by linarith [(hP i).1, (hN j).1])
  · exact injective_sum_elim_real htpinj htninj (fun i j h => by linarith [hTP i, hTN j])
  · intro i j h
    rcases i with i | i <;> rcases j with j | j <;>
      dsimp only [Sum.elim_inl, Sum.elim_inr] at h
    · linarith [(hP i).2, hTP j]
    · linarith [(hP i).1, hTN j]
    · linarith [(hN i).1, hTP j]
    · linarith [(hN i).2, hTN j]

/-- Every strictified configuration is simple, with no loss of any original
multiplicity in the limit. -/
theorem ExtendedInitial.strictifyFinite_rootConfiguration_simple {b : ℝ} (v : ExtendedInitial b)
    (hp : ∀ᶠ j in atTop, v.posTail.value j = 0)
    (hn : ∀ᶠ j in atTop, v.negTail.value j = 0) (N : ℕ) :
    (v.strictifyFinite hp hn N).rootConfiguration.Simple := by
  have he : (v.strictifyFinite hp hn N).rootConfiguration =
      configurationOfFiniteFamily (v.finiteRootStrictPoint hp hn N) := by
    apply Configuration.ext_mass
    rw [ExtendedInitial.rootConfiguration_mass, configurationOfFiniteFamily_mass]
    exact v.strictifyFinite_rootMeasure_eq_sum hp hn N
  rw [he]
  exact configurationOfFiniteFamily_simple (v.finiteRootStrictPoint_injective hp hn N)

end
end InfiniteDyson
