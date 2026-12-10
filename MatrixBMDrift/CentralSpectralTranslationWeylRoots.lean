module

public import MatrixBMDrift.CentralSpectralTranslationWeylBorder
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Kernel.Composition.Prod

























/-! Source section: `OV/DirichletWeights.lean`. -/

/-!
# Symmetric Dirichlet weights from independent Gamma variables

The symmetric Dirichlet law is constructed by normalising N+1 independent
Gamma(shape=theta, rate=1) variables. The total definition uses uniform weights
outside the strictly positive orthant; that exceptional set is proved null.
This is the Gamma representation used in Assiotis–Najnudel §5.
-/

@[expose] public section WeylSourcePart37

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal

namespace OV.Orbital

noncomputable def uniformWeights (N : ℕ) : Weights N := ⟨fun _ => 1 / (N + 1 : ℝ), by
  constructor
  · intro _; positivity
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_cast
    field_simp⟩

noncomputable instance (N : ℕ) : Inhabited (Weights N) := ⟨uniformWeights N⟩

/-- Total normalisation, agreeing with u_j / sum u on the positive orthant. -/
noncomputable def normalizeGammaVector {N : ℕ} (u : Fin (N + 1) → ℝ) : Weights N := by
  classical
  by_cases h : ∀ i, 0 < u i
  · have hs : 0 < ∑ i, u i := Finset.sum_pos (fun i _ => h i) Finset.univ_nonempty
    exact ⟨fun i => u i / ∑ j, u j, (fun i => (div_pos (h i) hs).le), by
      rw [← Finset.sum_div, div_self hs.ne']⟩
  · exact uniformWeights N

theorem normalizeGammaVector_of_pos {N : ℕ} {u : Fin (N + 1) → ℝ} (hu : ∀ i, 0 < u i) :
    (normalizeGammaVector u).val = fun i => u i / ∑ j, u j := by
  classical
  unfold normalizeGammaVector
  simp only [dite_eq_left hu]

theorem measurable_normalizeGammaVector (N : ℕ) :
    Measurable (@normalizeGammaVector N) := by
  classical
  have hpos : MeasurableSet {u : Fin (N + 1) → ℝ | ∀ i, 0 < u i} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (measurable_pi_apply i)
  have hm : Measurable (fun u : Fin (N + 1) → ℝ =>
      if ∀ i, 0 < u i then (fun i => u i / ∑ j, u j) else (uniformWeights N).val) :=
    Measurable.ite hpos (measurable_pi_iff.mpr fun i =>
      (measurable_pi_apply i).div ((continuous_finsetSum _ (fun j _ => continuous_apply j)).measurable)) measurable_const
  have he : (fun u : Fin (N + 1) → ℝ => (normalizeGammaVector u).val) =
      fun u => if ∀ i, 0 < u i then (fun i => u i / ∑ j, u j) else (uniformWeights N).val := by
    ext u i
    unfold normalizeGammaVector
    split_ifs <;> rfl
  exact (he ▸ hm).subtype_mk

/-- A finite vector of independent Gamma(theta,1) variables. -/
noncomputable def gammaVector (N : ℕ) (θ : ℝ) : Measure (Fin (N + 1) → ℝ) :=
  Measure.pi (fun _ => gammaMeasure θ 1)

theorem gammaVector_isProbabilityMeasure (N : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    IsProbabilityMeasure (gammaVector N θ) := by
  have : IsProbabilityMeasure (gammaMeasure θ 1) := isProbabilityMeasure_gammaMeasure hθ (by norm_num)
  unfold gammaVector
  infer_instance

/-- The Gamma coordinate variables used in the construction are independent. -/
theorem gammaVector_independent (N : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    iIndepFun (fun i (u : Fin (N + 1) → ℝ) => u i) (gammaVector N θ) := by
  have : IsProbabilityMeasure (gammaMeasure θ 1) := isProbabilityMeasure_gammaMeasure hθ (by norm_num)
  exact iIndepFun_pi (μ := fun _ : Fin (N + 1) => gammaMeasure θ 1)
    (X := fun _ t => t) (fun _ => measurable_id.aemeasurable)

/-- Each Gamma coordinate has shape theta and rate one. -/
theorem gammaVector_marginal (N : ℕ) {θ : ℝ} (hθ : 0 < θ) (i : Fin (N + 1)) :
    (gammaVector N θ).map (Function.eval i) = gammaMeasure θ 1 := by
  have : IsProbabilityMeasure (gammaMeasure θ 1) := isProbabilityMeasure_gammaMeasure hθ (by norm_num)
  exact (measurePreserving_eval (fun _ : Fin (N + 1) => gammaMeasure θ 1) i).map_eq

/-- The symmetric Dirichlet law with N+1 parameters all equal to theta,
using its normalised-independent-Gamma construction. -/
noncomputable def symmetricDirichlet (N : ℕ) (θ : ℝ) : Measure (Weights N) :=
  (gammaVector N θ).map normalizeGammaVector

theorem symmetricDirichlet_isProbabilityMeasure (N : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    IsProbabilityMeasure (symmetricDirichlet N θ) := by
  have := gammaVector_isProbabilityMeasure N hθ
  unfold symmetricDirichlet
  infer_instance

/-- Gamma variables are strictly positive almost surely. -/
theorem gammaMeasure_ae_pos (θ : ℝ) : ∀ᵐ t ∂gammaMeasure θ 1, 0 < t := by
  have hn : (gammaMeasure θ 1) (Iio 0) = 0 := by
    rw [gammaMeasure, withDensity_apply _ measurableSet_Iio]
    exact lintegral_gammaPDF_of_nonpos le_rfl
  have hz : (gammaMeasure θ 1) ({0} : Set ℝ) = 0 := by
    unfold gammaMeasure
    exact measure_singleton 0
  rw [ae_iff]
  have he : {t : ℝ | ¬0 < t} = Set.Iio 0 ∪ {0} := by ext t; simp only [Set.mem_ofPred_eq, not_lt, mem_union, Set.mem_Iio, mem_singleton_iff]; exact le_iff_lt_or_eq
  rw [he]
  exact measure_union_null hn hz

/-- The fallback in normalisation is never used outside a null event. -/
theorem gammaVector_ae_pos (N : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    ∀ᵐ u ∂gammaVector N θ, ∀ i, 0 < u i := by
  have : IsProbabilityMeasure (gammaMeasure θ 1) := isProbabilityMeasure_gammaMeasure hθ (by norm_num)
  apply ae_all_iff.mpr
  intro i
  exact (MeasureTheory.measurePreserving_eval (fun _ : Fin (N + 1) => gammaMeasure θ 1) i).quasiMeasurePreserving.ae
    (gammaMeasure_ae_pos θ)

/-- Every Dirichlet coordinate is strictly positive almost surely. -/
theorem symmetricDirichlet_ae_pos (N : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    ∀ᵐ d ∂symmetricDirichlet N θ, ∀ i, 0 < d.val i := by
  have hp := gammaVector_ae_pos N hθ
  have hm := measurable_normalizeGammaVector N
  apply MeasureTheory.ae_map_iff hm.aemeasurable (by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const
      ((measurable_pi_apply i).comp measurable_subtype_coe)) |>.mpr
  filter_upwards [hp] with u hu i
  rw [normalizeGammaVector_of_pos hu]
  exact div_pos (hu i) (Finset.sum_pos (fun j _ => hu j) Finset.univ_nonempty)

end OV.Orbital


end WeylSourcePart37

/-! Source section: `OV/DixonAnderson.lean`. -/

/-!
# The Dixon–Anderson link

The link is the law of the ordered roots of the weighted delete-one polynomial,
with symmetric Dirichlet(theta,...,theta) weights constructed from independent
Gamma(theta,1) variables. In the entire-functions paper theta = beta / 2.
No distinctness of the top row is assumed. The density formula is not used.
-/

@[expose] public section WeylSourcePart38

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal

namespace OV.Orbital

/-- Root law for any fixed probability measure on the closed weight simplex. -/
noncomputable def rootKernel {N : ℕ} (ν : ProbabilityMeasure (Weights N)) :
    Kernel (Tuple (N + 1)) (Tuple N) :=
  ((Kernel.id : Kernel (Tuple (N + 1)) (Tuple (N + 1))).prod
    (Kernel.const _ (ν : Measure (Weights N)))).map
      (fun p => interlacingRoots p.1 p.2)

instance rootKernel_isMarkovKernel {N : ℕ} (ν : ProbabilityMeasure (Weights N)) :
    IsMarkovKernel (rootKernel ν) := by
  unfold rootKernel
  exact Kernel.IsMarkovKernel.map _ (measurable_interlacingRoots N)

/-- At a fixed top row the kernel is exactly the pushforward under the ordered-root map. -/
theorem rootKernel_apply {N : ℕ} (ν : ProbabilityMeasure (Weights N)) (y : Tuple (N + 1)) :
    rootKernel ν y = (ν : Measure (Weights N)).map (interlacingRoots y) := by
  rw [rootKernel, Kernel.map_apply _ (measurable_interlacingRoots N), Kernel.prod_apply,
    Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod,
    Measure.map_map (measurable_interlacingRoots N) measurable_prodMk_left]
  rfl

theorem isClosed_interlaces_right {N : ℕ} (y : Tuple (N + 1)) :
    IsClosed {x : Tuple N | Interlaces x y} := by
  simp only [Interlaces, Set.ofPred_forall]
  apply isClosed_iInter
  intro i
  exact (isClosed_le (Tuple.continuous_entry i) continuous_const).inter
    (isClosed_le continuous_const (Tuple.continuous_entry i))

/-- The root law is concentrated on rows interlacing the supplied top row. -/
theorem rootKernel_interlaces {N : ℕ} (ν : ProbabilityMeasure (Weights N)) (y : Tuple (N + 1)) :
    rootKernel ν y {x | Interlaces x y} = 1 := by
  have hm : Measurable (interlacingRoots y) := (measurable_interlacingRoots N).comp measurable_prodMk_left
  rw [rootKernel_apply, Measure.map_apply hm (isClosed_interlaces_right y).measurableSet]
  have he : interlacingRoots y ⁻¹' {x | Interlaces x y} = Set.univ := by
    ext d
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact (interlacingRoots_spec y d).1
  rw [he, measure_univ]

/-- Probability-measure-valued version, for the weak topology. -/
noncomputable def rootProbability {N : ℕ} (ν : ProbabilityMeasure (Weights N)) (y : Tuple (N + 1)) :
    ProbabilityMeasure (Tuple N) :=
  ((diracProba y).prod ν).map (fun p => interlacingRoots p.1 p.2)

theorem rootProbability_toMeasure {N : ℕ} (ν : ProbabilityMeasure (Weights N)) (y : Tuple (N + 1)) :
    (rootProbability ν y : Measure (Tuple N)) = rootKernel ν y := by
  rw [rootKernel_apply]
  change Measure.map (fun p => interlacingRoots p.1 p.2)
    ((Measure.dirac y).prod (ν : Measure (Weights N))) = _
  rw [Measure.dirac_prod, Measure.map_map (measurable_interlacingRoots N) measurable_prodMk_left]
  rfl

/-- Weak continuity of the root law; bounded continuous test integrals are continuous.
This includes all top-row collisions. -/
theorem continuous_rootProbability {N : ℕ} (ν : ProbabilityMeasure (Weights N)) :
    Continuous (rootProbability ν) :=
  (ProbabilityMeasure.continuous_map (continuous_interlacingRoots N)).comp
    (ProbabilityMeasure.continuous_prod.comp (continuous_diracProba.prodMk continuous_const))

/-- The symmetric Dirichlet probability measure at positive theta. -/
noncomputable def dirichletProbability (N : ℕ) (θ : ℝ) (hθ : 0 < θ) : ProbabilityMeasure (Weights N) :=
  ⟨symmetricDirichlet N θ, symmetricDirichlet_isProbabilityMeasure N hθ⟩

/-- AN Definition 1.1: the Dixon–Anderson Markov link from level N+1 to N. -/
noncomputable def dixonAndersonKernel (N : ℕ) (θ : ℝ) (hθ : 0 < θ) :
    Kernel (Tuple (N + 1)) (Tuple N) := rootKernel (dirichletProbability N θ hθ)

instance dixonAndersonKernel_isMarkovKernel (N : ℕ) (θ : ℝ) (hθ : 0 < θ) :
    IsMarkovKernel (dixonAndersonKernel N θ hθ) := rootKernel_isMarkovKernel _

theorem dixonAndersonKernel_apply (N : ℕ) (θ : ℝ) (hθ : 0 < θ) (y : Tuple (N + 1)) :
    dixonAndersonKernel N θ hθ y = (symmetricDirichlet N θ).map (interlacingRoots y) :=
  rootKernel_apply _ _

/-- Direct sampling formula using the independent Gamma vector. -/
theorem dixonAndersonKernel_gamma_sampling (N : ℕ) (θ : ℝ) (hθ : 0 < θ) (y : Tuple (N + 1)) :
    dixonAndersonKernel N θ hθ y =
      (gammaVector N θ).map (fun u => interlacingRoots y (normalizeGammaVector u)) := by
  have hm : Measurable (interlacingRoots y) :=
    (measurable_interlacingRoots N).comp measurable_prodMk_left
  rw [dixonAndersonKernel_apply, symmetricDirichlet,
    Measure.map_map hm (measurable_normalizeGammaVector N)]
  rfl

theorem dixonAndersonKernel_interlaces (N : ℕ) (θ : ℝ) (hθ : 0 < θ) (y : Tuple (N + 1)) :
    dixonAndersonKernel N θ hθ y {x | Interlaces x y} = 1 := rootKernel_interlaces _ _

/-- Continuity in the top row in the topology of weak convergence of probability measures. -/
theorem continuous_dixonAndersonProbability (N : ℕ) (θ : ℝ) (hθ : 0 < θ) :
    Continuous (rootProbability (dirichletProbability N θ hθ)) := continuous_rootProbability _

/-- The convention used in Assiotis Theorem 4.3: theta is beta/2. -/
noncomputable def betaLink (N : ℕ) (β : ℝ) (hβ : 0 < β) :
    Kernel (Tuple (N + 1)) (Tuple N) :=
  dixonAndersonKernel N (β / 2) (div_pos hβ (by norm_num))

end OV.Orbital


end WeylSourcePart38

/-! Source section: `OV/OrbitalResidues.lean`. -/

/-! # Explicit inverse of the weighted interlacing-root map

For a simple top row, the weights are recovered by evaluating the monic
root polynomial at each top-row point and dividing by the delete-one product.
-/

@[expose] public section WeylSourcePart39

open Polynomial Finset Set

namespace OV.Orbital

noncomputable def residueWeights {N : ℕ} (y : Tuple (N + 1)) (x : Tuple N)
    (j : Fin (N + 1)) : ℝ :=
  (rootPolynomial x).eval (y.x j) / ∏ k ∈ univ.erase j, (y.x j - y.x k)

theorem delete_product_ne_zero {N : ℕ} (y : Tuple (N + 1))
    (hy : Function.Injective y.x) (j : Fin (N + 1)) :
    (∏ k ∈ univ.erase j, (y.x j - y.x k)) ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro k hk
  exact sub_ne_zero.mpr (fun he => (Finset.mem_erase.mp hk).1 (hy he).symm)

/-- The inverse weights reproduce every monic degree-N root polynomial,
without requiring interlacing for this algebraic identity. -/
theorem weightedDeletePolynomial_residueWeights {N : ℕ} (y : Tuple (N + 1))
    (hy : Function.Injective y.x) (x : Tuple N) :
    weightedDeletePolynomial y (residueWeights y x) = rootPolynomial x := by
  apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _ hy
  · intro j
    rw [weightedDeletePolynomial_eval_entry, residueWeights,
      div_mul_cancel₀ _ (delete_product_ne_zero y hy j)]
  · rw [Fintype.card_fin, rootPolynomial_natDegree]
    exact lt_of_le_of_lt (max_le (weightedDeletePolynomial_natDegree_le y _) le_rfl) (Nat.lt_succ_self N)

theorem residueWeights_sum {N : ℕ} (y : Tuple (N + 1))
    (hy : Function.Injective y.x) (x : Tuple N) : ∑ j, residueWeights y x j = 1 := by
  have he := congrArg (fun p : ℝ[X] => p.coeff N) (weightedDeletePolynomial_residueWeights y hy x)
  rw [weightedDeletePolynomial_coeff] at he
  exact he.trans (by simpa only [rootPolynomial_natDegree] using (rootPolynomial_monic x).coeff_natDegree)

/-- The residue formula recovers even boundary weights, including zero weights. -/
theorem residueWeights_interlacingRoots {N : ℕ} (y : Tuple (N + 1))
    (hy : Function.Injective y.x) (d : Weights N) :
    residueWeights y (interlacingRoots y d) = d.val := by
  funext j
  unfold residueWeights
  rw [← (interlacingRoots_spec y d).2, weightedDeletePolynomial_eval_entry,
    mul_div_cancel_right₀ _ (delete_product_ne_zero y hy j)]

theorem continuous_residueWeights {N : ℕ} (y : Tuple (N + 1)) :
    Continuous (residueWeights y) := by
  apply continuous_pi
  intro j
  exact (continuous_root_eval N (y.x j)).div_const _

/-- For simple top rows, two different simplex weights cannot yield the same
ordered root tuple. No strict positivity condition is needed. -/
theorem interlacingRoots_injective {N : ℕ} (y : Tuple (N + 1))
    (hy : Function.Injective y.x) : Function.Injective (interlacingRoots y) := by
  intro d e he
  apply Subtype.ext
  rw [← residueWeights_interlacingRoots y hy d, ← residueWeights_interlacingRoots y hy e, he]

end OV.Orbital


end WeylSourcePart39

/-! Source section: `OV/StrictInterlacing.lean`. -/

/-! # Open interlacing gaps and the signs of the inverse residues -/

@[expose] public section WeylSourcePart40

open Finset Polynomial Set

namespace OV.Orbital

/-- All interlacing inequalities are strict; N=0 is included. -/
def StrictInterlaces {N : ℕ} (x : Tuple N) (y : Tuple (N + 1)) : Prop :=
  ∀ i, x.x i < y.x i.castSucc ∧ y.x i.succ < x.x i

theorem StrictInterlaces.interlaces {N : ℕ} {x : Tuple N} {y : Tuple (N + 1)}
    (h : StrictInterlaces x y) : Interlaces x y := fun i => ⟨(h i).1.le, (h i).2.le⟩

theorem StrictInterlaces.strictAnti {N : ℕ} {x : Tuple N} {y : Tuple (N + 1)}
    (h : StrictInterlaces x y) : StrictAnti x.x := by
  intro i j hij
  have hm : i.succ ≤ j.castSucc := by change i.val + 1 ≤ j.val; omega
  exact ((h j).1.trans_le (y.ordered hm)).trans (h i).2

theorem strictInterlaces_interlacingRoots {N : ℕ} (y : Tuple (N + 1))
    (hy : StrictAnti y.x) (d : Weights N) (hd : ∀ j, 0 < d.val j) :
    StrictInterlaces (interlacingRoots y d) y := by
  have hroot (i : Fin N) :
      (weightedDeletePolynomial y d.val).eval ((interlacingRoots y d).x i) = 0 := by
    rw [(interlacingRoots_spec y d).2, rootPolynomial, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have hend (j : Fin (N + 1)) :
      (weightedDeletePolynomial y d.val).eval (y.x j) ≠ 0 := by
    have h := weighted_eval_sign y hy d.val hd j
    intro he
    rw [he, mul_zero] at h
    exact (lt_irrefl 0) h
  intro i
  have hi := (interlacingRoots_spec y d).1 i
  constructor
  · apply lt_of_le_of_ne hi.1
    intro he
    exact hend i.castSucc (he ▸ hroot i)
  · apply lt_of_le_of_ne hi.2
    intro he
    exact hend i.succ (he.symm ▸ hroot i)

private theorem card_lower_indices {N : ℕ} (j : Fin (N + 1)) :
    #(univ.filter (fun i : Fin N => i.val < j.val)) = j.val := by
  classical
  calc
    _ = #(univ : Finset (Fin j.val)) := by
      apply Finset.card_bij (fun i hi => (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin j.val))
      · intro i hi; exact mem_univ _
      · intro i hi k hk he; exact Fin.ext (congrArg (fun t : Fin j.val => t.val) he)
      · intro k _
        refine ⟨⟨k.val, lt_of_lt_of_le k.isLt (Nat.le_of_lt_succ j.isLt)⟩, ?_, rfl⟩
        exact Finset.mem_filter.mpr ⟨mem_univ _, k.isLt⟩
    _ = _ := by simp

/-- Sign-corrected evaluation of the monic root polynomial. -/
theorem signed_root_eval {N : ℕ} (y : Tuple (N + 1)) (x : Tuple N) (j : Fin (N + 1)) :
    (-1 : ℝ) ^ j.val * (rootPolynomial x).eval (y.x j) =
      ∏ i, if i.val < j.val then x.x i - y.x j else y.x j - x.x i := by
  classical
  have hs : (∏ i : Fin N, if i.val < j.val then (-1 : ℝ) else 1) = (-1 : ℝ) ^ j.val := by
    rw [Finset.prod_ite]
    simp only [Finset.prod_const, one_pow, mul_one, card_lower_indices]
  rw [← hs, rootPolynomial, Polynomial.eval_prod, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  split_ifs <;> ring

theorem signed_root_eval_nonneg {N : ℕ} {y : Tuple (N + 1)} {x : Tuple N}
    (h : Interlaces x y) (j : Fin (N + 1)) :
    0 ≤ (-1 : ℝ) ^ j.val * (rootPolynomial x).eval (y.x j) := by
  rw [signed_root_eval]
  apply Finset.prod_nonneg
  intro i _
  split_ifs with hij
  · have hm : i.succ ≤ j := by change i.val + 1 ≤ j.val; omega
    exact sub_nonneg.mpr ((y.ordered hm).trans (h i).2)
  · have hm : j ≤ i.castSucc := by change j.val ≤ i.val; omega
    exact sub_nonneg.mpr (((h i).1).trans (y.ordered hm))

theorem signed_root_eval_pos {N : ℕ} {y : Tuple (N + 1)} {x : Tuple N}
    (h : StrictInterlaces x y) (j : Fin (N + 1)) :
    0 < (-1 : ℝ) ^ j.val * (rootPolynomial x).eval (y.x j) := by
  rw [signed_root_eval]
  apply Finset.prod_pos
  intro i _
  split_ifs with hij
  · have hm : i.succ ≤ j := by change i.val + 1 ≤ j.val; omega
    exact sub_pos.mpr ((y.ordered hm).trans_lt (h i).2)
  · have hm : j ≤ i.castSucc := by change j.val ≤ i.val; omega
    exact sub_pos.mpr (((h i).1).trans_le (y.ordered hm))

/-- The inverse residues are normalized nonnegative weights on the entire
closed interlacing region, including boundary roots. -/
theorem residueWeights_nonneg {N : ℕ} {y : Tuple (N + 1)} (hy : StrictAnti y.x)
    {x : Tuple N} (h : Interlaces x y) (j : Fin (N + 1)) : 0 ≤ residueWeights y x j := by
  have he : residueWeights y x j =
      ((-1 : ℝ) ^ j.val * (rootPolynomial x).eval (y.x j)) /
        ((-1 : ℝ) ^ j.val * ∏ k ∈ univ.erase j, (y.x j - y.x k)) := by
    rw [mul_div_mul_left _ _ (pow_ne_zero _ (by norm_num : (-1 : ℝ) ≠ 0))]
    rfl
  rw [he]
  exact div_nonneg (signed_root_eval_nonneg h j) (delete_product_sign y hy j).le

theorem residueWeights_pos {N : ℕ} {y : Tuple (N + 1)} (hy : StrictAnti y.x)
    {x : Tuple N} (h : StrictInterlaces x y) (j : Fin (N + 1)) : 0 < residueWeights y x j := by
  have hn := signed_root_eval_pos h j
  have hd := delete_product_sign y hy j
  have he : residueWeights y x j =
      ((-1 : ℝ) ^ j.val * (rootPolynomial x).eval (y.x j)) /
        ((-1 : ℝ) ^ j.val * ∏ k ∈ univ.erase j, (y.x j - y.x k)) := by
    rw [mul_div_mul_left _ _ (pow_ne_zero _ (by norm_num : (-1 : ℝ) ≠ 0))]
    rfl
  rw [he]
  exact div_pos hn hd

end OV.Orbital


end WeylSourcePart40

/-! Source section: `OV/AlternatingPolynomialRoots.lean`. -/

/-! # Recovering roots from alternating values at a larger test row -/

@[expose] public section WeylSourcePart41

open Polynomial Finset

namespace OV.Orbital

/-- Lagrange interpolation applies to any monic polynomial of the right
degree, before its real-rootedness has been established. -/
theorem weightedDeletePolynomial_interpolate {N : ℕ} (z : Tuple (N + 1))
    (hz : Function.Injective z.x) (p : ℝ[X]) (hp : p.natDegree ≤ N) :
    weightedDeletePolynomial z (fun j => p.eval (z.x j) /
      ∏ k ∈ univ.erase j, (z.x j - z.x k)) = p := by
  apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _ hz
  · intro j
    rw [weightedDeletePolynomial_eval_entry, div_mul_cancel₀ _ (delete_product_ne_zero z hz j)]
  · rw [Fintype.card_fin]
    exact lt_of_le_of_lt (max_le (weightedDeletePolynomial_natDegree_le z _) hp) (Nat.lt_succ_self N)

/-- Alternating nonzero endpoint values give the strict root representation
using the already constructed weighted-root map. -/
theorem exists_roots_of_alternating {N : ℕ} (z : Tuple (N + 2)) (hz : StrictAnti z.x)
    (p : ℝ[X]) (hp : p.IsMonicOfDegree (N + 1))
    (hsign : ∀ j, 0 < (-1 : ℝ) ^ j.val * p.eval (z.x j)) :
    ∃ y : Tuple (N + 1), StrictInterlaces y z ∧ p = rootPolynomial y := by
  let d (j : Fin (N + 2)) := p.eval (z.x j) / ∏ k ∈ univ.erase j, (z.x j - z.x k)
  have hd (j) : 0 < d j := by
    have he : d j = ((-1 : ℝ) ^ j.val * p.eval (z.x j)) /
        ((-1 : ℝ) ^ j.val * ∏ k ∈ univ.erase j, (z.x j - z.x k)) := by
      rw [mul_div_mul_left _ _ (pow_ne_zero _ (by norm_num : (-1 : ℝ) ≠ 0))]
    rw [he]
    exact div_pos (hsign j) (delete_product_sign z hz j)
  have he : weightedDeletePolynomial z d = p := weightedDeletePolynomial_interpolate z hz.injective p hp.natDegree_eq.le
  have hsum : ∑ j, d j = 1 := by
    have hh := congrArg (fun q : ℝ[X] => q.coeff (N + 1)) he
    rw [weightedDeletePolynomial_coeff] at hh
    exact hh.trans (by simpa only [hp.natDegree_eq] using hp.monic.coeff_natDegree)
  let w : Weights (N + 1) := ⟨d, (fun j => (hd j).le), hsum⟩
  refine ⟨interlacingRoots z w, strictInterlaces_interlacingRoots z hz w hd, ?_⟩
  exact he.symm.trans (interlacingRoots_spec z w).2

theorem strictAnti_snoc {N : ℕ} (f : Fin N → ℝ) (hf : StrictAnti f) (L : ℝ)
    (hL : ∀ i, L < f i) : StrictAnti (Fin.snoc f L) := by
  intro i j hij
  induction j using Fin.lastCases with
  | last =>
    induction i using Fin.lastCases with
    | last => exact (lt_irrefl _ hij).elim
    | cast i => simpa using hL i
  | cast j =>
    induction i using Fin.lastCases with
    | last => have := j.isLt; simp only [Fin.lt_def, Fin.val_last, Fin.val_castSucc] at hij; omega
    | cast i => simpa using hf (show i < j by exact hij)

theorem strictAnti_cons {N : ℕ} (f : Fin N → ℝ) (hf : StrictAnti f) (R : ℝ)
    (hR : ∀ i, f i < R) : StrictAnti (Fin.cons R f) := by
  intro i j hij
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero => exact (lt_irrefl _ hij).elim
    | succ j => simpa using hR j
  | succ i =>
    induction j using Fin.cases with
    | zero => exact (Fin.not_lt_zero _ hij).elim
    | succ j => simpa using hf (Fin.succ_lt_succ_iff.mp hij)

end OV.Orbital


end WeylSourcePart41

/-! Source section: `OV/BorderedRoots.lean`. -/

/-! # Strict reverse interlacing roots for positive Neretin residues -/

@[expose] public section WeylSourcePart42

open Polynomial Finset Set

namespace OV.Orbital

theorem coordinate_delete_product_sign {N : ℕ} (x : Tuple N) (hx : StrictAnti x.x) (i : Fin N) :
    0 < (-1 : ℝ) ^ i.val * ∏ k ∈ univ.erase i, (x.x i - x.x k) := by
  cases N with
  | zero => exact Fin.elim0 i
  | succ N => exact delete_product_sign x hx i

/-- The reverse map has one larger root tuple, strictly interlacing the fixed
lower row, for every positive residue vector and every real trace increment. -/
theorem exists_bordered_roots {N : ℕ} (x : Tuple N) (hx : StrictAnti x.x)
    (ξ : Fin N → ℝ) (hξ : ∀ i, 0 < ξ i) (η : ℝ) :
    ∃ y : Tuple (N + 1), StrictInterlaces x y ∧ borderedPolynomial x ξ η = rootPolynomial y := by
  let p := borderedPolynomial x ξ η
  have hp := borderedPolynomial_isMonicOfDegree x ξ η
  obtain ⟨a, ha⟩ := Polynomial.exists_min_root p hp.monic.ne_zero
  obtain ⟨b, hb⟩ := Polynomial.exists_max_root p hp.monic.ne_zero
  let S := ∑ i, |x.x i|
  have hS : 0 ≤ S := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  have hi (i : Fin N) : |x.x i| ≤ S :=
    Finset.single_le_sum (fun j _ => abs_nonneg (x.x j)) (mem_univ i)
  let A := |a| + |b| + S + 1
  have hA : 0 < A := by dsimp [A]; positivity
  have haA : -A < a := by dsimp [A]; linarith [neg_abs_le a, abs_nonneg b]
  have hbA : b < A := by dsimp [A]; linarith [le_abs_self b, abs_nonneg a]
  have hxA (i : Fin N) : -A < x.x i ∧ x.x i < A := by
    dsimp [A]
    constructor <;> linarith [hi i, neg_abs_le (x.x i), le_abs_self (x.x i), abs_nonneg a, abs_nonneg b]
  have hpA : 0 < p.eval A := Polynomial.zero_lt_eval_of_roots_lt_of_leadingCoeff_nonneg
    (fun z hz => (hb z hz).trans_lt hbA) (by rw [hp.leadingCoeff_eq]; norm_num)
  have hpL : 0 < (-1 : ℝ) ^ (N + 1) * p.eval (-A) := by
    have he := Polynomial.zero_lt_negOnePow_mul_eval_of_lt_roots_of_leadingCoeff_nonneg
      (fun z hz => haA.trans_le (ha z hz)) (show 0 ≤ p.leadingCoeff by rw [hp.leadingCoeff_eq]; norm_num)
    have hdeg : p.natDegree = N + 1 := hp.natDegree_eq
    simpa only [hdeg, Int.cast_negOnePow_natCast] using he
  let f : Fin (N + 2) → ℝ := Fin.cons A (Fin.snoc x.x (-A))
  have hf : StrictAnti f := by
    apply strictAnti_cons _ (strictAnti_snoc x.x hx (-A) (fun i => (hxA i).1))
    intro i
    induction i using Fin.lastCases with
    | last => simpa using (show -A < A by linarith)
    | cast i => simpa using (hxA i).2
  let z : Tuple (N + 2) := ⟨f, hf.antitone⟩
  have hsign (j : Fin (N + 2)) : 0 < (-1 : ℝ) ^ j.val * p.eval (z.x j) := by
    induction j using Fin.cases with
    | zero => simpa [z, f] using hpA
    | succ j =>
      induction j using Fin.lastCases with
      | last => simpa [z, f] using hpL
      | cast j =>
        have hpos := mul_pos (hξ j) (coordinate_delete_product_sign x hx j)
        simp only [z, f, Fin.cons_succ, Fin.snoc_castSucc, Fin.val_succ, Fin.val_castSucc]
        change 0 < (-1 : ℝ) ^ (j.val + 1) * (borderedPolynomial x ξ η).eval (x.x j)
        rw [borderedPolynomial_eval_entry, pow_succ]
        nlinarith [hpos]
  obtain ⟨y, hy, he⟩ := exists_roots_of_alternating z hf p hp hsign
  refine ⟨y, ?_, he⟩
  intro i
  constructor
  · simpa only [z, f, Fin.cons_succ, Fin.snoc_castSucc] using (hy i.castSucc).2
  · have hi := (hy i.succ).1
    have heidx : i.succ.castSucc = i.castSucc.succ := by apply Fin.ext; rfl
    rw [heidx] at hi
    simpa only [z, f, Fin.cons_succ, Fin.snoc_castSucc] using hi

noncomputable def borderedRoots {N : ℕ} (x : Tuple N) (hx : StrictAnti x.x)
    (ξ : Fin N → ℝ) (hξ : ∀ i, 0 < ξ i) (η : ℝ) : Tuple (N + 1) :=
  Classical.choose (exists_bordered_roots x hx ξ hξ η)

theorem borderedRoots_spec {N : ℕ} (x : Tuple N) (hx : StrictAnti x.x)
    (ξ : Fin N → ℝ) (hξ : ∀ i, 0 < ξ i) (η : ℝ) :
    StrictInterlaces x (borderedRoots x hx ξ hξ η) ∧
      borderedPolynomial x ξ η = rootPolynomial (borderedRoots x hx ξ hξ η) :=
  Classical.choose_spec (exists_bordered_roots x hx ξ hξ η)

end OV.Orbital


end WeylSourcePart42

/-! Source section: `OV/ReverseResidues.lean`. -/

/-! # Inverse residues and trace for Neretin's reverse substitution -/

@[expose] public section WeylSourcePart43

open Polynomial Finset Matrix

namespace OV.Orbital

noncomputable def reverseResidues {N : ℕ} (x : Tuple N) (y : Tuple (N + 1)) (i : Fin N) : ℝ :=
  -(rootPolynomial y).eval (x.x i) / ∏ k ∈ univ.erase i, (x.x i - x.x k)

noncomputable def traceIncrement {N : ℕ} (x : Tuple N) (y : Tuple (N + 1)) : ℝ :=
  (∑ j, y.x j) - ∑ i, x.x i

theorem coordinate_delete_product_ne_zero {N : ℕ} (x : Tuple N) (hx : Function.Injective x.x) (i : Fin N) :
    (∏ k ∈ univ.erase i, (x.x i - x.x k)) ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro k hk
  exact sub_ne_zero.mpr (fun he => (Finset.mem_erase.mp hk).1 (hx he).symm)

theorem rootPolynomial_coeff_trace {N : ℕ} (y : Tuple (N + 1)) :
    (rootPolynomial y).coeff N = -∑ j, y.x j := by
  have h := Polynomial.prod_X_sub_C_coeff_card_pred univ y.x (by simp)
  simpa only [Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel, rootPolynomial] using h

/-- N distinct evaluations and the two highest coefficients determine a
monic polynomial of degree N+1, including the empty-node case N=0. -/
theorem eq_of_monic_trace_and_evals {N : ℕ} (x : Fin N → ℝ) (hx : Function.Injective x)
    (p q : ℝ[X]) (hp : p.IsMonicOfDegree (N + 1)) (hq : q.IsMonicOfDegree (N + 1))
    (hc : p.coeff N = q.coeff N) (he : ∀ i, p.eval (x i) = q.eval (x i)) : p = q := by
  by_contra hn
  have hr : p - q ≠ 0 := sub_ne_zero.mpr hn
  have hd := hp.natDegree_sub_lt (by omega) hq
  have hz : (p - q).coeff N = 0 := by rw [Polynomial.coeff_sub, hc, sub_self]
  have hne : (p - q).natDegree ≠ N := by
    intro h
    apply (Polynomial.leadingCoeff_ne_zero.mpr hr)
    rw [← Polynomial.coeff_natDegree, h, hz]
  have hdeg : (p - q).natDegree < N := by omega
  apply hr
  apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hx
  · intro i; simp only [Polynomial.eval_sub, he i, sub_self]
  · simpa only [Fintype.card_fin] using hdeg

/-- The reverse residues reproduce the original top polynomial, without
requiring interlacing for this algebraic identity. -/
theorem borderedPolynomial_reverseResidues {N : ℕ} (x : Tuple N) (hx : Function.Injective x.x)
    (y : Tuple (N + 1)) :
    borderedPolynomial x (reverseResidues x y) (traceIncrement x y) = rootPolynomial y := by
  apply eq_of_monic_trace_and_evals x.x hx _ _
    (borderedPolynomial_isMonicOfDegree _ _ _) ⟨rootPolynomial_natDegree y, rootPolynomial_monic y⟩
  · rw [borderedPolynomial_coeff_trace, rootPolynomial_coeff_trace, traceIncrement]
    ring
  · intro i
    rw [borderedPolynomial_eval_entry, reverseResidues]
    have hd := coordinate_delete_product_ne_zero x hx i
    field_simp

/-- Sign of the top polynomial at a strictly interlacing lower coordinate. -/
theorem signed_top_eval_pos {N : ℕ} (x : Tuple N) (y : Tuple (N + 1))
    (h : StrictInterlaces x y) (i : Fin N) :
    0 < (-1 : ℝ) ^ (i.val + 1) * (rootPolynomial y).eval (x.x i) := by
  let z : Tuple (N + 2) := ⟨fun _ => x.x i, fun _ _ _ => le_rfl⟩
  have he := signed_root_eval z y i.succ.castSucc
  change (-1 : ℝ) ^ (i.val + 1) * (rootPolynomial y).eval (x.x i) = _ at he
  rw [he]
  apply Finset.prod_pos
  intro j _
  split_ifs with hji
  · have hm : j ≤ i.castSucc := by change j.val ≤ i.val; change j.val < i.val + 1 at hji; omega
    exact sub_pos.mpr ((h i).1.trans_le (y.ordered hm))
  · have hm : i.succ ≤ j := by change i.val + 1 ≤ j.val; change ¬j.val < i.val + 1 at hji; omega
    exact sub_pos.mpr ((y.ordered hm).trans_lt (h i).2)

theorem reverseResidues_pos {N : ℕ} (x : Tuple N) (hx : StrictAnti x.x) (y : Tuple (N + 1))
    (h : StrictInterlaces x y) (i : Fin N) : 0 < reverseResidues x y i := by
  have hn := signed_top_eval_pos x y h i
  have hd := coordinate_delete_product_sign x hx i
  have he : reverseResidues x y i =
      ((-1 : ℝ) ^ i.val * -(rootPolynomial y).eval (x.x i)) /
        ((-1 : ℝ) ^ i.val * ∏ k ∈ univ.erase i, (x.x i - x.x k)) := by
    rw [mul_div_mul_left _ _ (pow_ne_zero _ (by norm_num : (-1 : ℝ) ≠ 0))]
    rfl
  rw [he]
  apply div_pos _ hd
  rw [pow_succ] at hn
  nlinarith

theorem reverseResidues_borderedRoots {N : ℕ} (x : Tuple N) (hx : StrictAnti x.x)
    (ξ : Fin N → ℝ) (hξ : ∀ i, 0 < ξ i) (η : ℝ) :
    reverseResidues x (borderedRoots x hx ξ hξ η) = ξ := by
  funext i
  unfold reverseResidues
  rw [← (borderedRoots_spec x hx ξ hξ η).2, borderedPolynomial_eval_entry]
  have hd := coordinate_delete_product_ne_zero x hx.injective i
  field_simp

theorem traceIncrement_borderedRoots {N : ℕ} (x : Tuple N) (hx : StrictAnti x.x)
    (ξ : Fin N → ℝ) (hξ : ∀ i, 0 < ξ i) (η : ℝ) :
    traceIncrement x (borderedRoots x hx ξ hξ η) = η := by
  have he := congrArg (fun p : ℝ[X] => p.coeff N) (borderedRoots_spec x hx ξ hξ η).2
  rw [borderedPolynomial_coeff_trace, rootPolynomial_coeff_trace] at he
  unfold traceIncrement
  linarith

theorem borderedRoots_reverseResidues {N : ℕ} (x : Tuple N) (hx : StrictAnti x.x)
    (y : Tuple (N + 1)) (h : StrictInterlaces x y) :
    borderedRoots x hx (reverseResidues x y) (reverseResidues_pos x hx y h) (traceIncrement x y) = y := by
  apply rootPolynomial_injective (N + 1)
  exact (borderedRoots_spec x hx _ _ _).2.symm.trans (borderedPolynomial_reverseResidues x hx.injective y)

end OV.Orbital


end WeylSourcePart43

/-! Source section: `OV/BorderedPositivity.lean`. -/

/-! # The positive domain in Neretin's reverse substitution -/

@[expose] public section WeylSourcePart44

open Polynomial Finset

namespace OV.Orbital

theorem rootPolynomial_eval_zero {N : ℕ} (x : Tuple N) :
    (rootPolynomial x).eval 0 = (-1 : ℝ) ^ N * ∏ i, x.x i := by
  simp only [rootPolynomial, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, zero_sub]
  rw [Finset.prod_neg]
  simp

theorem coordinateDeletePolynomial_eval_div {N : ℕ} (x : Tuple N) (i : Fin N) (t : ℝ)
    (ht : t ≠ x.x i) :
    (coordinateDeletePolynomial x.x i).eval t = (rootPolynomial x).eval t / (t - x.x i) := by
  apply (eq_div_iff (sub_ne_zero.mpr ht)).mpr
  simp only [coordinateDeletePolynomial, rootPolynomial, Polynomial.eval_prod, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C]
  simpa only [mul_comm] using Finset.mul_prod_erase univ (fun k : Fin N => t - x.x k) (mem_univ i)

theorem borderedPolynomial_eval_factor {N : ℕ} (x : Tuple N) (ξ : Fin N → ℝ) (η t : ℝ)
    (ht : ∀ i, t ≠ x.x i) :
    (borderedPolynomial x ξ η).eval t =
      (rootPolynomial x).eval t * (t - η - ∑ i, ξ i / (t - x.x i)) := by
  simp only [borderedPolynomial, residuePolynomial, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_finsetSum]
  simp_rw [coordinateDeletePolynomial_eval_div x _ t (ht _)]
  rw [mul_sub, Finset.mul_sum]
  congr 1
  · ring
  · apply Finset.sum_congr rfl
    intro i _
    ring

/-- Product of the larger roots in terms of the residue and trace coordinates.
This identity is valid before imposing positivity on the larger row. -/
theorem bordered_roots_product {N : ℕ} (x : Tuple N) (ξ : Fin N → ℝ) (η : ℝ)
    (hx : ∀ i, x.x i ≠ 0) (y : Tuple (N + 1))
    (he : borderedPolynomial x ξ η = rootPolynomial y) :
    (∏ j, y.x j) = (∏ i, x.x i) * (η - ∑ i, ξ i / x.x i) := by
  have hp := borderedPolynomial_eval_factor x ξ η 0 (fun i => (hx i).symm)
  rw [he, rootPolynomial_eval_zero, rootPolynomial_eval_zero] at hp
  simp only [zero_sub, div_neg, Finset.sum_neg_distrib, sub_neg_eq_add] at hp
  have hc : (-1 : ℝ) ^ (N + 1) * (∏ j, y.x j) =
      (-1 : ℝ) ^ (N + 1) * ((∏ i, x.x i) * (η - ∑ i, ξ i / x.x i)) := by
    rw [hp, pow_succ]
    ring
  exact mul_left_cancel₀ (pow_ne_zero _ (by norm_num : (-1 : ℝ) ≠ 0)) hc

theorem positive_top_iff_positive_product {N : ℕ} (x : Tuple N) (hx : ∀ i, 0 < x.x i)
    (y : Tuple (N + 1)) (h : StrictInterlaces x y) :
    (∀ j, 0 < y.x j) ↔ 0 < ∏ j, y.x j := by
  constructor
  · intro hy; exact Finset.prod_pos (fun j _ => hy j)
  · intro hp
    have hi (i : Fin N) : 0 < y.x i.castSucc := (hx i).trans (h i).1
    have hprod : 0 < ∏ i : Fin N, y.x i.castSucc := Finset.prod_pos (fun i _ => hi i)
    rw [Fin.prod_univ_castSucc] at hp
    have hlast : 0 < y.x (Fin.last N) := (mul_pos_iff_of_pos_left hprod).mp hp
    intro j
    induction j using Fin.lastCases with
    | last => exact hlast
    | cast j => exact hi j

/-- Neretin Lemma 2.3(b), with the source's trace-coordinate inequality. -/
theorem borderedRoots_positive_iff {N : ℕ} (x : Tuple N) (hx : StrictAnti x.x)
    (hx0 : ∀ i, 0 < x.x i) (ξ : Fin N → ℝ) (hξ : ∀ i, 0 < ξ i) (η : ℝ) :
    (∀ j, 0 < (borderedRoots x hx ξ hξ η).x j) ↔ (∑ i, ξ i / x.x i) < η := by
  rw [positive_top_iff_positive_product x hx0 _ (borderedRoots_spec x hx ξ hξ η).1,
    bordered_roots_product x ξ η (fun i => (hx0 i).ne') _ (borderedRoots_spec x hx ξ hξ η).2]
  rw [mul_pos_iff_of_pos_left (Finset.prod_pos (fun i _ => hx0 i)), sub_pos]

end OV.Orbital


end WeylSourcePart44

/-! Source section: `OV/HermitianBorderSpectrum.lean`. -/

/-! # The characteristic polynomial and spectrum of a diagonal Hermitian border -/

@[expose] public section WeylSourcePart45

open Matrix Polynomial Finset

namespace OV.MatrixModel

open OV.Orbital

theorem charmatrix_border_diagonal {N : ℕ} (x : Tuple N) (v : Fin N → ℂ) (t : ℝ) :
    (borderHermitian (diagonal x) v t).val.charmatrix =
      arrowMatrix (fun i => (X : ℂ[X]) - C (x.x i : ℂ)) (fun i => -C (v i))
        (fun i => -C (star (v i))) (X - C (t : ℂ)) := by
  ext i j
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => simp [Matrix.charmatrix_apply_eq, arrowMatrix]
    | cast j =>
      have hne : Fin.last N ≠ j.castSucc := by intro h; have := congrArg Fin.val h; simp at this; omega
      simp [Matrix.charmatrix_apply_ne _ _ _ hne, arrowMatrix]
  | cast i =>
    induction j using Fin.lastCases with
    | last =>
      simp [arrowMatrix]
    | cast j =>
      by_cases hij : i = j
      · subst j
        simp [Matrix.charmatrix_apply_eq, diagonal, arrowMatrix]
      · simp [diagonal, arrowMatrix, hij]

theorem charpoly_border_diagonal {N : ℕ} (x : Tuple N) (v : Fin N → ℂ) (t : ℝ) :
    (borderHermitian (diagonal x) v t).val.charpoly =
      (borderedPolynomial x (fun i => Complex.normSq (v i)) t).map (algebraMap ℝ ℂ) := by
  rw [Matrix.charpoly, charmatrix_border_diagonal,
    det_arrowMatrix_domain _ _ _ _ (fun i => Polynomial.X_sub_C_ne_zero _)]
  have hc (i : Fin N) : (-C (star (v i))) * (-C (v i)) = C (Complex.normSq (v i) : ℂ) := by
    rw [neg_mul_neg, ← Polynomial.C_mul]
    congr 1
    simpa [mul_comm] using Complex.mul_conj (v i)
  simp_rw [hc]
  change _ = (Polynomial.mapRingHom (algebraMap ℝ ℂ)) (borderedPolynomial x (fun i => Complex.normSq (v i)) t)
  simp only [borderedPolynomial, residuePolynomial, rootPolynomial, coordinateDeletePolynomial,
    map_sub, map_mul, map_sum, map_prod, Polynomial.coe_mapRingHom,
    Polynomial.map_X, Polynomial.map_C]
  rfl

/-- Positive residues identify the full ordered spectrum, with no assumed
matrix spectral formula or eigenvalue density. -/
theorem eigenvalues_border_diagonal {N : ℕ} (x : Tuple N) (hx : StrictAnti x.x)
    (v : Fin N → ℂ) (hv : ∀ i, v i ≠ 0) (t : ℝ) :
    eigenvalues (borderHermitian (diagonal x) v t) =
      borderedRoots x hx (fun i => Complex.normSq (v i))
        (fun i => Complex.normSq_pos.mpr (hv i)) t := by
  let y := borderedRoots x hx (fun i => Complex.normSq (v i)) (fun i => Complex.normSq_pos.mpr (hv i)) t
  apply Orbital.rootPolynomial_injective (N + 1)
  apply Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective
  rw [← (borderedRoots_spec x hx _ (fun i => Complex.normSq_pos.mpr (hv i)) t).2]
  rw [← charpoly_border_diagonal]
  change (Polynomial.mapRingHom (algebraMap ℝ ℂ)) (rootPolynomial (eigenvalues (borderHermitian (diagonal x) v t))) = _
  simp only [rootPolynomial, map_prod, map_sub, Polynomial.coe_mapRingHom, Polynomial.map_X, Polynomial.map_C]
  exact (charpoly_eq _).symm

end OV.MatrixModel


end WeylSourcePart45
