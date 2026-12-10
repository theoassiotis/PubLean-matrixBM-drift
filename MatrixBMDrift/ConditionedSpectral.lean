module

public import MatrixBMDrift.DiffusionEigenfunction
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import InterlacingDiffusions.Analysis.KarlinMcGregor
public import Mathlib.LinearAlgebra.Matrix.Nonsingular
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Data.Finset.Sort
public import Mathlib.Topology.Instances.EReal.Lemmas

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace MatrixBMDrift

/-- A real probability density is integrable, including its raw signed formula. -/
theorem HasDensityOn.integrable_of_probability {E : Type*} [MeasurableSpace E]
    {ν μ : Measure E} {I : Set E} {f : E → ℝ} [IsProbabilityMeasure ν]
    (h : HasDensityOn ν μ I f) : Integrable f (μ.restrict I) := by
  have hm : (∫⁻ y, ENNReal.ofReal (f y) ∂μ.restrict I) = 1 := by
    calc
      _ = densityOn μ I f Set.univ := by simp [densityOn, withDensity_apply]
      _ = 1 := by rw [← h.2.2]; exact measure_univ
  exact (lintegral_ofReal_ne_top_iff_integrable
    h.1.aestronglyMeasurable h.2.1).mp (by rw [hm]; exact ENNReal.one_ne_top)

/-- Unit mass of a transition determines the integral of its real density. -/
theorem HasDensityOn.integral_eq_one {E : Type*} [MeasurableSpace E]
    {ν μ : Measure E} {I : Set E} {f : E → ℝ} [IsProbabilityMeasure ν]
    (h : HasDensityOn ν μ I f) : (∫ y in I, f y ∂μ) = 1 := by
  have hm : (∫⁻ y, ENNReal.ofReal (f y) ∂μ.restrict I) = 1 := by
    calc
      _ = densityOn μ I f Set.univ := by simp [densityOn, withDensity_apply]
      _ = 1 := by rw [← h.2.2]; exact measure_univ
  rw [integral_eq_lintegral_of_nonneg_ae h.2.1 h.1.aestronglyMeasurable, hm]
  simp

/-- Scalar eigenfunction convolution, derived solely from transformed transition mass. -/
theorem DiffusionFamily.IsAdmissibleAt.scalar_spectral_integral
    {D : DiffusionFamily} {rate x : ℝ} (h : D.IsAdmissibleAt rate)
    (hx : x ∈ D.interval) {t : Time} (ht : 0 < t) :
    Integrable (fun y => D.p t x y * D.eigenfunction rate y) (volume.restrict D.interval) ∧
      (∫ y in D.interval, D.p t x y * D.eigenfunction rate y) =
        Real.exp (rate * (t : ℝ)) * D.eigenfunction rate x := by
  let q := fun y => Real.exp (-rate * (t : ℝ)) *
    (D.eigenfunction rate y / D.eigenfunction rate x) * D.p t x y
  let _ := (D.transitions rate).isMarkov t
  have hd : HasDensityOn ((D.transitions rate).kernel t x) volume D.interval q :=
    (h.2.2.2 x hx).2.2.2 t ht
  have hψ := (h.2.2.1 x hx).ne'
  have heq : (fun y => D.p t x y * D.eigenfunction rate y) =
      fun y => (Real.exp (rate * (t : ℝ)) * D.eigenfunction rate x) * q y := by
    funext y
    dsimp [q]
    rw [neg_mul, Real.exp_neg]
    field_simp
  rw [heq]
  exact ⟨hd.integrable_of_probability.const_mul _, by
    rw [integral_const_mul, hd.integral_eq_one, mul_one]⟩

/-- Restricting each scalar coordinate and then ordering is the ambient chamber measure. -/
theorem restrict_pi_orderedIn (I : Set ℝ) (n : ℕ) :
    (Measure.pi (fun _ : Fin n => volume.restrict I)).restrict {x | StrictMono x} =
      (volume : Measure (Row n)).restrict (orderedIn I n) := by
  have hm : MeasurableSet {x : Row n | StrictMono x} := by
    simp only [StrictMono, Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => measurableSet_lt (measurable_pi_apply i)
        (measurable_pi_apply j)
  rw [← Measure.restrict_pi_pi, ← volume_pi, Measure.restrict_restrict hm]
  congr 1
  ext x
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_univ_pi, orderedIn]
  exact and_comm

set_option backward.isDefEq.respectTransparency false in
/-- The scalar spectral factors multiply to the exponential of the sum of rates. -/
theorem determinantH_exp_rates {n : ℕ} (ψ : ℝ → ℝ → ℝ) (rate x : Row n) (s : ℝ) :
    (Matrix.of fun i j : Fin n => Real.exp (rate j * s) * ψ (rate j) (x i)).det =
      Real.exp ((∑ i, rate i) * s) * determinantH ψ rate x := by
  rw [← Matrix.det_transpose]
  change (Matrix.of fun i j : Fin n => Real.exp (rate i * s) * ψ (rate i) (x j)).det = _
  calc
    _ = (∏ i, Real.exp (rate i * s)) * determinantH ψ rate x := by
      simpa only [Matrix.of_apply, determinantH] using
        Matrix.det_mul_column (fun i => Real.exp (rate i * s))
          (Matrix.of fun i j => ψ (rate i) (x j))
    _ = _ := by
      congr 1
      rw [← Real.exp_sum]
      congr 1
      exact (Finset.sum_mul ..).symm

/-- Equation (12): the ordered determinant kernel has the determinant eigenfunction.
Scalar integrability is derived from unit mass of the admissible transformed transitions. -/
theorem ordered_spectral_integral_of_admissibleAt
    {D : DiffusionFamily} {n : ℕ} (rate : Row n)
    (h : ∀ i, D.IsAdmissibleAt (rate i)) (x : Row n) (hx : ∀ i, x i ∈ D.interval)
    {t : Time} (ht : 0 < t) :
    IntegrableOn (fun y =>
      (Matrix.of fun i j : Fin n => D.p t (x i) (y j)).det *
        determinantH D.eigenfunction rate y) (orderedIn D.interval n) ∧
      (∫ y in orderedIn D.interval n,
        (Matrix.of fun i j : Fin n => D.p t (x i) (y j)).det *
          determinantH D.eigenfunction rate y) =
        Real.exp ((∑ i, rate i) * (t : ℝ)) * determinantH D.eigenfunction rate x := by
  let μ := volume.restrict D.interval
  have hs i j := (h j).scalar_spectral_integral (hx i) ht
  have hm : (Measure.pi (fun _ : Fin n => μ)).restrict
      (InterlacingDiffusions.strictChamber n) =
      (volume : Measure (Row n)).restrict (orderedIn D.interval n) :=
    restrict_pi_orderedIn D.interval n
  have hi := InterlacingDiffusions.integrableOn_ordered_andreief μ
    (fun i y => D.p t (x i) y) (fun j y => D.eigenfunction (rate j) y)
    (fun i j => (hs i j).1)
  have he := InterlacingDiffusions.integral_ordered_andreief μ
    (fun i y => D.p t (x i) y) (fun j y => D.eigenfunction (rate j) y)
    (fun i j => (hs i j).1)
  change Integrable _ ((Measure.pi (fun _ : Fin n => μ)).restrict
    (InterlacingDiffusions.strictChamber n)) at hi
  rw [hm] at hi he
  refine ⟨hi, ?_⟩
  apply he.trans
  have hentry : (Matrix.of fun i j : Fin n =>
      ∫ y, D.p t (x i) y * D.eigenfunction (rate j) y ∂μ) =
      Matrix.of (fun i j : Fin n =>
        Real.exp (rate j * (t : ℝ)) * D.eigenfunction (rate j) (x i)) := by
    ext i j
    exact (hs i j).2
  rw [hentry, determinantH_exp_rates]

/-- Equation (12) under the paper's Section 3 admissibility hypothesis. -/
theorem DiffusionFamily.IsAdmissible.ordered_spectral_integral
    {D : DiffusionFamily} (h : D.IsAdmissible) {n : ℕ} (rate : Row n)
    (hnonneg : ∀ i, 0 ≤ rate i) (x : Row n) (hx : ∀ i, x i ∈ D.interval)
    {t : Time} (ht : 0 < t) :
    IntegrableOn (fun y => (Matrix.of fun i j : Fin n => D.p t (x i) (y j)).det *
      determinantH D.eigenfunction rate y) (orderedIn D.interval n) ∧
    (∫ y in orderedIn D.interval n, (Matrix.of fun i j : Fin n => D.p t (x i) (y j)).det *
      determinantH D.eigenfunction rate y) =
      Real.exp ((∑ i, rate i) * (t : ℝ)) * determinantH D.eigenfunction rate x :=
  ordered_spectral_integral_of_admissibleAt rate (fun i => h.2 _ (hnonneg i)) x hx ht

private def twiceSmoothOn (J : Set ℝ) : Submodule ℝ (ℝ → ℝ) where
  carrier := {f | ContDiffOn ℝ 2 f J}
  zero_mem' := contDiffOn_const
  add_mem' hf hg := hf.add hg
  smul_mem' c _ hf := hf.const_smul c

private noncomputable def localGeneratorLinear (a b : ℝ → ℝ)
    {J : Set ℝ} (hJ : IsOpen J) : twiceSmoothOn J →ₗ[ℝ] (ℝ → ℝ) where
  toFun f := J.indicator (diffusionGenerator a b f)
  map_add' f g := by
    ext x
    by_cases hx : x ∈ J
    · have hf := f.property.contDiffAt (hJ.mem_nhds hx)
      have hg := g.property.contDiffAt (hJ.mem_nhds hx)
      simp only [Set.indicator_of_mem hx, Submodule.coe_add, Pi.add_apply,
        diffusionGenerator]
      rw [iteratedDeriv_add hf hg,
        deriv_add (hf.differentiableAt (by norm_num)) (hg.differentiableAt (by norm_num))]
      ring
    · simp [Set.indicator_of_notMem hx]
  map_smul' c f := by
    ext x
    by_cases hx : x ∈ J
    · simp only [Set.indicator_of_mem hx, Submodule.coe_smul, Pi.smul_apply,
        smul_eq_mul, diffusionGenerator, RingHom.id_apply]
      change a x * iteratedDeriv 2 (fun y => c * (f : ℝ → ℝ) y) x +
        b x * deriv (fun y => c * (f : ℝ → ℝ) y) x = _
      rw [iteratedDeriv_const_mul_field, deriv_const_mul_field]
      ring
    · simp [Set.indicator_of_notMem hx]

/-- The local generator gives independence of eigenfunctions with distinct eigenvalues.
The linear extension is used only to invoke the usual distinct-eigenvector theorem. -/
theorem linearIndependent_local_generator {ι : Type*} (a b : ℝ → ℝ)
    (ψ : ι → ℝ → ℝ) (rate : ι → ℝ) {J : Set ℝ} (hJ : IsOpen J)
    (hrate : Function.Injective rate)
    (hsmooth : ∀ i, ContDiffOn ℝ 2 (ψ i) J)
    (heigen : ∀ i, ∀ x ∈ J, diffusionGenerator a b (ψ i) x = rate i * ψ i x)
    (hnonzero : ∀ i, ∃ x ∈ J, ψ i x ≠ 0) :
    LinearIndependent ℝ (fun i => J.indicator (ψ i)) := by
  classical
  obtain ⟨T, hT⟩ := (localGeneratorLinear a b hJ).exists_extend
  apply Module.End.eigenvectors_linearIndependent' T rate hrate
  intro i
  have hs : J.indicator (ψ i) ∈ twiceSmoothOn J :=
    (hsmooth i).congr (fun x hx => Set.indicator_of_mem hx _)
  refine ⟨?_, ?_⟩
  · rw [Module.End.mem_genEigenspace_one]
    have hTi := congrArg (fun F : twiceSmoothOn J →ₗ[ℝ] (ℝ → ℝ) =>
      F ⟨J.indicator (ψ i), hs⟩) hT
    change T (J.indicator (ψ i)) =
      J.indicator (diffusionGenerator a b (J.indicator (ψ i))) at hTi
    rw [hTi]
    ext x
    by_cases hx : x ∈ J
    · have heq : J.indicator (ψ i) =ᶠ[𝓝 x] ψ i :=
        Filter.Eventually.mono (hJ.mem_nhds hx) (fun y hy => Set.indicator_of_mem hy _)
      simp only [Set.indicator_of_mem hx, Pi.smul_apply, smul_eq_mul]
      rw [diffusionGenerator, (heq.iteratedDeriv 2).eq_of_nhds,
        heq.deriv_eq]
      exact heigen i x hx
    · simp [Set.indicator_of_notMem hx]
  · obtain ⟨x, hx, hne⟩ := hnonzero i
    intro heq
    have := congrFun heq x
    exact hne (by simpa [hx] using this)

/-- The increasing admissible eigenfunctions are linearly independent on every
nonempty open subset of the scalar interval, by the local generator argument. -/
theorem DiffusionFamily.IsAdmissible.eigenfunctions_linearIndependent_on
    {D : DiffusionFamily} (h : D.IsAdmissible) {ι : Type*} (rate : ι → ℝ)
    (hrate : Function.Injective rate) (hnonneg : ∀ i, 0 ≤ rate i)
    {J : Set ℝ} (hJ : IsOpen J) (hJne : J.Nonempty) (hJI : J ⊆ D.interval) :
    LinearIndependent ℝ (fun i => fun x : J => D.eigenfunction (rate i) x) := by
  classical
  let E : (J → ℝ) →ₗ[ℝ] (ℝ → ℝ) :=
    { toFun := fun f x => if hx : x ∈ J then f ⟨x, hx⟩ else 0
      map_add' := by intro f g; ext x; by_cases hx : x ∈ J <;> simp [hx]
      map_smul' := by intro c f; ext x; by_cases hx : x ∈ J <;> simp [hx] }
  apply LinearIndependent.of_comp E
  have hg := linearIndependent_local_generator D.a D.b
    (fun i => D.eigenfunction (rate i)) rate hJ hrate
    (fun i => ((h.2 _ (hnonneg i)).eigenfunction_smooth_generator_on
      (hnonneg i) hJ hJI).1)
    (fun i => ((h.2 _ (hnonneg i)).eigenfunction_smooth_generator_on
      (hnonneg i) hJ hJI).2)
    (fun i => by
      obtain ⟨x, hx⟩ := hJne
      exact ⟨x, hx, ((h.2 _ (hnonneg i)).2.2.1 x (hJI hx)).ne'⟩)
  convert hg using 1
  funext i x
  by_cases hx : x ∈ J <;> simp [E, hx]

/-- Independent scalar functions span all coordinate evaluation vectors. -/
theorem eval_span_eq_top {n : ℕ} {α : Type*} (ψ : Fin n → α → ℝ)
    (hψ : LinearIndependent ℝ ψ) :
    Submodule.span ℝ (Set.range (fun x : α => fun i => ψ i x)) = ⊤ := by
  classical
  by_contra hne
  obtain ⟨φ, hφ, hker⟩ := (Submodule.span ℝ (Set.range (fun x : α => fun i => ψ i x))).exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr hne)
  have hc : ∀ i, φ (fun j => if i = j then 1 else 0) = 0 := by
    apply Fintype.linearIndependent_iff.mp hψ
    ext x
    have hx := LinearMap.mem_ker.mp (hker (Submodule.subset_span (Set.mem_range_self x)))
    rw [φ.pi_apply_eq_sum_univ] at hx
    simpa [Finset.sum_apply, smul_eq_mul, mul_comm] using hx
  apply hφ
  apply LinearMap.ext
  intro v
  change φ v = 0
  rw [φ.pi_apply_eq_sum_univ]
  simp [hc]

/-- Independent scalar functions admit an invertible evaluation matrix. -/
theorem exists_evaluation_det_ne_zero {n : ℕ} {α : Type*} (ψ : Fin n → α → ℝ)
    (hψ : LinearIndependent ℝ ψ) :
    ∃ y : Fin n → α, (Matrix.of fun i j => ψ i (y j)).det ≠ 0 := by
  classical
  obtain ⟨b, hb, hspan, hli⟩ := exists_linearIndependent ℝ
    (Set.range (fun x : α => fun i => ψ i x))
  have hbtop : Submodule.span ℝ b = ⊤ := hspan.trans (eval_span_eq_top ψ hψ)
  let B : Module.Basis b ℝ (Fin n → ℝ) := Module.Basis.mk hli (by simpa using hbtop.ge)
  let _ : Finite b := Module.Finite.finite_basis B
  let _ : Fintype b := Fintype.ofFinite b
  let e : Fin n ≃ b := Fintype.equivOfCardEq (by
    simpa using Module.finrank_eq_card_basis B)
  choose y hy using (fun j : Fin n => hb (e j).property)
  refine ⟨y, ?_⟩
  apply Matrix.nonsingular_iff_det_ne_zero.mp
  apply Matrix.Nonsingular.of_linearIndependent_col
  have h := B.linearIndependent.comp e e.injective
  convert h using 1
  funext j i
  dsimp [Matrix.col]
  simpa only [B, Module.Basis.mk_apply] using congrFun (hy j) i
/-- Evaluation points can be sorted without destroying determinant nonvanishing. -/
theorem exists_ordered_evaluation_det_ne_zero {n : ℕ} {α : Type*} [LinearOrder α]
    (ψ : Fin n → α → ℝ) (hψ : LinearIndependent ℝ ψ) :
    ∃ y : Fin n → α, StrictMono y ∧ (Matrix.of fun i j => ψ i (y j)).det ≠ 0 := by
  classical
  obtain ⟨y, hy⟩ := exists_evaluation_det_ne_zero ψ hψ
  have hyinj : Function.Injective y := by
    intro i j hij
    by_contra hne
    apply hy
    exact Matrix.det_zero_of_column_eq hne (fun k => by simp [hij])
  let er : Fin n ≃ Set.range y := Equiv.ofInjective y hyinj
  let eo : Fin n ≃o Set.range y := Fintype.orderIsoFinOfCardEq (Set.range y) (by
    simpa using Fintype.card_congr er.symm)
  let σ : Equiv.Perm (Fin n) := eo.toEquiv.trans er.symm
  let z : Fin n → α := fun j => (eo j).val
  have hz : z = y ∘ σ := by
    funext j
    exact (Equiv.apply_ofInjective_symm hyinj (eo j)).symm
  refine ⟨z, (Subtype.strictMono_coe _).comp eo.strictMono, ?_⟩
  have hd : (Matrix.of fun i j => ψ i (z j)) =
      (Matrix.of fun i j => ψ i (y j)).submatrix id σ := by
    ext i j
    rw [hz]
    rfl
  rw [hd]
  intro hzero
  have habs := Matrix.abs_det_submatrix_equiv_equiv (Equiv.refl (Fin n)) σ
    (Matrix.of fun i j => ψ i (y j))
  change |((Matrix.of fun i j => ψ i (y j)).submatrix id σ).det| = _ at habs
  rw [hzero, abs_zero] at habs
  exact hy (abs_eq_zero.mp habs.symm)

/-- The scalar state interval is open, including infinite endpoints. -/
theorem DiffusionFamily.isOpen_interval (D : DiffusionFamily) : IsOpen D.interval :=
  isOpen_Ioo.preimage continuous_coe_real_ereal

/-- At least one strictly ordered interior evaluation has nonzero determinant. -/
theorem DiffusionFamily.IsAdmissible.exists_ordered_determinantH_ne_zero
    {D : DiffusionFamily} (h : D.IsAdmissible) {n : ℕ} (rate : Row n)
    (hrate : Function.Injective rate) (hnonneg : ∀ i, 0 ≤ rate i) :
    ∃ y ∈ orderedIn D.interval n, determinantH D.eigenfunction rate y ≠ 0 := by
  obtain ⟨y, hy, hdet⟩ := exists_ordered_evaluation_det_ne_zero
    (fun i => fun x : D.interval => D.eigenfunction (rate i) x)
    (h.eigenfunctions_linearIndependent_on rate hrate hnonneg
      D.isOpen_interval h.1.1 (Set.Subset.refl _))
  exact ⟨fun i => (y i).val,
    ⟨fun i => (y i).property, (Subtype.strictMono_coe _).comp hy⟩, hdet⟩

end MatrixBMDrift
