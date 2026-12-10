module

public import MatrixBMDrift.AppendixBMixedKernel
public import MatrixBMDrift.AppendixBTimeSliceGrid
public import MatrixBMDrift.AppendixBMixedFullDet
public import MatrixBMDrift.AppendixBMarkedIntegration

/-! The extended kernel on the actual finite observation grid. The spatial
cutoff is only an extension outside the interval on which the diffusion lives. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Matrix Set Filter MeasureTheory ProbabilityTheory InfiniteDyson
open scoped BigOperators ENNReal NNReal

namespace MatrixBMDrift.AppendixB

/-- The actual extended kernel on its support, measured at the literal
real time marks and set to zero off the scalar interval. -/
def gridExtendedKernel {n : ℕ} (D : DiffusionFamily) (rate x : Row n)
    {J : Finset ℝ} (s : J) (u : ℝ) (t : J) (v : ℝ) : ℝ := by
  classical
  exact if u ∈ D.interval ∧ v ∈ D.interval then
    conditionedExtendedKernel D rate x s.val.toNNReal u t.val.toNNReal v else 0

theorem measurable_gridExtendedKernel_fixedMarks {n : ℕ} (D : DiffusionFamily) (rate x : Row n)
    (hD : D.IsAdmissible) (hr : ∀ i, 0 ≤ rate i)
    (hp : ∀ t, Measurable (Function.uncurry (D.p t))) {J : Finset ℝ} (s t : J) :
    Measurable (fun p : ℝ × ℝ => gridExtendedKernel D rate x s p.1 t p.2) := by
  classical
  let ψ : Fin n → ℝ → ℝ := fun j => D.interval.indicator (D.eigenfunction (rate j))
  have hψ : ∀ j, Measurable (ψ j) :=
    (eigenfunction_spectrallyControlled D rate (fun i => hD.2 _ (hr i)) hr).1
  let σ := s.val.toNNReal
  let τ := t.val.toNNReal
  let P (p : ℝ × ℝ) := if σ < τ then D.p (τ-σ) p.1 p.2 else 0
  have hP : Measurable P := by
    by_cases h : σ < τ
    · change Measurable (fun p : ℝ × ℝ => if σ < τ then D.p (τ-σ) p.1 p.2 else 0)
      rw [show (fun p : ℝ × ℝ => if σ < τ then D.p (τ-σ) p.1 p.2 else 0) =
        Function.uncurry (D.p (τ-σ)) by funext p; simp [h, Function.uncurry_def]]
      exact hp _
    · simpa only [P,h,ite_false] using
        (measurable_const (a := (0 : ℝ)) : Measurable (fun _ : ℝ × ℝ => (0 : ℝ)))
  let G := initialPairingMatrix D.eigenfunction rate x
  let F (p : ℝ × ℝ) :=
    -P p + ∑ j : Fin n, ∑ i : Fin n, Real.exp (-rate j * (σ:ℝ)) *
      ψ j p.1 * G⁻¹ j i * D.p τ (x i) p.2
  have hF : Measurable F := by
    apply hP.neg.add
    refine Finset.measurable_sum _ (fun j _ => Finset.measurable_sum _ (fun i _ => ?_))
    have hpair : Measurable (fun p : ℝ × ℝ => (x i,p.2)) := measurable_const.prodMk measurable_snd
    exact ((measurable_const.mul ((hψ j).comp measurable_fst)).mul_const _).mul
      ((hp τ).comp hpair)
  have hm : MeasurableSet {p : ℝ × ℝ | p.1 ∈ D.interval ∧ p.2 ∈ D.interval} :=
    (D.isOpen_interval.measurableSet.preimage measurable_fst).inter
      (D.isOpen_interval.measurableSet.preimage measurable_snd)
  convert hF.indicator hm using 1
  funext p
  by_cases h : p.1 ∈ D.interval ∧ p.2 ∈ D.interval
  · simp [gridExtendedKernel, conditionedExtendedKernel, backwardColumn, forwardColumn,
      F, P, ψ, G, σ, τ, h]
  · simp [gridExtendedKernel, h]

theorem measurable_gridExtendedKernel {n : ℕ} (D : DiffusionFamily) (rate x : Row n)
    (hD : D.IsAdmissible) (hr : ∀ i, 0 ≤ rate i)
    (hp : ∀ t, Measurable (Function.uncurry (D.p t))) {J : Finset ℝ} :
    Measurable (fun p : (J × ℝ) × (J × ℝ) =>
      gridExtendedKernel D rate x p.1.1 p.1.2 p.2.1 p.2.2) := by
  let f (p : (J × J) × (ℝ × ℝ)) := gridExtendedKernel D rate x p.1.1 p.2.1 p.1.2 p.2.2
  have hf : Measurable f :=
    measurable_from_prod_countable_right fun a =>
      measurable_gridExtendedKernel_fixedMarks D rate x hD hr hp a.1 a.2
  have hpairs : Measurable (fun p : (J × ℝ) × (J × ℝ) =>
      ((p.1.1,p.2.1),(p.1.2,p.2.2))) :=
    ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
      ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
  exact hf.comp hpairs

theorem measurable_markedKernelDeterminant_grid {n k : ℕ} (D : DiffusionFamily) (rate x : Row n)
    (hD : D.IsAdmissible) (hr : ∀ i, 0 ≤ rate i)
    (hp : ∀ t, Measurable (Function.uncurry (D.p t))) {J : Finset ℝ} :
    Measurable (markedKernelDeterminant (k:=k) (gridExtendedKernel D rate x (J:=J))) := by
  have hd : Continuous (Matrix.det : Matrix (Fin k) (Fin k) ℝ → ℝ) := continuous_id.matrix_det
  apply hd.measurable.comp
  apply measurable_pi_iff.mpr
  intro i
  apply measurable_pi_iff.mpr
  intro j
  have hpair : Measurable (fun z : Fin k → J × ℝ => (z i,z j)) :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  exact (measurable_gridExtendedKernel D rate x hD hr hp).comp hpair

/-- The marked grid uses the literal positive observation times. -/
theorem observationTimes_pos (dt : ℕ → Time) (hdt : ∀ a, 0 < dt a) {m : ℕ}
    (a : observationTimes dt m) : 0 < a.val := by
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp a.property
  rw [← hi]
  exact NNReal.coe_pos.mpr (observationTime_strictMono dt hdt (Nat.zero_lt_succ i.val))

theorem integral_gridExtendedKernel_diagonal {n : ℕ} (D : DiffusionFamily) (rate x : Row n)
    (hD : ∀ j, D.IsAdmissibleAt (rate j)) (hx : ∀ i, x i ∈ D.interval)
    (hH : determinantH D.eigenfunction rate x ≠ 0) {J : Finset ℝ}
    (a : J) (ha : 0 < a.val) :
    Integrable (fun z => gridExtendedKernel D rate x a z a z) (volume.restrict D.interval) ∧
    (∫ z in D.interval, gridExtendedKernel D rate x a z a z) = (n : ℝ) := by
  have he : (fun z => gridExtendedKernel D rate x a z a z) =ᵐ[volume.restrict D.interval]
      (fun z => conditionedExtendedKernel D rate x a.val.toNNReal z a.val.toNNReal z) := by
    filter_upwards [ae_restrict_mem (μ := volume) D.isOpen_interval.measurableSet] with z hz
    simp [gridExtendedKernel, hz]
  have h := integral_conditionedExtendedKernel_diagonal D rate x hD hx hH _
    (Real.toNNReal_pos.mpr ha)
  exact ⟨h.1.congr he.symm, (integral_congr_ae he).trans h.2⟩

/-- Integral multiplication at the literal marked times, including the
zero extension when either retained spatial endpoint is exterior. -/
theorem integral_gridExtendedKernel_mul {n : ℕ} (D : DiffusionFamily) (rate x : Row n)
    (hD : ∀ j, D.IsAdmissibleAt (rate j)) (hx : ∀ i, x i ∈ D.interval)
    (hH : determinantH D.eigenfunction rate x ≠ 0)
    (hCK : ChapmanKolmogorovOn D.interval D.p) {J : Finset ℝ}
    (hJ : ∀ a : J, 0 < a.val) (s a t : J) (u v : ℝ) :
    Integrable (fun z => gridExtendedKernel D rate x s u a z *
      gridExtendedKernel D rate x a z t v) (volume.restrict D.interval) ∧
    (∫ z in D.interval, gridExtendedKernel D rate x s u a z * gridExtendedKernel D rate x a z t v) =
      (1 - (if s < a then (1 : ℝ) else 0) - (if a < t then (1 : ℝ) else 0)) *
        gridExtendedKernel D rate x s u t v := by
  by_cases hu : u ∈ D.interval <;> by_cases hv : v ∈ D.interval
  · have he : (fun z => gridExtendedKernel D rate x s u a z *
        gridExtendedKernel D rate x a z t v) =ᵐ[volume.restrict D.interval]
      (fun z => conditionedExtendedKernel D rate x s.val.toNNReal u a.val.toNNReal z *
        conditionedExtendedKernel D rate x a.val.toNNReal z t.val.toNNReal v) := by
      filter_upwards [ae_restrict_mem (μ := volume) D.isOpen_interval.measurableSet] with z hz
      simp [gridExtendedKernel, hu, hv, hz]
    have hh := integral_conditionedExtendedKernel_mul D rate x hD hx hH hCK
      s.val.toNNReal a.val.toNNReal t.val.toNNReal (Real.toNNReal_pos.mpr (hJ a)) hu hv
    have hlt (b c : J) : b.val.toNNReal < c.val.toNNReal ↔ b < c := by
      change b.val.toNNReal < c.val.toNNReal ↔ b.val < c.val
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal', Real.coe_toNNReal',
        max_eq_left (hJ b).le, max_eq_left (hJ c).le]
    refine ⟨hh.1.congr he.symm, (integral_congr_ae he).trans ?_⟩
    simpa only [gridExtendedKernel, hu, hv, and_self, ite_true, hlt] using hh.2
  · simp [gridExtendedKernel, hu, hv]
  · simp [gridExtendedKernel, hu, hv]
  · simp [gridExtendedKernel, hu, hv]

end MatrixBMDrift.AppendixB
