module

public import MatrixBMDrift.AppendixBDeterminantalOrdered
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.LinearAlgebra.Matrix.Rank

/-! Actual deterministic-start single-time factorial correlations. The
interval cutoff only supplies a globally measurable version of the same
source kernel on the diffusion interval. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Matrix MeasureTheory Set
open scoped BigOperators ENNReal

namespace MatrixBMDrift.AppendixB

/-- A globally measurable interval-supported version of the source's
same-time kernel. Its values on the diffusion interval are unchanged. -/
def intervalConditionedKernel {n : ℕ} (D : DiffusionFamily) (rate x : Row n) (t : Time)
    (u v : ℝ) : ℝ :=
  D.interval.indicator (fun u => D.interval.indicator
    (fun v => conditionedExtendedKernel D rate x t u t v) v) u

theorem intervalConditionedKernel_eq {n : ℕ} (D : DiffusionFamily) (rate x : Row n)
    (t : Time) {u v : ℝ} (hu : u ∈ D.interval) (hv : v ∈ D.interval) :
    intervalConditionedKernel D rate x t u v = conditionedExtendedKernel D rate x t u t v := by
  simp [intervalConditionedKernel, hu, hv]

theorem measurable_intervalConditionedKernel {n : ℕ} (D : DiffusionFamily) (rate x : Row n)
    (hD : ∀ j, D.IsAdmissibleAt (rate j)) (hr : ∀ j, 0 ≤ rate j)
    (t : Time) (hp : Measurable (Function.uncurry (D.p t))) :
    Measurable (Function.uncurry (intervalConditionedKernel D rate x t)) := by
  classical
  let a : Fin n → ℝ → ℝ := fun j =>
    D.interval.indicator (D.eigenfunction (rate j))
  let b : Fin n → ℝ → ℝ := fun i => D.interval.indicator (D.p t (x i))
  have ha : ∀ j, Measurable (a j) := (eigenfunction_spectrallyControlled D rate hD hr).1
  have hb (i : Fin n) : Measurable (b i) :=
    (hp.comp (measurable_const.prodMk measurable_id)).indicator D.isOpen_interval.measurableSet
  have heq (u v : ℝ) : intervalConditionedKernel D rate x t u v =
      ∑ j : Fin n, ∑ i : Fin n, Real.exp (-rate j * (t : ℝ)) * a j u *
        (initialPairingMatrix D.eigenfunction rate x)⁻¹ j i * b i v := by
    by_cases hu : u ∈ D.interval <;> by_cases hv : v ∈ D.interval <;>
      simp [intervalConditionedKernel, conditionedExtendedKernel, backwardColumn,
        forwardColumn, a, b, hu, hv]
  change Measurable (fun p : ℝ × ℝ => intervalConditionedKernel D rate x t p.1 p.2)
  simp_rw [heq]
  apply Finset.measurable_sum
  intro j _
  apply Finset.measurable_sum
  intro i _
  exact ((measurable_const.mul ((ha j).comp measurable_fst)).mul_const _).mul
    ((hb i).comp measurable_snd)

/-- All coordinates lie in the scalar diffusion interval almost everywhere. -/
theorem ae_pi_mem_interval (I : Set ℝ) (hI : MeasurableSet I) (k : ℕ) :
    ∀ᵐ y ∂Measure.pi (fun _ : Fin k => volume.restrict I), ∀ i, y i ∈ I := by
  apply Filter.eventually_all.mpr
  intro i
  exact Measure.tendsto_eval_ae_ae.eventually (ae_restrict_mem hI)

theorem kernelDeterminant_intervalConditionedKernel_ae {n k : ℕ}
    (D : DiffusionFamily) (rate x : Row n) (t : Time) :
    (fun y : Fin k → ℝ => kernelDeterminant (intervalConditionedKernel D rate x t) y) =ᵐ[
      Measure.pi (fun _ => volume.restrict D.interval)]
    (fun y => kernelDeterminant (fun u v => conditionedExtendedKernel D rate x t u t v) y) := by
  filter_upwards [ae_pi_mem_interval D.interval D.isOpen_interval.measurableSet k] with y hy
  unfold kernelDeterminant
  congr 1
  ext i j
  exact intervalConditionedKernel_eq D rate x t (hy i) (hy j)

/-- The measurable interval version satisfies the genuine analytic projection
identities on the scalar diffusion reference. -/
theorem intervalConditionedKernel_projection {n : ℕ} (D : DiffusionFamily) (rate x : Row n)
    (hD : ∀ j, D.IsAdmissibleAt (rate j)) (hx : ∀ i, x i ∈ D.interval)
    (hH : determinantH D.eigenfunction rate x ≠ 0) (t : Time) (ht : 0<t) :
    ProjectionKernel (volume.restrict D.interval) (intervalConditionedKernel D rate x t) n := by
  have hK := conditionedExtendedKernel_projection D rate x hD hx hH t ht
  have hae := ae_restrict_mem (μ := volume) D.isOpen_interval.measurableSet
  have hd : (fun v => intervalConditionedKernel D rate x t v v) =ᵐ[volume.restrict D.interval]
      (fun v => conditionedExtendedKernel D rate x t v t v) := by
    filter_upwards [hae] with v hv
    exact intervalConditionedKernel_eq D rate x t hv hv
  refine ⟨hK.diagonal_integrable.congr hd.symm, (integral_congr_ae hd).trans hK.diagonal_integral,
    ?_, ?_⟩
  · intro u w
    by_cases hu : u ∈ D.interval <;> by_cases hw : w ∈ D.interval
    · apply (hK.product_integrable u w).congr
      filter_upwards [hae] with v hv
      rw [intervalConditionedKernel_eq D rate x t hu hv,
        intervalConditionedKernel_eq D rate x t hv hw]
    all_goals
      have hz : (fun v => intervalConditionedKernel D rate x t u v *
          intervalConditionedKernel D rate x t v w) = fun _ => 0 := by
        funext v
        simp [intervalConditionedKernel, hu, hw]
      rw [hz]
      exact integrable_zero ℝ ℝ _
  · intro u w
    by_cases hu : u ∈ D.interval <;> by_cases hw : w ∈ D.interval
    · rw [intervalConditionedKernel_eq D rate x t hu hw]
      refine (integral_congr_ae ?_).trans (hK.product_integral u w)
      filter_upwards [hae] with v hv
      rw [intervalConditionedKernel_eq D rate x t hu hv,
        intervalConditionedKernel_eq D rate x t hv hw]
    all_goals simp [intervalConditionedKernel, hu, hw]

/-- Every order of the interval-supported actual kernel is globally measurable. -/
theorem measurable_kernelDeterminant_intervalConditionedKernel {n k : ℕ}
    (D : DiffusionFamily) (rate x : Row n)
    (hD : ∀ j, D.IsAdmissibleAt (rate j)) (hr : ∀ j, 0 ≤ rate j)
    (t : Time) (hp : Measurable (Function.uncurry (D.p t))) :
    Measurable (fun y : Fin k → ℝ => kernelDeterminant (intervalConditionedKernel D rate x t) y) := by
  have hk := measurable_intervalConditionedKernel D rate x hD hr t hp
  change Measurable (fun p : ℝ × ℝ => intervalConditionedKernel D rate x t p.1 p.2) at hk
  unfold kernelDeterminant
  have hd : Continuous (Matrix.det : Matrix (Fin k) (Fin k) ℝ → ℝ) := continuous_id.matrix_det
  apply hd.measurable.comp
  apply measurable_pi_iff.mpr
  intro i
  apply measurable_pi_iff.mpr
  intro j
  change Measurable (fun y : Fin k → ℝ => intervalConditionedKernel D rate x t (y i) (y j))
  have hc : Measurable (fun y : Fin k → ℝ => (y i, y j)) :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  simpa only [Function.comp_def] using hk.comp hc

/-- Source one-time density and the ordered same-kernel ensemble are literally
the same measure; no symmetrization changes the source law. -/
theorem conditionedDensity_eq_orderedProjectionEnsembleLaw {n : ℕ}
    (D : DiffusionFamily) (rate x : Row n) (t : Time) (Q : Measure (Row n))
    (hQ : HasDensityOn Q volume (orderedIn D.interval n)
      (generalConditionedDensity D.eigenfunction D.p rate t x)) :
    Q = orderedProjectionEnsembleLaw (volume.restrict D.interval)
      (intervalConditionedKernel D rate x t) n := by
  rw [hQ.2.2]
  unfold densityOn orderedProjectionEnsembleLaw
  simp only [InterlacingDiffusions.strictChamber]
  rw [restrict_pi_orderedIn]
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure (Row n)))
    (isOpen_orderedIn (n := n) D.isOpen_interval).measurableSet] with y hy
  congr 1
  rw [← det_conditionedExtendedKernel_equalTime D rate x y t]
  unfold kernelDeterminant
  congr 1
  ext i j
  exact (intervalConditionedKernel_eq D rate x t (hy.1 i) (hy.1 j)).symm

/-- Every lower-order factorial measure of the actual conditioned diffusion
transition has the determinant of the same explicit inverse-pairing kernel.
Only the source's proved one-time density is consumed. -/
theorem rowFactorialMeasure_conditionedTransition {k m : ℕ}
    (D : DiffusionFamily) (rate x : Row (k+m))
    (hD : ∀ j, D.IsAdmissibleAt (rate j)) (hr : ∀ j, 0 ≤ rate j)
    (hx : ∀ i, x i ∈ D.interval) (hH : determinantH D.eigenfunction rate x ≠ 0)
    (t : Time) (ht : 0<t) (hp : Measurable (Function.uncurry (D.p t)))
    (Q : Measure (Row (k+m)))
    (hQ : HasDensityOn Q volume (orderedIn D.interval (k+m))
      (generalConditionedDensity D.eigenfunction D.p rate t x)) :
    rowFactorialMeasure Q k =
      (Measure.pi (fun _ : Fin k => volume.restrict D.interval)).withDensity
        (fun y => ENNReal.ofReal
          (kernelDeterminant (fun u v => conditionedExtendedKernel D rate x t u t v) y)) := by
  have heq := conditionedDensity_eq_orderedProjectionEnsembleLaw D rate x t Q hQ
  rw [heq]
  have hdet (a : ℕ) := measurable_kernelDeterminant_intervalConditionedKernel
    (k := a) D rate x hD hr t hp
  have hi (a : ℕ) : Integrable (fun y : Fin a → ℝ =>
      kernelDeterminant (intervalConditionedKernel D rate x t) y)
      (Measure.pi (fun _ => volume.restrict D.interval)) :=
    (integrable_conditionedExtendedKernel_equalTime D rate x hD hx hH t ht).congr
      (kernelDeterminant_intervalConditionedKernel_ae D rate x t).symm
  have hn : ∀ᵐ y ∂(Measure.pi (fun _ : Fin (k+m) => volume.restrict D.interval)).restrict
      (InterlacingDiffusions.strictChamber (k+m)),
      0 ≤ kernelDeterminant (intervalConditionedKernel D rate x t) y := by
    simp only [InterlacingDiffusions.strictChamber]
    rw [restrict_pi_orderedIn]
    have hpos := hQ.2.1
    filter_upwards [hpos, ae_restrict_mem (μ := (volume : Measure (Row (k+m))))
      (isOpen_orderedIn (n := k+m) D.isOpen_interval).measurableSet] with y hy hyI
    have hm : kernelDeterminant (intervalConditionedKernel D rate x t) y =
        generalConditionedDensity D.eigenfunction D.p rate t x y := by
      rw [← det_conditionedExtendedKernel_equalTime D rate x y t]
      unfold kernelDeterminant
      congr 1
      ext i j
      exact intervalConditionedKernel_eq D rate x t (hyI.1 i) (hyI.1 j)
    rwa [hm]
  rw [rowFactorialMeasure_orderedProjectionEnsembleLaw _ _
    (intervalConditionedKernel_projection D rate x hD hx hH t ht) hdet hi hn]
  exact withDensity_congr_ae ((kernelDeterminant_intervalConditionedKernel_ae D rate x t).fun_comp
    ENNReal.ofReal)

/-- Finite rank makes every determinant above the particle number vanish
pointwise, not merely after integration. -/
theorem kernelDeterminant_finiteRank_eq_zero {n k : ℕ} (hkn : n<k)
    (f g : Fin n → ℝ → ℝ) (y : Fin k → ℝ) :
    kernelDeterminant (fun u v => ∑ i, f i u * g i v) y = 0 := by
  classical
  let A : Matrix (Fin k) (Fin n) ℝ := fun a i => f i (y a)
  let B : Matrix (Fin n) (Fin k) ℝ := fun i b => g i (y b)
  have heq : kernelDeterminant (fun u v => ∑ i, f i u * g i v) y = (A*B).det := rfl
  rw [heq]
  by_contra hn
  have hfull := Matrix.rank_of_det_ne_zero hn
  have hle := (Matrix.rank_mul_le_left A B).trans (Matrix.rank_le_card_width A)
  simp only [Fintype.card_fin, hfull] at hle
  omega

/-- No factorial measure above the number of labelled particle slots survives. -/
theorem rowFactorialMeasure_eq_zero_of_lt {n k : ℕ} (P : Measure (Row n)) (hkn : n<k) :
    rowFactorialMeasure P k = 0 := by
  classical
  have : IsEmpty (Fin k ↪ Fin n) := ⟨fun e => by
    have hh := Fintype.card_le_of_injective e e.injective
    simp only [Fintype.card_fin] at hh
    omega⟩
  simp [rowFactorialMeasure]

/-- Single-time factorial correlations at every order, including the exact
zero measure beyond the particle number. -/
theorem rowFactorialMeasure_conditionedTransition_all {n : ℕ}
    (D : DiffusionFamily) (rate x : Row n)
    (hD : ∀ j, D.IsAdmissibleAt (rate j)) (hr : ∀ j, 0 ≤ rate j)
    (hx : ∀ i, x i ∈ D.interval) (hH : determinantH D.eigenfunction rate x ≠ 0)
    (t : Time) (ht : 0<t) (hp : Measurable (Function.uncurry (D.p t)))
    (Q : Measure (Row n))
    (hQ : HasDensityOn Q volume (orderedIn D.interval n)
      (generalConditionedDensity D.eigenfunction D.p rate t x)) (k : ℕ) :
    rowFactorialMeasure Q k =
      (Measure.pi (fun _ : Fin k => volume.restrict D.interval)).withDensity
        (fun y => ENNReal.ofReal
          (kernelDeterminant (fun u v => conditionedExtendedKernel D rate x t u t v) y)) := by
  by_cases hkn : k≤n
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkn
    exact rowFactorialMeasure_conditionedTransition D rate x hD hr hx hH t ht hp Q hQ
  · rw [rowFactorialMeasure_eq_zero_of_lt Q (by omega)]
    have hz (y : Fin k → ℝ) :
        kernelDeterminant (fun u v => conditionedExtendedKernel D rate x t u t v) y = 0 := by
      simp_rw [conditionedExtendedKernel_equalTime_eq_sum_dual]
      exact kernelDeterminant_finiteRank_eq_zero (by omega) _ _ y
    simp_rw [hz]
    simp

end MatrixBMDrift.AppendixB
