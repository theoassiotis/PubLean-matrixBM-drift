module

public import MatrixBMDrift.AppendixBJointDensity

/-! The actual mixed-time product density, using a jointly measurable
version selected from the conservative scalar lifetime law. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Matrix MeasureTheory Set Filter ProbabilityTheory
open scoped BigOperators ENNReal

namespace MatrixBMDrift.AppendixB

/-- A ratio of eigenfunction determinants and a transition determinant
are jointly measurable when their entries are globally measurable. -/
private theorem measurable_conditionedDensity {n : ℕ} (ψ : ℝ → ℝ → ℝ)
    (p : Time → ℝ → ℝ → ℝ) (rate : Row n) (t : Time)
    (hψ : ∀ i, Measurable (ψ (rate i))) (hp : Measurable (Function.uncurry (p t))) :
    Measurable (Function.uncurry (generalConditionedDensity ψ p rate t)) := by
  have hH : Measurable (determinantH ψ rate) := by
    unfold determinantH
    have hdet : Continuous (Matrix.det : Matrix (Fin n) (Fin n) ℝ → ℝ) := continuous_id.matrix_det
    apply hdet.measurable.comp
    exact measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j =>
      (hψ i).comp (measurable_pi_apply j)
  have hdet : Measurable (fun xy : Row n × Row n =>
      (Matrix.of fun i j => p t (xy.1 i) (xy.2 j)).det) := by
    have hdet : Continuous (Matrix.det : Matrix (Fin n) (Fin n) ℝ → ℝ) := continuous_id.matrix_det
    apply hdet.measurable.comp
    apply measurable_pi_iff.mpr
    intro i
    apply measurable_pi_iff.mpr
    intro j
    change Measurable (fun xy : Row n × Row n => p t (xy.1 i) (xy.2 j))
    have hpair : Measurable (fun xy : Row n × Row n => (xy.1 i, xy.2 j)) :=
      ((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply j).comp measurable_snd)
    exact hp.comp hpair
  change Measurable (fun xy : Row n × Row n =>
    Real.exp (-(∑ i, rate i) * (t : ℝ)) *
      (determinantH ψ rate xy.2 / determinantH ψ rate xy.1) *
        (Matrix.of fun i j => p t (xy.1 i) (xy.2 j)).det)
  exact (measurable_const.mul ((hH.comp measurable_snd).div (hH.comp measurable_fst))).mul hdet

/-- Measurability of the selected scalar density suffices for the full
conditioned row product. The eigenfunction cutoff serves only to obtain
a global measurable kernel, and cancels on the exact ordered reference. -/
theorem conditioned_timeSliceLaw_hasDensity_of_jointVersion {n : ℕ}
    (D : DiffusionFamily) (rate x : Row n) (hD : D.IsAdmissible)
    (hAO : D.AsymptoticallyOrdered) (hstrict : StrictMono rate) (hr : ∀ i, 0 ≤ rate i)
    (hx : x ∈ orderedIn D.interval n) (hp : ∀ t, Measurable (Function.uncurry (D.p t)))
    (dt : ℕ → Time) (hdt : ∀ a, 0 < dt a) (m : ℕ) :
    HasDensityOn
      ((cond (independentLaw (fun i => D.paths (rate i)) x)
        (noCollision D.interval)).map (timeSliceObservation dt m))
      (timeSliceReference (orderedIn D.interval n) m) univ
      (fun z => Real.exp (-(∑ i : Fin n, rate i) * (observationTime dt m : ℝ)) *
        (determinantH D.eigenfunction rate (lastRow x m z) / determinantH D.eigenfunction rate x) *
        scalarDeterminantProduct D.p x dt m z) := by
  classical
  let ψ : ℝ → ℝ → ℝ := fun r => D.interval.indicator (D.eigenfunction r)
  let C := orderedIn D.interval n
  let P := cond (independentLaw (fun i => D.paths (rate i)) x) (noCollision D.interval)
  have hC : MeasurableSet C := (isOpen_orderedIn D.isOpen_interval).measurableSet
  have heqH (y : Row n) (hy : y ∈ C) : determinantH ψ rate y = determinantH D.eigenfunction rate y := by
    unfold determinantH
    congr 1
    ext i j
    exact indicator_of_mem (hy.1 j) (D.eigenfunction (rate i))
  have hψ : ∀ i, Measurable (ψ (rate i)) :=
    (eigenfunction_spectrallyControlled D rate (fun i => hD.2 _ (hr i)) hr).1
  obtain ⟨Q, hQ, hden⟩ := section3 n D rate hD hAO hstrict hr
  have hinit : ∀ᵐ w ∂P, observe 0 w = x :=
    (independentLaw_ae_start hD hr hx.1).filter_mono cond_absolutelyContinuous.ae_le
  have hdenψ (a : ℕ) (y : Row n) (hy : y ∈ C) :
      HasDensityOn (Q.kernel (dt a) y) volume C (generalConditionedDensity ψ D.p rate (dt a) y) := by
    apply (hden y hy (dt a) (hdt a)).congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) hC] with z hz
    simp only [generalConditionedDensity, heqH z hz, heqH y hy]
  have hψne (y : Row n) (hy : y ∈ C) : determinantH ψ rate y ≠ 0 := by
    rw [heqH y hy]
    exact (hQ y hy).1.ne'
  apply (timeSliceLaw_hasDensity P Q (hQ x hx).2.2 ψ D.p rate x dt C hC hx hinit
    (fun a => measurable_conditionedDensity ψ D.p rate (dt a) hψ (hp _)) hdenψ m).congr_ae
  rw [Measure.restrict_univ]
  filter_upwards [timeSliceReference_ae_rowsIn hC x hx m] with z hz
  rw [conditionedTransitionProduct_eq_labelled_determinants ψ D.p rate x dt C hψne hx m z hz,
    heqH _ (lastRow_mem_of_rowsIn hz), heqH x hx]

/-- One joint scalar version works at every positive schedule for the
literal conditioned independent diffusion law. -/
theorem conditioned_timeSliceLaw_hasDensity_of_admissible {n : ℕ}
    (D : DiffusionFamily) (rate x : Row n) (hD : D.IsAdmissible)
    (hAO : D.AsymptoticallyOrdered) (hstrict : StrictMono rate) (hr : ∀ i, 0 ≤ rate i)
    (hx : x ∈ orderedIn D.interval n) :
    ∃ p : Time → ℝ → ℝ → ℝ,
      (∀ t, Measurable (Function.uncurry (p t))) ∧
      (∀ t u, 0 < t → u ∈ D.interval → D.p t u =ᵐ[volume.restrict D.interval] p t u) ∧
      ChapmanKolmogorovOn D.interval p ∧
      ∀ dt : ℕ → Time, (∀ a, 0 < dt a) → ∀ m,
        HasDensityOn
          ((cond (independentLaw (fun i => D.paths (rate i)) x)
            (noCollision D.interval)).map (timeSliceObservation dt m))
          (timeSliceReference (orderedIn D.interval n) m) univ
          (fun z => Real.exp (-(∑ i : Fin n, rate i) * (observationTime dt m : ℝ)) *
            (determinantH D.eigenfunction rate (lastRow x m z) / determinantH D.eigenfunction rate x) *
            scalarDeterminantProduct p x dt m z) := by
  obtain ⟨p, hp, hae, _, hCK⟩ := exists_jointDensityVersion D hD
  refine ⟨p, hp, hae, hCK, fun dt hdt m => ?_⟩
  exact conditioned_timeSliceLaw_hasDensity_of_jointVersion ({ D with p := p } : DiffusionFamily)
    rate x (replaceBaseDensity_admissible D hD p hae) hAO hstrict hr hx hp dt hdt m

end MatrixBMDrift.AppendixB
