module

public import MatrixBMDrift.AppendixBDeterminantalObservables
public import Mathlib.MeasureTheory.Integral.Prod

/-! Scalar spectral domination discharges every backward-integrability condition
for finitely many bounded measurable row observables. The only density-version
condition is joint measurability of the chosen scalar transition density. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped BigOperators

namespace MatrixBMDrift.AppendixB

/-- Measurable terminal columns dominated on the interval by their actual positive eigenfunctions. -/
def SpectrallyControlledColumns {n : ℕ} (D : DiffusionFamily) (rate : Row n)
    (φ : Fin n → ℝ → ℝ) : Prop :=
  (∀ j, Measurable (D.interval.indicator (φ j))) ∧
  ∀ j, ∃ B : ℝ, 0 ≤ B ∧ ∀ v ∈ D.interval, ‖φ j v‖ ≤ B * D.eigenfunction (rate j) v

/-- The literal scalar transition version is nonnegative almost everywhere on its interval. -/
theorem scalar_transition_nonneg_ae (D : DiffusionFamily) {rate0 u : ℝ}
    (hD : D.IsAdmissibleAt rate0) (hu : u ∈ D.interval) {t : Time} (ht : 0 < t) :
    ∀ᵐ v ∂volume.restrict D.interval, 0 ≤ D.p t u v := by
  have hq := ((hD.2.2.2 u hu).2.2.2 t ht).2.1
  filter_upwards [hq, ae_restrict_mem D.isOpen_interval.measurableSet] with v hv hvi
  have hpos : 0 < Real.exp (-rate0 * (t : ℝ)) *
      (D.eigenfunction rate0 v / D.eigenfunction rate0 u) :=
    mul_pos (Real.exp_pos _) (div_pos (hD.2.2.1 v hvi) (hD.2.2.1 u hu))
  nlinarith

/-- One weighted scalar convolution is integrable and retains eigenfunction domination. -/
theorem weightedColumnStep_integrable_bound {n : ℕ} (D : DiffusionFamily) (rate : Row n)
    (hD : ∀ j, D.IsAdmissibleAt (rate j)) (dt : ℕ → Time) (a : ℕ) (hdt : 0 < dt a)
    (g : ℕ → ℝ → ℝ) (hp : Measurable (Function.uncurry (D.p (dt a))))
    (hg : Measurable (g a)) (C : ℝ) (hC : 0 ≤ C)
    (hgb : ∀ v, ‖g a v‖ ≤ C) (φ : Fin n → ℝ → ℝ)
    (hφ : SpectrallyControlledColumns D rate φ) (j : Fin n) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u ∈ D.interval,
      Integrable (fun v => D.p (dt a) u v * (g a v * φ j v)) (volume.restrict D.interval) ∧
      ‖weightedColumnStep D.interval D.p dt g a φ j u‖ ≤ B * D.eigenfunction (rate j) u := by
  obtain ⟨B, hB, hφb⟩ := hφ.2 j
  refine ⟨C * B * Real.exp (rate j * (dt a : ℝ)), by positivity, ?_⟩
  intro u hu
  let μ := volume.restrict D.interval
  have hs := (hD j).scalar_spectral_integral hu hdt
  have hφm : AEStronglyMeasurable (φ j) μ := by
    apply (hφ.1 j).aestronglyMeasurable.congr
    filter_upwards [ae_restrict_mem D.isOpen_interval.measurableSet] with v hv
    exact Set.indicator_of_mem hv (φ j)
  have hpm : AEStronglyMeasurable (fun v => D.p (dt a) u v) μ :=
    (hp.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  have hfmeas : AEStronglyMeasurable (fun v => D.p (dt a) u v * (g a v * φ j v)) μ :=
    hpm.mul (hg.aestronglyMeasurable.mul hφm)
  have hbound : ∀ᵐ v ∂μ, ‖D.p (dt a) u v * (g a v * φ j v)‖ ≤
      (C*B) * (D.p (dt a) u v * D.eigenfunction (rate j) v) := by
    filter_upwards [scalar_transition_nonneg_ae D (hD j) hu hdt,
      ae_restrict_mem D.isOpen_interval.measurableSet] with v hp hv
    rw [norm_mul, norm_mul, Real.norm_eq_abs, abs_of_nonneg hp]
    calc
      _ ≤ D.p (dt a) u v * (C * (B * D.eigenfunction (rate j) v)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (hgb v) (hφb v hv) (norm_nonneg _) hC) hp
      _ = _ := by ring
  have hmajor := hs.1.const_mul (C*B)
  refine ⟨hmajor.mono' hfmeas hbound, ?_⟩
  have hb := norm_integral_le_of_norm_le hmajor hbound
  rw [integral_const_mul, hs.2] at hb
  simpa only [weightedColumnStep, mul_assoc] using hb

/-- Weighted scalar propagation preserves the measurable spectral domination class. -/
theorem weightedColumnStep_controlled {n : ℕ} (D : DiffusionFamily) (rate : Row n)
    (hD : ∀ j, D.IsAdmissibleAt (rate j)) (dt : ℕ → Time) (a : ℕ) (hdt : 0 < dt a)
    (g : ℕ → ℝ → ℝ) (hp : Measurable (Function.uncurry (D.p (dt a))))
    (hg : Measurable (g a)) (C : ℝ) (hC : 0 ≤ C) (hgb : ∀ v, ‖g a v‖ ≤ C)
    (φ : Fin n → ℝ → ℝ) (hφ : SpectrallyControlledColumns D rate φ) :
    SpectrallyControlledColumns D rate (weightedColumnStep D.interval D.p dt g a φ) := by
  classical
  constructor
  · intro j
    have hm : Measurable (fun z : ℝ × ℝ => D.p (dt a) z.1 z.2 *
        (g a z.2 * D.interval.indicator (φ j) z.2)) :=
      hp.mul ((hg.comp measurable_snd).mul ((hφ.1 j).comp measurable_snd))
    have hi : Measurable (fun u => ∫ v, D.p (dt a) u v *
        (g a v * D.interval.indicator (φ j) v) ∂volume.restrict D.interval) :=
      hm.stronglyMeasurable.integral_prod_right'.measurable
    have heq : weightedColumnStep D.interval D.p dt g a φ j =
        fun u => ∫ v, D.p (dt a) u v * (g a v * D.interval.indicator (φ j) v)
          ∂volume.restrict D.interval := by
      funext u
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem D.isOpen_interval.measurableSet] with v hv
      rw [Set.indicator_of_mem hv]
    rw [heq]
    exact hi.indicator D.isOpen_interval.measurableSet
  · intro j
    obtain ⟨B, hB, hb⟩ := weightedColumnStep_integrable_bound D rate hD dt a hdt g hp hg C hC hgb φ hφ j
    exact ⟨B, hB, fun u hu => (hb u hu).2⟩

/-- The original positive eigenfunctions form the initial domination class. -/
theorem eigenfunction_spectrallyControlled {n : ℕ} (D : DiffusionFamily) (rate : Row n)
    (hD : ∀ j, D.IsAdmissibleAt (rate j)) (hr : ∀ j, 0 ≤ rate j) :
    SpectrallyControlledColumns D rate (fun j => D.eigenfunction (rate j)) := by
  classical
  constructor
  · intro j
    have hc := ((hD j).eigenfunction_smooth_generator_on (hr j)
      D.isOpen_interval (Set.Subset.refl _)).1.continuousOn
    change Measurable (D.interval.piecewise (D.eigenfunction (rate j)) (fun _ => 0))
    exact hc.measurable_piecewise continuousOn_const D.isOpen_interval.measurableSet
  · intro j
    refine ⟨1, zero_le_one, ?_⟩
    intro v hv
    simp only [one_mul, Real.norm_eq_abs, abs_of_pos ((hD j).2.2.1 v hv), le_refl]

/-- All backward scalar integrability conditions follow for bounded measurable row tests,
for every finite observation schedule. -/
theorem backwardScalarIntegrable_of_controlled {n : ℕ}
    (D : DiffusionFamily) (rate : Row n) (hD : ∀ j, D.IsAdmissibleAt (rate j))
    (dt : ℕ → Time) (hdt : ∀ a, 0 < dt a)
    (g : ℕ → ℝ → ℝ) (hp : ∀ a, Measurable (Function.uncurry (D.p (dt a))))
    (hg : ∀ a, Measurable (g a)) (C : ℝ) (hC : 0 ≤ C) (hgb : ∀ a v, ‖g a v‖ ≤ C)
    (m : ℕ) (φ : Fin n → ℝ → ℝ) (hφ : SpectrallyControlledColumns D rate φ) :
    BackwardScalarIntegrable D.interval D.p dt g m φ := by
  induction m generalizing φ with
  | zero => trivial
  | succ m ih =>
    refine ⟨?_, ih _ (weightedColumnStep_controlled D rate hD dt m (hdt m) g (hp m)
      (hg m) C hC (hgb m) φ hφ)⟩
    intro u hu j
    obtain ⟨B, hB, hb⟩ := weightedColumnStep_integrable_bound D rate hD dt m (hdt m) g
      (hp m) (hg m) C hC (hgb m) φ hφ j
    exact (hb u hu).1

/-- The scalar integrability premise in the multitime continuous generating identity
is fully discharged by admissibility, nonnegative rates, and measurable density versions. -/
theorem backwardScalarIntegrable_eigenfunctions {n : ℕ}
    (D : DiffusionFamily) (rate : Row n) (hD : ∀ j, D.IsAdmissibleAt (rate j))
    (hr : ∀ j, 0 ≤ rate j) (dt : ℕ → Time) (hdt : ∀ a, 0 < dt a)
    (g : ℕ → ℝ → ℝ) (hp : ∀ a, Measurable (Function.uncurry (D.p (dt a))))
    (hg : ∀ a, Measurable (g a)) (C : ℝ) (hC : 0 ≤ C) (hgb : ∀ a v, ‖g a v‖ ≤ C)
    (m : ℕ) :
    BackwardScalarIntegrable D.interval D.p dt g m (fun j => D.eigenfunction (rate j)) :=
  backwardScalarIntegrable_of_controlled D rate hD dt hdt g hp hg C hC hgb m _
    (eigenfunction_spectrallyControlled D rate hD hr)

end MatrixBMDrift.AppendixB
