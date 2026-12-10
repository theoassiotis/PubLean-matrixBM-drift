module

public import MatrixBMDrift.AppendixBDeterminantalMass

/-! Actual coordinate marginals of finite-rank correlation determinants. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Matrix MeasureTheory
open scoped BigOperators ENNReal

namespace MatrixBMDrift.AppendixB

/-- Density transport through a measure-preserving measurable equivalence. -/
theorem map_withDensity_measurableEquiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} (e : α ≃ᵐ β)
    (he : MeasurePreserving e μ ν) (H : α → ℝ≥0∞) (hH : Measurable H) :
    (μ.withDensity H).map e = ν.withDensity (fun z => H (e.symm z)) := by
  ext S hS
  rw [Measure.map_apply e.measurable hS, withDensity_apply _ (hS.preimage e.measurable),
    withDensity_apply _ hS, ← lintegral_indicator hS,
    ← lintegral_indicator (hS.preimage e.measurable)]
  have heint := he.lintegral_comp ((hH.comp e.symm.measurable).indicator hS)
  change (∫⁻ a, S.indicator (fun z => H (e.symm z)) (e a) ∂μ) = _ at heint
  simp only [Function.comp_def] at heint
  rw [← heint]
  apply lintegral_congr
  intro z
  by_cases hz : e z ∈ S <;> simp [hz]

/-- Signed-density Fubini for a literal second-coordinate pushforward. -/
theorem map_withDensity_snd_ofReal {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν]
    (f : α × β → ℝ) (hf : Measurable f) (hi : Integrable f (μ.prod ν))
    (hn : ∀ᵐ p ∂μ.prod ν, 0 ≤ f p) :
    ((μ.prod ν).withDensity (fun p => ENNReal.ofReal (f p))).map Prod.snd =
      ν.withDensity (fun y => ENNReal.ofReal (∫ a, f (a,y) ∂μ)) := by
  have hg : Measurable (fun y => ∫⁻ a, ENNReal.ofReal (f (a,y)) ∂μ) :=
    (hf.ennreal_ofReal).lintegral_prod_left
  have hpos : ∀ᵐ y ∂ν, ∀ᵐ a ∂μ, 0 ≤ f (a,y) := by
    exact Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae hn)
  have hsec := hi.prod_left_ae
  have heq : (fun y => ∫⁻ a, ENNReal.ofReal (f (a,y)) ∂μ) =ᵐ[ν]
      (fun y => ENNReal.ofReal (∫ a, f (a,y) ∂μ)) := by
    filter_upwards [hpos, hsec] with y hy hiy
    exact (ofReal_integral_eq_lintegral_ofReal hiy hy).symm
  rw [← withDensity_congr_ae heq]
  ext S hS
  rw [Measure.map_apply measurable_snd hS, withDensity_apply _ (hS.preimage measurable_snd),
    withDensity_apply _ hS, ← lintegral_indicator hS,
    ← lintegral_indicator (hS.preimage measurable_snd)]
  rw [lintegral_prod_symm _ ((hf.ennreal_ofReal).indicator
    (hS.preimage measurable_snd)).aemeasurable]
  apply lintegral_congr
  intro y
  by_cases hy : y ∈ S <;> simp [hy]

/-- Exact deletion of one coordinate from a determinantal density, as an
equality of actual measures. The lower determinant's positivity follows from
this density transport rather than being added as a new premise. -/
theorem map_kernelDensity_tail {N k : ℕ} (μ : Measure ℝ) [SigmaFinite μ]
    (K : ℝ → ℝ → ℝ) (hK : ProjectionKernel μ K N) (c : ℝ)
    (hdet : Measurable (fun y : Fin (k+1) → ℝ => kernelDeterminant K y))
    (hint : Integrable (fun y : Fin (k+1) → ℝ => kernelDeterminant K y)
      (Measure.pi (fun _ => μ)))
    (hnonneg : ∀ᵐ y ∂Measure.pi (fun _ : Fin (k+1) => μ),
      0 ≤ c * kernelDeterminant K y) :
    ((Measure.pi (fun _ : Fin (k+1) => μ)).withDensity
      (fun y => ENNReal.ofReal (c * kernelDeterminant K y))).map Fin.tail =
    (Measure.pi (fun _ : Fin k => μ)).withDensity
      (fun y => ENNReal.ofReal ((c * ((N : ℝ)-(k : ℝ))) * kernelDeterminant K y)) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => ℝ) 0
  have he := measurePreserving_piFinSuccAbove (fun _ : Fin (k+1) => μ) 0
  have hi := he.symm.integrable_comp_emb e.symm.measurableEmbedding |>.mpr (hint.const_mul c)
  have hn := he.symm.quasiMeasurePreserving.ae hnonneg
  have hcf : Measurable (fun y : Fin (k+1) → ℝ => c * kernelDeterminant K y) :=
    measurable_const.mul hdet
  have hm := hcf.comp e.symm.measurable
  have ht : (Fin.tail : (Fin (k+1) → ℝ) → (Fin k → ℝ)) = Prod.snd ∘ e := by
    funext y i
    simp [e, MeasurableEquiv.piFinSuccAbove, Fin.tail_def]
  rw [ht, ← Measure.map_map measurable_snd e.measurable,
    map_withDensity_measurableEquiv e he _ hcf.ennreal_ofReal]
  simp only [Function.comp_def] at hm hi
  rw [map_withDensity_snd_ofReal _ _ _ hm hi hn]
  congr 1
  funext y
  congr 1
  have heq (a : ℝ) : e.symm (a,y) = prependPoint a y := by
    simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, prependPoint]
  simp_rw [heq]
  rw [integral_const_mul, (integral_kernelDeterminant_prepend μ K hK y).2]
  ring

/-- Positivity of each lower density is inherited from its actual upper
measure and the proved determinant integration law. -/
theorem kernelDensity_tail_nonneg_ae {N k : ℕ} (μ : Measure ℝ) [SigmaFinite μ]
    (K : ℝ → ℝ → ℝ) (hK : ProjectionKernel μ K N) (c : ℝ)
    (hnonneg : ∀ᵐ y ∂Measure.pi (fun _ : Fin (k+1) => μ),
      0 ≤ c * kernelDeterminant K y) :
    ∀ᵐ y ∂Measure.pi (fun _ : Fin k => μ),
      0 ≤ (c * ((N : ℝ)-(k : ℝ))) * kernelDeterminant K y := by
  have he := (measurePreserving_piFinSuccAbove (fun _ : Fin (k+1) => μ) 0).symm
  have hn := he.quasiMeasurePreserving.ae hnonneg
  have hsec := Measure.ae_ae_of_ae_prod
    ((Measure.measurePreserving_swap (μ := Measure.pi (fun _ : Fin k => μ))
      (ν := μ)).quasiMeasurePreserving.ae hn)
  filter_upwards [hsec] with y hy
  have hi : 0 ≤ ∫ a, c * kernelDeterminant K (prependPoint a y) ∂μ := by
    apply integral_nonneg_of_ae
    change ∀ᵐ a ∂μ, 0 ≤ c * kernelDeterminant K (prependPoint a y)
    simpa [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      Fin.insertNth_zero, prependPoint] using hy
  rw [integral_const_mul, (integral_kernelDeterminant_prepend μ K hK y).2] at hi
  simpa only [mul_assoc] using hi

/-- Delete the first `m` coordinates from a literal finite tuple. -/
def deleteCoordinates (k : ℕ) : (m : ℕ) → (Fin (k+m) → ℝ) → (Fin k → ℝ)
  | 0, y => y
  | m+1, y => deleteCoordinates k m (Fin.tail y)

theorem measurable_deleteCoordinates (k m : ℕ) : Measurable (deleteCoordinates k m) := by
  induction m with
  | zero => exact measurable_id
  | succ m ih => exact ih.comp (measurable_pi_iff.mpr (fun i => measurable_pi_apply i.succ))

/-- The exact coefficient accumulated by repeated actual coordinate deletion. -/
def deletionCoefficient (N k : ℕ) : ℕ → ℝ → ℝ
  | 0, c => c
  | m+1, c => deletionCoefficient N k m (c * ((N : ℝ)-(k+m : ℕ)))

/-- All lower-order coordinate marginals, with no residual conditional
integrability or lower-density positivity premise. -/
theorem map_kernelDensity_deleteCoordinates {N : ℕ} (μ : Measure ℝ) [SigmaFinite μ]
    (K : ℝ → ℝ → ℝ) (hK : ProjectionKernel μ K N)
    (hdet : ∀ k, Measurable (fun y : Fin k → ℝ => kernelDeterminant K y))
    (hint : ∀ k, Integrable (fun y : Fin k → ℝ => kernelDeterminant K y)
      (Measure.pi (fun _ => μ))) (k m : ℕ) (c : ℝ)
    (hnonneg : ∀ᵐ y ∂Measure.pi (fun _ : Fin (k+m) => μ),
      0 ≤ c * kernelDeterminant K y) :
    ((Measure.pi (fun _ : Fin (k+m) => μ)).withDensity
      (fun y => ENNReal.ofReal (c * kernelDeterminant K y))).map (deleteCoordinates k m) =
    (Measure.pi (fun _ : Fin k => μ)).withDensity
      (fun y => ENNReal.ofReal (deletionCoefficient N k m c * kernelDeterminant K y)) := by
  induction m generalizing c with
  | zero => simp [deleteCoordinates, deletionCoefficient]
  | succ m ih =>
    change Measure.map (deleteCoordinates k m ∘
      (Fin.tail : (Fin ((k+m)+1) → ℝ) → (Fin (k+m) → ℝ))) _ = _
    rw [← Measure.map_map (measurable_deleteCoordinates k m)
      (measurable_pi_iff.mpr (fun i => measurable_pi_apply i.succ))]
    have hs := map_kernelDensity_tail (k := k+m) μ K hK c (hdet _) (hint _) hnonneg
    exact (congrArg (Measure.map (deleteCoordinates k m)) hs).trans
      (ih _ (kernelDensity_tail_nonneg_ae μ K hK c hnonneg))

/-- Exact falling-factorial value of the marginal coefficient. -/
theorem deletionCoefficient_eq_descFactorial (N k m : ℕ) (c : ℝ) (hle : k+m ≤ N) :
    deletionCoefficient N k m c = c * ((N-k).descFactorial m : ℝ) := by
  induction m generalizing c with
  | zero => simp [deletionCoefficient]
  | succ m ih =>
    rw [deletionCoefficient, ih _ (by omega), Nat.descFactorial_succ, Nat.cast_mul]
    have h1 : k+m ≤ N := by omega
    have h2 : m ≤ N-k := by omega
    rw [Nat.cast_sub h2, Nat.cast_sub (by omega : k ≤ N)]
    push_cast
    ring

/-- Marginalizing a full-size normalized projection density gives the
standard `(N-k)! / N! * det K` density on any retained terminal tuple. -/
theorem map_kernelDensity_full_marginal {k m : ℕ} (μ : Measure ℝ) [SigmaFinite μ]
    (K : ℝ → ℝ → ℝ) (hK : ProjectionKernel μ K (k+m))
    (hdet : ∀ k, Measurable (fun y : Fin k → ℝ => kernelDeterminant K y))
    (hint : ∀ k, Integrable (fun y : Fin k → ℝ => kernelDeterminant K y)
      (Measure.pi (fun _ => μ)))
    (hnonneg : ∀ᵐ y ∂Measure.pi (fun _ : Fin (k+m) => μ), 0 ≤ kernelDeterminant K y) :
    ((Measure.pi (fun _ : Fin (k+m) => μ)).withDensity
      (fun y => ENNReal.ofReal (kernelDeterminant K y / ((k+m).factorial : ℝ)))).map
        (deleteCoordinates k m) =
    (Measure.pi (fun _ : Fin k => μ)).withDensity
      (fun y => ENNReal.ofReal (((m.factorial : ℝ) / ((k+m).factorial : ℝ)) *
        kernelDeterminant K y)) := by
  have hn : ∀ᵐ y ∂Measure.pi (fun _ : Fin (k+m) => μ),
      0 ≤ (1 / ((k+m).factorial : ℝ)) * kernelDeterminant K y := by
    filter_upwards [hnonneg] with y hy
    exact mul_nonneg (by positivity) hy
  have h := map_kernelDensity_deleteCoordinates μ K hK hdet hint k m
    (1 / ((k+m).factorial : ℝ)) hn
  rw [deletionCoefficient_eq_descFactorial _ _ _ _ (by omega), Nat.add_sub_cancel_left,
    Nat.descFactorial_self] at h
  simpa only [div_eq_mul_inv, one_mul, mul_one, mul_comm] using h

end MatrixBMDrift.AppendixB
