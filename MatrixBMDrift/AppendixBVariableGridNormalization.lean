module

public import MatrixBMDrift.AppendixBVariableGridLawAssembly

/-! Signed determinant integration determines the normalization before any
positivity of the full determinant has been proved. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory Matrix InfiniteDyson
open scoped BigOperators ENNReal Classical

namespace MatrixBMDrift.AppendixB

/-- The integral of a signed marked determinant with any feasible number
of retained points is the exact ratio of row deficit factorials. -/
theorem integral_variableTimeMarkedDeterminant_mul_deficit {τ : Type*}
    [Fintype τ] [DecidableEq τ] (μ : Measure ℝ) [SigmaFinite μ]
    (K : τ → ℝ → τ → ℝ → ℝ) (capacity : τ → ℕ)
    (hrec : VariableMarkedScalarRecursion μ K capacity) {k : ℕ} (Γ : Fin k → τ)
    (hc : ∀ a, markCount Γ a ≤ capacity a)
    (hI : Integrable (timeMarkedDeterminant K Γ) (Measure.pi (fun _ : Fin k => μ))) :
    variableMarkDeficitFactorial capacity Γ *
      (∫ y, timeMarkedDeterminant K Γ y ∂Measure.pi (fun _ : Fin k => μ)) =
        variableGridNormalization capacity := by
  induction k with
  | zero =>
    simp [variableMarkDeficitFactorial, variableGridNormalization, markCount,
      timeMarkedDeterminant, markedKernelDeterminant, integral_const, Measure.real]
  | succ k ih =>
    let a := Γ 0
    let γ := Fin.tail Γ
    have hΓ : Fin.cons a γ = Γ := Fin.cons_self_tail Γ
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => ℝ) 0
    have hE := measurePreserving_piFinSuccAbove (fun _ : Fin (k+1) => μ) 0
    have hip := hE.symm.integrable_comp_emb e.symm.measurableEmbedding |>.mpr hI
    change Integrable (fun p : ℝ × (Fin k → ℝ) => timeMarkedDeterminant K Γ (e.symm p))
      (μ.prod (Measure.pi (fun _ : Fin k => μ))) at hip
    have he (u : ℝ) (y : Fin k → ℝ) : e.symm (u,y) = Fin.cons u y := by
      simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
    let d := (capacity a : ℝ) - (markCount γ a : ℝ)
    have hs : (fun y => ∫ u, timeMarkedDeterminant K Γ (e.symm (u,y)) ∂μ)
        =ᵐ[Measure.pi (fun _ : Fin k => μ)] (fun y => d * timeMarkedDeterminant K γ y) := by
      filter_upwards [hrec k γ a] with y hy
      simp_rw [he, ← hΓ]
      exact hy
    have hInt := hip.integral_prod_right.congr hs
    have hh (b : τ) : markCount γ b ≤ capacity b := by
      have h := hc b
      rw [← hΓ, markCount_cons] at h
      omega
    have hd : 0 < d := by
      have h := hc a
      rw [← hΓ, markCount_cons, ite_eq_left rfl] at h
      have hlt : markCount γ a < capacity a := by omega
      exact sub_pos.mpr (by exact_mod_cast hlt)
    have htail : Integrable (timeMarkedDeterminant K γ) (Measure.pi (fun _ : Fin k => μ)) := by
      apply (hInt.const_mul d⁻¹).congr
      exact Eventually.of_forall (fun y => by simp [← mul_assoc, inv_mul_cancel₀ hd.ne'])
    have hIntegral :
        (∫ y, timeMarkedDeterminant K Γ y ∂Measure.pi (fun _ : Fin (k+1) => μ)) =
          d * ∫ y, timeMarkedDeterminant K γ y ∂Measure.pi (fun _ : Fin k => μ) := by
      calc
        _ = ∫ p, timeMarkedDeterminant K Γ (e.symm p)
            ∂(μ.prod (Measure.pi (fun _ : Fin k => μ))) :=
          (hE.symm.integral_comp e.symm.measurableEmbedding _).symm
        _ = ∫ y, ∫ u, timeMarkedDeterminant K Γ (e.symm (u,y)) ∂μ
            ∂(Measure.pi (fun _ : Fin k => μ)) := integral_prod_symm _ hip
        _ = _ := by rw [integral_congr_ae hs, integral_const_mul]
    have hpot : variableMarkDeficitFactorial capacity γ =
        d * variableMarkDeficitFactorial capacity Γ := by
      rw [← hΓ]
      exact variableMarkDeficitFactorial_cons γ a (by simpa only [hΓ] using hc a)
    rw [hIntegral, ← mul_assoc, mul_comm (variableMarkDeficitFactorial capacity Γ) d, ← hpot]
    exact ih γ hh htail

/-- A fully occupied labelled variable-width determinant integrates to the
product of the row factorials. -/
theorem integral_variableGridFullDeterminant_product {τ : Type*}
    [Fintype τ] [DecidableEq τ] (capacity : τ → ℕ) (μ : Measure ℝ) [SigmaFinite μ]
    (K : τ → ℝ → τ → ℝ → ℝ) (hrec : VariableMarkedScalarRecursion μ K capacity)
    (F : ((a : τ) → Fin (capacity a) → ℝ) → ℝ)
    (hF : ∀ y, F y = (Matrix.of fun a b : (Σ a, Fin (capacity a)) =>
      K a.1 (y a.1 a.2) b.1 (y b.1 b.2)).det)
    (hI : Integrable F (variableGridProductReference capacity μ)) :
    (∫ y, F y ∂variableGridProductReference capacity μ) = variableGridNormalization capacity := by
  let e := variableGridFlattenEquiv capacity
  let Γ : Fin (Fintype.card (Σ a, Fin (capacity a))) → τ :=
    fun i => (variableGridSlotEnumeration capacity i).1
  have hE := measurePreserving_variableGridFlattenEquiv capacity μ
  have hflat (x : Fin (Fintype.card (Σ a, Fin (capacity a))) → ℝ) :
      F (e.symm x) = timeMarkedDeterminant K Γ x :=
    variableGridDeterminant_flatten capacity K F hF x
  have hI' := hE.symm.integrable_comp_emb e.symm.measurableEmbedding |>.mpr hI
  change Integrable (fun x => F (e.symm x)) _ at hI'
  simp_rw [hflat] at hI'
  have hcount (a : τ) : markCount Γ a = capacity a := markCount_variableGridSlotEnumeration capacity a
  have h := integral_variableTimeMarkedDeterminant_mul_deficit μ K capacity hrec Γ
    (fun a => (hcount a).le) hI'
  have hpot : variableMarkDeficitFactorial capacity Γ = 1 := by
    simp [variableMarkDeficitFactorial, hcount]
  rw [hpot, one_mul] at h
  rw [← hE.symm.integral_comp e.symm.measurableEmbedding F]
  change (∫ x, F (e.symm x) ∂Measure.pi (fun _ : Fin (Fintype.card (Σ a, Fin (capacity a))) => μ)) = _
  simp_rw [hflat]
  exact h

/-- Diffuse chamber symmetrization preserves the real signed normalization. -/
theorem integral_variableGridProduct_eq_factorial_mul_ordered (J : Finset ℝ) (capacity : J → ℕ)
    (μ : Measure ℝ) [SigmaFinite μ] [NullSingletonClass μ]
    (F : ((t : J) → Fin (capacity t) → ℝ) → ℝ) (hF : Measurable F)
    (hsym : ∀ (σ : (t : J) → Equiv.Perm (Fin (capacity t))) y, F (fun t => y t ∘ σ t) = F y)
    (hi : Integrable F (variableGridOrderedReference J capacity μ)) :
    (∫ y, F y ∂variableGridProductReference capacity μ) =
      variableGridNormalization capacity * ∫ y, F y ∂variableGridOrderedReference J capacity μ := by
  have hI := integrable_variableGridProduct_of_ordered J capacity μ F hF hsym hi
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hI,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi,
    lintegral_variableGridProduct_eq_factorial_mul_ordered J capacity μ
      (fun y => ENNReal.ofReal (F y)) (fun σ y => by rw [hsym]),
    lintegral_variableGridProduct_eq_factorial_mul_ordered J capacity μ
      (fun y => ENNReal.ofReal (-F y)) (fun σ y => by rw [hsym]),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ← mul_sub, ENNReal.toReal_prod]
  simp [variableGridNormalization]

/-- The row-ordered full determinant of a recursive kernel has integral
one, even when only its signed integrability is known. -/
theorem integral_variableGridFullDeterminant_ordered (J : Finset ℝ) (capacity : J → ℕ)
    (μ : Measure ℝ) [SigmaFinite μ] [NullSingletonClass μ]
    (K : J → ℝ → J → ℝ → ℝ) (hrec : VariableMarkedScalarRecursion μ K capacity)
    (F : ((a : J) → Fin (capacity a) → ℝ) → ℝ)
    (hF : ∀ y, F y = (Matrix.of fun a b : (Σ a : J, Fin (capacity a)) =>
      K a.1 (y a.1 a.2) b.1 (y b.1 b.2)).det)
    (hFm : Measurable F) (hi : Integrable F (variableGridOrderedReference J capacity μ)) :
    (∫ y, F y ∂variableGridOrderedReference J capacity μ) = 1 := by
  have hsym := variableGridFullDeterminant_rowPerm J capacity K F hF
  have hc := integral_variableGridFullDeterminant_product capacity μ K hrec F hF
    (integrable_variableGridProduct_of_ordered J capacity μ F hFm hsym hi)
  rw [integral_variableGridProduct_eq_factorial_mul_ordered J capacity μ F hFm hsym hi] at hc
  exact (mul_left_cancel₀ (variableGridNormalization_pos capacity).ne'
    (hc.trans (mul_one _).symm))

/-- A location-independent proportionality to an actual normalized density
forces exact agreement, including the sign of the full determinant. -/
theorem ae_variableGridFullDeterminant_eq_of_proportional (J : Finset ℝ) (capacity : J → ℕ)
    (μ : Measure ℝ) [SigmaFinite μ] [NullSingletonClass μ]
    (K : J → ℝ → J → ℝ → ℝ) (hrec : VariableMarkedScalarRecursion μ K capacity)
    (F G : ((a : J) → Fin (capacity a) → ℝ) → ℝ)
    (hF : ∀ y, F y = (Matrix.of fun a b : (Σ a : J, Fin (capacity a)) =>
      K a.1 (y a.1 a.2) b.1 (y b.1 b.2)).det)
    (hFm : Measurable F) (hi : Integrable G (variableGridOrderedReference J capacity μ))
    (hG : (∫ y, G y ∂variableGridOrderedReference J capacity μ) = 1)
    (c : ℝ) (hc : F =ᵐ[variableGridOrderedReference J capacity μ] fun y => c * G y) :
    F =ᵐ[variableGridOrderedReference J capacity μ] G := by
  have hI : Integrable F (variableGridOrderedReference J capacity μ) := (hi.const_mul c).congr hc.symm
  have h := integral_variableGridFullDeterminant_ordered J capacity μ K hrec F hF hFm hI
  rw [integral_congr_ae hc, integral_const_mul, hG, mul_one] at h
  simpa only [h, one_mul] using hc

end MatrixBMDrift.AppendixB
