module

public import InfiniteDyson.FiniteComplexBrownianSubdeterminant
public import InfiniteDyson.FiniteSourceInterpolation
public import Mathlib.Probability.Distributions.Gaussian.Fernique

/-! The interpolation determinant factor in the Hölder estimate (4.16). -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory
open scoped BigOperators Classical NNReal

namespace InfiniteDyson

theorem continuous_sourceRootInterpolation {b : ℝ} (u : ExtendedInitial b) (x : ℝ)
    (hx : 0 < u.rootMeasure {x}) : Continuous (sourceRootInterpolation u x hx) := by
  have hratio : Continuous (rootInterpolation u x hx) :=
    (rootDeletedData u x hx).canonical_entire.continuous.div_const _
  change Continuous (fun z => sourceRootInterpolation u x hx z)
  by_cases hout : b < |x|
  · simp only [sourceRootInterpolation, ite_eq_left hout]
    exact (by fun_prop : Continuous (fun z : ℂ => Complex.exp (z / (x : ℂ) - 1))).mul hratio
  · simpa only [sourceRootInterpolation, ite_eq_right hout] using hratio

theorem measurable_interpolationDet {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    (f : ι → ℂ → ℂ) (hf : ∀ i, Measurable (f i)) (z : ι → Ω → ℂ)
    (hz : ∀ j, Measurable (z j)) :
    Measurable (fun ω => (Matrix.of (fun i j => f i (z j ω))).det) := by
  simp_rw [Matrix.det_apply', Matrix.of_apply]
  have hEntry (i j : ι) : Measurable (fun ω => f i (z j ω)) := (hf i).comp (hz j)
  fun_prop

/-- Definition 4.3's outer correction has arbitrarily small quadratic type,
uniformly for every outer atom at the fixed cutoff. -/
theorem norm_sourceRootInterpolation_le {b η : ℝ} (hb : 0 < b) (hη : 0 < η)
    (u : ExtendedInitial b) (x : ℝ) (hx : 0 < u.rootMeasure {x}) (z : ℂ) :
    ‖sourceRootInterpolation u x hx z‖ ≤
      (Real.exp (η⁻¹ * (b⁻¹ / 2) ^ 2) * Real.exp (η * ‖z‖ ^ 2)) *
        ‖rootInterpolation u x hx z‖ := by
  have hYoung : ‖z‖ * b⁻¹ ≤ η * ‖z‖ ^ 2 + η⁻¹ * (b⁻¹ / 2) ^ 2 := by
    have h := two_mul_le_add_mul_sq (a := ‖z‖) (b := b⁻¹ / 2) hη
    linarith only [h]
  have hExp : 1 ≤ Real.exp (η⁻¹ * (b⁻¹ / 2) ^ 2) * Real.exp (η * ‖z‖ ^ 2) := by
    rw [← Real.exp_add, Real.one_le_exp_iff]
    positivity
  by_cases hout : b < |x|
  · rw [sourceRootInterpolation_outer u x hx hout, norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [Complex.norm_exp, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hxnorm : (‖(x : ℂ)‖)⁻¹ ≤ b⁻¹ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      simpa only [one_div] using one_div_le_one_div_of_le hb hout.le
    have hre : (z / (x : ℂ) - 1).re ≤ ‖z‖ * b⁻¹ := by
      rw [Complex.sub_re, Complex.one_re]
      calc
        _ ≤ (z / (x : ℂ)).re := sub_le_self _ zero_le_one
        _ ≤ ‖z / (x : ℂ)‖ := Complex.re_le_norm _
        _ ≤ _ := by
          rw [norm_div, div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left hxnorm (norm_nonneg _)
    linarith only [hre, hYoung]
  · rw [sourceRootInterpolation, ite_eq_right hout]
    exact le_mul_of_one_le_left (norm_nonneg _) hExp

/-- The uniform estimate (4.3) for the full source factors on the approximating
data and all their spatial truncations. -/
theorem uniform_sourceRootInterpolation_bound_of_squareSeparation {b : ℝ} (hb : 0 < b)
    {u : ℕ → ExtendedInitial b} {v : ExtendedInitial b} {ξN : ℕ → Configuration}
    {ξ : Configuration} {r : ℕ → ℝ}
    (hemb : ∀ n, (u n).IsEmbedding (ξN n).mass (r n))
    (h : ExtendedInitial.Converges u v) (hroot : v.rootMeasure = ξ.mass)
    (hInfinite : ξ.Infinite) (hsimple : ∀ n, (ξN n).Simple)
    (hsep : UniformSquareSeparation ξN) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ n z,
      (∀ x (hx : 0 < (u n).rootMeasure {x}),
        ‖sourceRootInterpolation (u n) x hx z‖ ≤ C * Real.exp (η * (‖z‖ ^ 2 + x ^ 2))) ∧
      ∀ L x (hx : 0 < ((u n).spatialTruncate L).rootMeasure {x}),
        ‖sourceRootInterpolation ((u n).spatialTruncate L) x hx z‖ ≤
          C * Real.exp (η * (‖z‖ ^ 2 + x ^ 2)) := by
  let ε := η / 2
  have hε : 0 < ε := by positivity
  obtain ⟨C, hC, hbound⟩ :=
    uniform_rootInterpolation_bound_of_squareSeparation hb hemb h hroot hInfinite hsimple hsep hε
  let c := Real.exp (ε⁻¹ * (b⁻¹ / 2) ^ 2)
  have majorize (w : ExtendedInitial b) (x : ℝ) (hx : 0 < w.rootMeasure {x}) (z : ℂ)
      (hw : ‖rootInterpolation w x hx z‖ ≤ C * Real.exp (ε * (‖z‖ ^ 2 + x ^ 2))) :
      ‖sourceRootInterpolation w x hx z‖ ≤ (c * C) * Real.exp (η * (‖z‖ ^ 2 + x ^ 2)) := by
    calc
      _ ≤ (c * Real.exp (ε * ‖z‖ ^ 2)) * ‖rootInterpolation w x hx z‖ :=
        norm_sourceRootInterpolation_le hb hε w x hx z
      _ ≤ (c * Real.exp (ε * ‖z‖ ^ 2)) * (C * Real.exp (ε * (‖z‖ ^ 2 + x ^ 2))) :=
        mul_le_mul_of_nonneg_left hw (by positivity)
      _ = (c * C) * Real.exp (ε * ‖z‖ ^ 2 + ε * (‖z‖ ^ 2 + x ^ 2)) := by
        rw [Real.exp_add]
        ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by positivity)
        dsimp [ε]
        nlinarith [sq_nonneg x]
  exact ⟨c * C, by positivity, fun n z =>
    ⟨fun x hx => majorize _ x hx z ((hbound n z).1 x hx),
     fun L x hx => majorize _ x hx z ((hbound n z).2 L x hx)⟩⟩

private theorem norm_interpolationDet_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → ℝ) (z : ι → ℂ) (f : ι → ℂ → ℂ) {C η : ℝ}
    (hbound : ∀ i z, ‖f i z‖ ≤ C * Real.exp (η * (‖z‖ ^ 2 + (x i) ^ 2))) :
    ‖(Matrix.of (fun i j => f i (z j))).det‖ ≤
      ((Fintype.card ι).factorial : ℝ) * C ^ Fintype.card ι *
        Real.exp (η * ((∑ j, ‖z j‖ ^ 2) + ∑ i, (x i) ^ 2)) := by
  let M : ℝ := C ^ Fintype.card ι * Real.exp (η * ((∑ j, ‖z j‖ ^ 2) + ∑ i, (x i) ^ 2))
  have hterm (σ : Equiv.Perm ι) :
      ‖((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ j, f (σ j) (z j)‖ ≤ M := by
    have hsign : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [norm_mul, hsign, one_mul, norm_prod]
    calc
      _ ≤ ∏ j, C * Real.exp (η * (‖z j‖ ^ 2 + (x (σ j)) ^ 2)) :=
        Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => hbound (σ j) (z j))
      _ = M := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, ← Real.exp_sum,
          ← Finset.mul_sum, Finset.sum_add_distrib, Equiv.sum_comp σ (fun j => (x j) ^ 2)]
        simp only [Finset.card_univ, M]
  calc
    _ ≤ ∑ σ : Equiv.Perm ι, ‖((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ j, f (σ j) (z j)‖ := by
      rw [Matrix.det_apply']
      simpa only [Matrix.of_apply] using norm_sum_le Finset.univ
        (fun σ : Equiv.Perm ι => ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ j, f (σ j) (z j))
    _ ≤ ∑ _ : Equiv.Perm ι, M := Finset.sum_le_sum fun σ _ => hterm σ
    _ = _ := by simp [M, Fintype.card_perm, nsmul_eq_mul, mul_assoc]

private theorem sq_norm_shifted_complex_le (x u v : ℝ) :
    ‖(((x + u : ℝ) : ℂ) + Complex.I * (v : ℂ))‖ ^ 2 ≤ 2 * x ^ 2 + 2 * u ^ 2 + 2 * v ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
    mul_zero, Complex.I_im, one_mul, sub_zero, zero_add, Complex.add_im, Complex.mul_im, zero_mul]
  nlinarith [sq_nonneg (x - u), sq_nonneg v]

private theorem norm_interpolationDet_fourth_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x u v : ι → ℝ) (f : ι → ℂ → ℂ) {C η : ℝ} (hC : 0 ≤ C) (hη : 0 ≤ η)
    (hbound : ∀ i z, ‖f i z‖ ≤ C * Real.exp (η * (‖z‖ ^ 2 + (x i) ^ 2))) :
    ‖(Matrix.of (fun i j => f i (((x j + u j : ℝ) : ℂ) +
      Complex.I * (v j : ℂ)))).det‖ ^ 4 ≤
      (((Fintype.card ι).factorial : ℝ) * C ^ Fintype.card ι) ^ 4 *
        Real.exp (12 * η * ∑ j, (x j) ^ 2) *
          ∏ j, (Real.exp ((8 * η) * (u j) ^ 2) * Real.exp ((8 * η) * (v j) ^ 2)) := by
  let z (j : ι) : ℂ := (((x j + u j : ℝ) : ℂ) + Complex.I * (v j : ℂ))
  let A : ℝ := ((Fintype.card ι).factorial : ℝ) * C ^ Fintype.card ι
  have hZ : (∑ j, ‖z j‖ ^ 2) + (∑ j, (x j) ^ 2) ≤
      (∑ j, (3 * (x j) ^ 2 + 2 * (u j) ^ 2 + 2 * (v j) ^ 2)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    have h := sq_norm_shifted_complex_le (x j) (u j) (v j)
    change ‖z j‖ ^ 2 ≤ _ at h
    linarith only [h]
  calc
    _ ≤ (A * Real.exp (η * ((∑ j, ‖z j‖ ^ 2) + ∑ j, (x j) ^ 2))) ^ 4 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_interpolationDet_le x z f hbound) _
    _ ≤ (A * Real.exp (η * (∑ j, (3 * (x j) ^ 2 + 2 * (u j) ^ 2 + 2 * (v j) ^ 2)))) ^ 4 := by
      gcongr
    _ = _ := by
      have he : (4 : ℝ) * (η * ∑ j, (3 * (x j) ^ 2 + 2 * (u j) ^ 2 + 2 * (v j) ^ 2)) =
          12 * η * (∑ j, (x j) ^ 2) + ∑ j, (8 * η * (u j) ^ 2 + 8 * η * (v j) ^ 2) := by
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        ring
      rw [mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat, he, Real.exp_add, Real.exp_sum]
      simp_rw [Real.exp_add]
      dsimp only [A]
      ring

private theorem integrable_gaussianReal_exp_square (T : Time) :
    ∃ d : ℝ, 0 < d ∧ Integrable (fun x : ℝ => Real.exp (d * x ^ 2)) (gaussianReal 0 T) := by
  obtain ⟨d, hd, hi⟩ := IsGaussian.exists_integrable_exp_sq (gaussianReal 0 T)
  exact ⟨d, hd, by simpa only [Real.norm_eq_abs, sq_abs] using hi⟩

/-- The fourth moment of the reduced interpolation determinant on the
actual independent Brownian carriers. The cutoff on the interpolation type
and the Gaussian constant depend on the terminal time alone. -/
theorem BrownianFamily.exists_interpolationDet_fourth_bound (T : Time) :
    ∃ η₀ M : ℝ, 0 < η₀ ∧ 0 < M ∧
    ∀ {Ω Ψ : Type*} [mΩ : MeasurableSpace Ω] [mΨ : MeasurableSpace Ψ]
      {P : Measure Ω} {Q : Measure Ψ} {F : Filtration Time mΩ} {H : Filtration Time mΨ}
      {B : Particles Ω} {W : Particles Ψ}, BrownianFamily P F B → BrownianFamily Q H W →
    ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (ℓ k : ι → ℤ), Injective ℓ → Injective k →
    ∀ (x : ι → ℝ) (f : ι → ℂ → ℂ), (∀ i, Measurable (f i)) →
    ∀ C η : ℝ, 0 ≤ C → 0 ≤ η → η ≤ η₀ →
      (∀ i z, ‖f i z‖ ≤ C * Real.exp (η * (‖z‖ ^ 2 + (x i) ^ 2))) →
      let D (p : Ω × Ψ) := (Matrix.of (fun i j => f i
        (((x j + B (ℓ j) T p.1 : ℝ) : ℂ) + Complex.I * (W (k j) T p.2 : ℂ)))).det
      Integrable (fun p => ‖D p‖ ^ 4) (P.prod Q) ∧
      (∫ p, ‖D p‖ ^ 4 ∂P.prod Q) ≤
        (((Fintype.card ι).factorial : ℝ) * (C * M) ^ Fintype.card ι) ^ 4 *
          Real.exp (12 * η * ∑ j, (x j) ^ 2) := by
  obtain ⟨d, hd, hdInt⟩ := integrable_gaussianReal_exp_square T
  let μ := gaussianReal 0 T
  let M := 1 + ∫ u, Real.exp (d * u ^ 2) ∂μ
  have hM : 1 ≤ M := le_add_of_nonneg_right (integral_nonneg fun _ => Real.exp_nonneg _)
  refine ⟨d / 8, M, by positivity, zero_lt_one.trans_le hM, ?_⟩
  intro Ω Ψ mΩ mΨ P Q F H B W hB hW ι _ _ ℓ k hℓ hk x f hf C η hC hη hsmall hbound
  let b (u : ℝ) : ℝ := Real.exp ((8 * η) * u ^ 2)
  have hb : Integrable b μ := hdInt.mono' (by dsimp [b]; fun_prop)
    (Eventually.of_forall fun u => by
      change |Real.exp ((8 * η) * u ^ 2)| ≤ _
      rw [abs_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)))
  have hbM : (∫ u, b u ∂μ) ≤ M := by
    apply le_trans (integral_mono hb hdInt fun u => ?_) (by dsimp [M]; linarith)
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
  let ν := Measure.pi (fun _ : ι => μ.prod μ)
  let e (p : Ω × Ψ) (j : ι) : ℝ × ℝ := (B (ℓ j) T p.1, W (k j) T p.2)
  have hp : MeasurePreserving e (P.prod Q) ν := by
    have : IsProbabilityMeasure P :=
      ((hB.1 0).1.toIsPreBrownianReal.hasLaw_eval 0).isProbabilityMeasure
    have hcolumns := hB.measurePreserving_path_terminal_columns hW ℓ k hℓ hk T
    have heval := measurePreserving_pi _ (fun _ : ι => μ.prod μ) (fun j =>
      (hB.measurePreserving_eval_pathLaw (ℓ j) T).prod (MeasurePreserving.id μ))
    exact heval.comp hcolumns
  let g (a : ι → ℝ × ℝ) : ℝ := ‖(Matrix.of (fun i j => f i
    (((x j + (a j).1 : ℝ) : ℂ) + Complex.I * ((a j).2 : ℂ)))).det‖ ^ 4
  let A : ℝ := (((Fintype.card ι).factorial : ℝ) * C ^ Fintype.card ι) ^ 4 *
    Real.exp (12 * η * ∑ j, (x j) ^ 2)
  let G (a : ι → ℝ × ℝ) : ℝ := ∏ j, (b (a j).1 * b (a j).2)
  have hG : Integrable G ν := Integrable.fintype_prod
    (fun _ : ι => hb.mul_prod hb)
  have hgMeas : Measurable g := by
    dsimp only [g]
    exact (measurable_interpolationDet f hf _ (by intro j; fun_prop)).norm.pow_const _
  have hle (a) : g a ≤ A * G a :=
    norm_interpolationDet_fourth_le x (fun j => (a j).1) (fun j => (a j).2) f hC hη hbound
  have hint := (hG.const_mul A).mono' hgMeas.aestronglyMeasurable
    (Eventually.of_forall fun a => by
      rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ g a by positivity [g])]
      exact hle a)
  have hGmom : (∫ a, G a ∂ν) ≤ M ^ (4 * Fintype.card ι) := by
    have hInt : (∫ a, G a ∂ν) = ∏ _ : ι, (∫ u, b u ∂μ) * (∫ v, b v ∂μ) :=
      (integral_fintype_prod_eq_prod (fun (_ : ι) (a : ℝ × ℝ) => b a.1 * b a.2)).trans
        (Finset.prod_congr rfl fun _ _ => integral_prod_mul _ _)
    rw [hInt, Finset.prod_const, Finset.card_univ, pow_mul]
    have hb0 : 0 ≤ ∫ u, b u ∂μ := integral_nonneg (fun _ => Real.exp_nonneg _)
    apply pow_le_pow_left₀ (mul_nonneg hb0 hb0) _ _
    calc
      _ ≤ M * M := mul_le_mul hbM hbM hb0 (by linarith)
      _ = M ^ 2 := by ring
      _ ≤ M ^ 4 := pow_le_pow_right₀ hM (by norm_num)
  have hInt := hp.integrable_comp_of_integrable hint
  refine ⟨hInt, ?_⟩
  change (∫ p, (g ∘ e) p ∂P.prod Q) ≤ _
  rw [hp.hasLaw.integral_comp hgMeas.aestronglyMeasurable]
  calc
    _ ≤ ∫ a, A * G a ∂ν := integral_mono hint (hG.const_mul _) hle
    _ = A * ∫ a, G a ∂ν := integral_const_mul _ _
    _ ≤ A * M ^ (4 * Fintype.card ι) := mul_le_mul_of_nonneg_left hGmom (by positivity [A])
    _ = _ := by
      dsimp [A]
      rw [Nat.mul_comm 4 (Fintype.card ι), pow_mul, mul_pow, mul_pow, mul_pow, mul_pow]
      ring

end InfiniteDyson
