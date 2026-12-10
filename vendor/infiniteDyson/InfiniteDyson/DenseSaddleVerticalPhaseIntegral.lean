module

public import InfiniteDyson.DenseSaddleVerticalPhasePairs
public import InfiniteDyson.RelaxationGaussianRemainder

/-! Absolute Gaussian integrals and the local graph crossing estimate
for Assiotis–Li v1, Lemma 5.10 and Proposition 5.12, (5.36)–(5.37).
The single source-logarithm exception is always handled almost everywhere. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped BigOperators Topology
namespace InfiniteDyson

/-- The sum of the two one-dimensional saddle Gaussians. -/
def denseVerticalGaussianPair (c v s : ℝ) : ℝ :=
  Real.exp (-c * (s - v) ^ 2) + Real.exp (-c * (s + v) ^ 2)

theorem denseVerticalGaussianPair_nonneg (c v s : ℝ) :
    0 ≤ denseVerticalGaussianPair c v s := by unfold denseVerticalGaussianPair; positivity

theorem exp_nearest_saddle_le_denseVerticalGaussianPair (c v s : ℝ) :
    Real.exp (-c * (|s| - v) ^ 2) ≤ denseVerticalGaussianPair c v s := by
  unfold denseVerticalGaussianPair
  by_cases hs : 0 ≤ s
  · rw [abs_of_nonneg hs]
    exact le_add_of_nonneg_right (Real.exp_nonneg _)
  · rw [abs_of_neg (lt_of_not_ge hs), show (-s - v) ^ 2 = (s + v) ^ 2 by ring]
    exact le_add_of_nonneg_left (Real.exp_nonneg _)

theorem integrable_denseVerticalGaussianPair {c : ℝ} (hc : 0 < c) (v : ℝ) :
    Integrable (denseVerticalGaussianPair c v) :=
  ((integrable_exp_neg_mul_sq hc).comp_sub_right v).add
    ((integrable_exp_neg_mul_sq hc).comp_add_right v)

theorem integral_denseVerticalGaussianPair {c : ℝ} (hc : 0 < c) (v : ℝ) :
    (∫ s, denseVerticalGaussianPair c v s) = 2 * Real.sqrt (Real.pi / c) := by
  unfold denseVerticalGaussianPair
  rw [integral_add ((integrable_exp_neg_mul_sq hc).comp_sub_right v)
    ((integrable_exp_neg_mul_sq hc).comp_add_right v),
    integral_sub_right_eq_self (fun s : ℝ => Real.exp (-c * s ^ 2)) v,
    integral_add_right_eq_self (fun s : ℝ => Real.exp (-c * s ^ 2)) v, integral_gaussian]
  ring

theorem measurable_denseSaddleVerticalPhase (a : ℕ → ℝ) (N : ℕ) (t u x : ℝ) :
    Measurable (denseSaddleVerticalPhase a N t u x) := by
  unfold denseSaddleVerticalPhase denseSaddlePairedPolynomial
  fun_prop

/-- The exact vertical phase exponential is genuinely integrable, and
its integral is bounded independently of the saddle height and cutoff. -/
theorem integrable_and_integral_exp_denseSaddleVerticalPhase_le
    {a : ℕ → ℝ} {N : ℕ} (ha : ∀ j < N, a (j + 1) ≠ 0)
    {t u x v c : ℝ} (ht : 0 < t) (hv : 0 < v) (hc : 0 < c)
    (hcritical : t * denseSaddleResolvent a N 2 u v = 1)
    (hcount : c * v ^ 2 ≤ (densePairRoots a N (Icc (u - v) (u + v))).toReal) :
    Integrable (fun s => Real.exp (denseSaddleVerticalPhase a N t u x s -
      denseSaddleVerticalPhase a N t u x v)) ∧
    (∫ s, Real.exp (denseSaddleVerticalPhase a N t u x s - denseSaddleVerticalPhase a N t u x v)) ≤
      2 * Real.sqrt (Real.pi / (c / 24)) := by
  have hκ : 0 < c / 24 := by positivity
  have hG := integrable_denseVerticalGaussianPair hκ v
  have hb : ∀ᵐ s : ℝ, Real.exp (denseSaddleVerticalPhase a N t u x s -
      denseSaddleVerticalPhase a N t u x v) ≤ denseVerticalGaussianPair (c / 24) v s := by
    filter_upwards [ae_denseSaddleVerticalPhase_quadratic_gap ha ht hv hc.le hcritical hcount] with s hs
    exact (Real.exp_le_exp.mpr hs).trans (exp_nearest_saddle_le_denseVerticalGaussianPair _ _ _)
  have hM : AEStronglyMeasurable (fun s => Real.exp (denseSaddleVerticalPhase a N t u x s -
      denseSaddleVerticalPhase a N t u x v)) volume :=
    (((measurable_denseSaddleVerticalPhase a N t u x).sub_const _).exp).aestronglyMeasurable
  have hi := hG.mono' hM (by filter_upwards [hb] with s hs; simpa using hs)
  refine ⟨hi, ?_⟩
  exact (integral_mono_ae hi hG hb).trans_eq (integral_denseVerticalGaussianPair hκ v)

/-- A Lipschitz graph preserves the two-dimensional crossing radius,
with the exact shear constant `1+C`. -/
theorem norm_vertical_graph_shear_le {H : ℝ → ℝ} {u v C r s : ℝ}
    (hC : 0 ≤ C) (hLip : |H r - v| ≤ C * |r - u|) :
    ‖((r - u : ℝ) : ℂ) + Complex.I * ((s - v : ℝ) : ℂ)‖ ≤
      (1 + C) * ‖((u : ℂ) + Complex.I * (s : ℂ)) - ((r : ℂ) + Complex.I * (H r : ℂ))‖ := by
  let D := ((u : ℂ) + Complex.I * (s : ℂ)) - ((r : ℂ) + Complex.I * (H r : ℂ))
  have hEq : ((r - u : ℝ) : ℂ) + Complex.I * ((s - v : ℝ) : ℂ) =
      starRingEnd ℂ (-D) + Complex.I * ((H r - v : ℝ) : ℂ) := by
    dsimp only [D]
    push_cast
    simp only [map_neg, map_sub, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  have hRe : |r - u| ≤ ‖D‖ := by
    have hh := Complex.abs_re_le_norm D
    simpa [D, Complex.sub_re, Complex.add_re, Complex.mul_re, abs_sub_comm] using hh
  calc
    _ ≤ ‖D‖ + |H r - v| := by
      rw [hEq]
      simpa only [Complex.norm_conj, norm_neg, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs] using norm_add_le (starRingEnd ℂ (-D))
          (Complex.I * ((H r - v : ℝ) : ℂ))
    _ ≤ (1 + C) * ‖D‖ := by nlinarith [hLip, mul_le_mul_of_nonneg_left hRe hC]

/-- Gaussian crossing majorant in the physical local-graph variables.
The horizontal coordinate is centred at the saddle abscissa `u`. -/
def denseGraphGaussianMajorant (c u v C : ℝ) (p : ℝ × ℝ) : ℝ :=
  (1 + C) * saddlePairMajorant c v (p.1 - u, p.2)

theorem denseGraphGaussianMajorant_nonneg {C : ℝ} (hC : 0 ≤ C)
    (c u v : ℝ) (p : ℝ × ℝ) : 0 ≤ denseGraphGaussianMajorant c u v C p := by
  unfold denseGraphGaussianMajorant saddlePairMajorant
  exact mul_nonneg (by linarith) (add_nonneg (saddleGaussianMajorant_nonneg _ _ _)
    (saddleGaussianMajorant_nonneg _ _ _))

theorem integrable_denseGraphGaussianMajorant {c : ℝ} (hc : 0 < c) (u v C : ℝ) :
    Integrable (denseGraphGaussianMajorant c u v C) := by
  change Integrable (fun p : ℝ × ℝ => (1 + C) * saddlePairMajorant c v (p.1 - u, p.2))
  have hh := ((integrable_saddlePairMajorant hc v).comp_sub_right ((u, 0) : ℝ × ℝ)).const_mul (1 + C)
  simpa only [Prod.sub_def, sub_zero, denseGraphGaussianMajorant] using hh

/-- The whole-plane polar majorant is uniform in the moving crossing
and in the length of the local graph interval. -/
theorem integral_denseGraphGaussianMajorant {c : ℝ} (hc : 0 < c) (u v C : ℝ) :
    (∫ p, denseGraphGaussianMajorant c u v C p) =
      (1 + C) * (2 * Real.pi * Real.sqrt (Real.pi / c)) := by
  unfold denseGraphGaussianMajorant
  rw [integral_const_mul]
  have hh := integral_sub_right_eq_self (μ := volume) (saddlePairMajorant c v) ((u, 0) : ℝ × ℝ)
  simp only [Prod.sub_def, sub_zero] at hh
  rw [hh, integral_saddlePairMajorant hc]

/-- Inverse-distance form of the graph shear, away from its one crossing. -/
theorem norm_vertical_graph_inv_le {H : ℝ → ℝ} {u v C r s : ℝ}
    (hC : 0 ≤ C) (hLip : |H r - v| ≤ C * |r - u|) (hp : (r - u, s) ≠ (0, v)) :
    ‖((u : ℂ) + Complex.I * (s : ℂ)) - ((r : ℂ) + Complex.I * (H r : ℂ))‖⁻¹ ≤
      (1 + C) * ‖crossingCoordinates v (r - u, s)‖⁻¹ := by
  have heq : crossingCoordinates v (r - u, s) =
      ((r - u : ℝ) : ℂ) + Complex.I * ((s - v : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [crossingCoordinates_apply, Complex.mul_re, Complex.mul_im]
  have hrad : 0 < ‖crossingCoordinates v (r - u, s)‖ :=
    norm_pos_iff.mpr (crossingCoordinates_ne_zero hp)
  have hshear := norm_vertical_graph_shear_le (s := s) hC hLip
  rw [← heq] at hshear
  have hden : 0 < ‖((u : ℂ) + Complex.I * (s : ℂ)) - ((r : ℂ) + Complex.I * (H r : ℂ))‖ := by
    nlinarith [norm_nonneg (((u : ℂ) + Complex.I * (s : ℂ)) - ((r : ℂ) + Complex.I * (H r : ℂ)))]
  have hh : 1 / ‖((u : ℂ) + Complex.I * (s : ℂ)) - ((r : ℂ) + Complex.I * (H r : ℂ))‖ ≤
      (1 + C) / ‖crossingCoordinates v (r - u, s)‖ :=
    (div_le_div_iff₀ hden hrad).mpr (by simpa using hshear)
  simpa only [one_div, div_eq_mul_inv, one_mul] using hh

/-- Pointwise domination on the local graph, except for the two
Lebesgue-null saddle points. Both signs of the vertical line are covered
by the same whole-plane Gaussian majorant. -/
theorem dense_graph_gaussian_le_majorant {H : ℝ → ℝ} {u v C c : ℝ}
    (hC : 0 ≤ C) (hc : 0 ≤ c) (hv : 0 ≤ v) {p : ℝ × ℝ}
    (hLip : |H p.1 - v| ≤ C * |p.1 - u|)
    (hp : (p.1 - u, p.2) ≠ (0, v) ∧ (p.1 - u, p.2) ≠ (0, -v)) :
    Real.exp (-c * ((p.1 - u) ^ 2 + (|p.2| - v) ^ 2)) *
      ‖((u : ℂ) + Complex.I * (p.2 : ℂ)) - ((p.1 : ℂ) + Complex.I * (H p.1 : ℂ))‖⁻¹ ≤
        denseGraphGaussianMajorant c u v C p := by
  calc
    _ ≤ Real.exp (-c * ((p.1 - u) ^ 2 + (|p.2| - v) ^ 2)) *
        ((1 + C) * ‖crossingCoordinates v (p.1 - u, p.2)‖⁻¹) :=
      mul_le_mul_of_nonneg_left (norm_vertical_graph_inv_le hC hLip hp.1) (Real.exp_nonneg _)
    _ = (1 + C) * (Real.exp (-c * ((p.1 - u) ^ 2 + (|p.2| - v) ^ 2)) *
        ‖crossingCoordinates v (p.1 - u, p.2)‖⁻¹) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (saddle_crossing_gaussian_le_pair hc hv (abs_of_nonneg hv) hp) (by linarith)

/-- Uniform absolute integrability and a polar norm bound for a local
finite-interval graph integral. The numerator hypothesis is the explicit
Gaussian phase bound (5.36), with the literal complex denominator. -/
theorem integrableOn_and_norm_integral_le_dense_graph_bound
    {H : ℝ → ℝ} {f : ℝ × ℝ → ℂ} {a b u v C c M : ℝ}
    (hc : 0 < c) (hv : 0 ≤ v) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hLip : ∀ r ∈ Icc a b, |H r - v| ≤ C * |r - u|)
    (hf : AEStronglyMeasurable f (volume.restrict (Icc a b ×ˢ (univ : Set ℝ))))
    (hbound : ∀ᵐ p : ℝ × ℝ ∂volume.restrict (Icc a b ×ˢ (univ : Set ℝ)),
      ‖f p‖ ≤ M * (Real.exp (-c * ((p.1 - u) ^ 2 + (|p.2| - v) ^ 2)) *
        ‖((u : ℂ) + Complex.I * (p.2 : ℂ)) - ((p.1 : ℂ) + Complex.I * (H p.1 : ℂ))‖⁻¹)) :
    IntegrableOn f (Icc a b ×ˢ (univ : Set ℝ)) ∧
      ‖∫ p in Icc a b ×ˢ (univ : Set ℝ), f p‖ ≤
        M * (1 + C) * (2 * Real.pi * Real.sqrt (Real.pi / c)) := by
  let S := Icc a b ×ˢ (univ : Set ℝ)
  have hG := (integrable_denseGraphGaussianMajorant hc u v C).const_mul M
  have hAE : ∀ᵐ p : ℝ × ℝ, (p.1 - u, p.2) ≠ (0, v) ∧ (p.1 - u, p.2) ≠ (0, -v) := by
    filter_upwards [Measure.ae_ne volume ((u, v) : ℝ × ℝ),
      Measure.ae_ne volume ((u, -v) : ℝ × ℝ)] with p hp hm
    have hh (w : ℝ) (hw : p ≠ (u, w)) : (p.1 - u, p.2) ≠ (0, w) := by
      intro he
      apply hw
      have hre : p.1 - u = 0 := congrArg Prod.fst he
      have him : p.2 = w := congrArg Prod.snd he
      exact Prod.ext (sub_eq_zero.mp hre) him
    exact ⟨hh v hp, hh (-v) hm⟩
  have hb : ∀ᵐ p ∂volume.restrict S, ‖f p‖ ≤ M * denseGraphGaussianMajorant c u v C p := by
    filter_upwards [hbound, ae_restrict_of_ae hAE,
      ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)] with p hp haway hmem
    exact hp.trans (mul_le_mul_of_nonneg_left
      (dense_graph_gaussian_le_majorant hC hc.le hv (hLip p.1 hmem.1) haway) hM)
  have hi : IntegrableOn f S := hG.integrableOn.mono' hf hb
  refine ⟨hi, ?_⟩
  calc
    _ ≤ ∫ p in S, ‖f p‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ p in S, M * denseGraphGaussianMajorant c u v C p :=
      integral_mono_ae hi.norm hG.integrableOn hb
    _ ≤ ∫ p, M * denseGraphGaussianMajorant c u v C p := setIntegral_le_integral hG
      (Eventually.of_forall (fun p => mul_nonneg hM (denseGraphGaussianMajorant_nonneg hC c u v p)))
    _ = _ := by rw [integral_const_mul, integral_denseGraphGaussianMajorant hc]; ring

/-- Absolute joint integrability justifies the literal iterated local
contour integral, with no exceptional slice convention needed in the result. -/
theorem denseGraph_integral_eq_iterated {f : ℝ × ℝ → ℂ} {a b : ℝ}
    (hf : IntegrableOn f (Icc a b ×ˢ (univ : Set ℝ))) :
    (∫ p in Icc a b ×ˢ (univ : Set ℝ), f p) = ∫ r in Icc a b, ∫ s : ℝ, f (r, s) := by
  have he : (volume : Measure (ℝ × ℝ)).restrict (Icc a b ×ˢ (univ : Set ℝ)) =
      (volume.restrict (Icc a b)).prod volume := by
    rw [Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict, Measure.restrict_univ]
  change Integrable f _ at hf
  rw [he] at hf ⊢
  exact integral_prod _ hf

/-- Almost every inner vertical integral is absolutely integrable. -/
theorem denseGraph_ae_integrable_inner {f : ℝ × ℝ → ℂ} {a b : ℝ}
    (hf : IntegrableOn f (Icc a b ×ˢ (univ : Set ℝ))) :
    ∀ᵐ r : ℝ ∂volume.restrict (Icc a b), Integrable (fun s : ℝ => f (r, s)) := by
  have he : (volume : Measure (ℝ × ℝ)).restrict (Icc a b ×ˢ (univ : Set ℝ)) =
      (volume.restrict (Icc a b)).prod volume := by
    rw [Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict, Measure.restrict_univ]
  change Integrable f _ at hf
  rw [he] at hf
  exact hf.prod_right_ae

/-- The stronger `L¹` form of the local graph bound, useful for bounded
tangent factors and for removing short crossing arcs. -/
theorem integral_norm_le_dense_graph_bound
    {H : ℝ → ℝ} {f : ℝ × ℝ → ℂ} {a b u v C c M : ℝ}
    (hc : 0 < c) (hv : 0 ≤ v) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hLip : ∀ r ∈ Icc a b, |H r - v| ≤ C * |r - u|)
    (hf : AEStronglyMeasurable f (volume.restrict (Icc a b ×ˢ (univ : Set ℝ))))
    (hbound : ∀ᵐ p : ℝ × ℝ ∂volume.restrict (Icc a b ×ˢ (univ : Set ℝ)),
      ‖f p‖ ≤ M * (Real.exp (-c * ((p.1 - u) ^ 2 + (|p.2| - v) ^ 2)) *
        ‖((u : ℂ) + Complex.I * (p.2 : ℂ)) - ((p.1 : ℂ) + Complex.I * (H p.1 : ℂ))‖⁻¹)) :
    (∫ p in Icc a b ×ˢ (univ : Set ℝ), ‖f p‖) ≤
      M * (1 + C) * (2 * Real.pi * Real.sqrt (Real.pi / c)) := by
  have hg : AEStronglyMeasurable (fun p => (‖f p‖ : ℂ))
      (volume.restrict (Icc a b ×ˢ (univ : Set ℝ))) :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable hf.norm
  have hb : ∀ᵐ p : ℝ × ℝ ∂volume.restrict (Icc a b ×ˢ (univ : Set ℝ)),
      ‖(‖f p‖ : ℂ)‖ ≤ M * (Real.exp (-c * ((p.1 - u) ^ 2 + (|p.2| - v) ^ 2)) *
        ‖((u : ℂ) + Complex.I * (p.2 : ℂ)) - ((p.1 : ℂ) + Complex.I * (H p.1 : ℂ))‖⁻¹) := by
    simpa only [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)] using hbound
  have hh := (integrableOn_and_norm_integral_le_dense_graph_bound hc hv hC hM hLip hg hb).2
  rw [integral_complex_ofReal, Complex.norm_real, Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))] at hh
  exact hh

end InfiniteDyson
