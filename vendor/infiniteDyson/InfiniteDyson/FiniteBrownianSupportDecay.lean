module

public import InfiniteDyson.BrownianPrefixExponential
public import Mathlib.Probability.Independence.Integration

/-! The compact-support factor in Assiotis–Li, arXiv:2609.26386v1,
Lemma 4.7, (4.16). The two observation times of a single coordinate are
not assumed independent. Independence is used only between distinct paths.
The harmless enlarged horizon `T + 1` includes zero horizons and zero times. -/

@[expose] public section

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal Topology BigOperators Classical

namespace InfiniteDyson

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- A particle starting at `x` meets `K` at either of the two observation times. -/
def brownianEndpointHit (K : Set ℝ) (x : ℝ) (B : Time → Ω → ℝ)
    (s t : Time) : Set Ω := {ω | x + B s ω ∈ K ∨ x + B t ω ∈ K}

def brownianEndpointHitIndicator (K : Set ℝ) (x : ℝ) (B : Time → Ω → ℝ)
    (s t : Time) : Ω → ℝ := (brownianEndpointHit K x B s t).indicator (fun _ => 1)

omit m in
theorem brownianEndpointHitIndicator_nonneg (K : Set ℝ) (x : ℝ)
    (B : Time → Ω → ℝ) (s t : Time) (ω : Ω) :
    0 ≤ brownianEndpointHitIndicator K x B s t ω := by
  simp only [brownianEndpointHitIndicator, Set.indicator_apply]
  split_ifs <;> norm_num

omit m in
theorem brownianEndpointHitIndicator_le_one (K : Set ℝ) (x : ℝ)
    (B : Time → Ω → ℝ) (s t : Time) (ω : Ω) :
    brownianEndpointHitIndicator K x B s t ω ≤ 1 := by
  simp only [brownianEndpointHitIndicator, Set.indicator_apply]
  split_ifs <;> norm_num

omit [IsProbabilityMeasure P] in
theorem BrownianFamily.measurableSet_endpointHit
    {F : Filtration Time m} {B : Particles Ω} (hB : BrownianFamily P F B)
    (i : ℤ) {K : Set ℝ} (hK : MeasurableSet K) (x : ℝ) (s t : Time) :
    MeasurableSet (brownianEndpointHit K x (B i) s t) := by
  exact (hK.preimage (((hB.stronglyAdapted i s).measurable.mono (F.le s)
    le_rfl).const_add x)).union
    (hK.preimage (((hB.stronglyAdapted i t).measurable.mono (F.le t)
      le_rfl).const_add x))

/-- A uniform scalar support-hit bound, with constants also valid at `s = 0`,
`t = 0`, and `T = 0`. -/
theorem BrownianFamily.endpointHit_probability_le
    {F : Filtration Time m} {B : Particles Ω} (hB : BrownianFamily P F B)
    (i : ℤ) {K : Set ℝ} {R : ℝ} (hR : 0 ≤ R) (hKR : K ⊆ Icc (-R) R)
    (x : ℝ) {s t T : Time} (hs : s ≤ T) (ht : t ≤ T) :
    P.real (brownianEndpointHit K x (B i) s t) ≤
      (2 * Real.exp (R ^ 2 / (2 * ((T : ℝ) + 1)))) *
        Real.exp (-x ^ 2 / (8 * ((T : ℝ) + 1))) := by
  let H : Time := T + 1
  have hH : 0 < (H : ℝ) := by dsimp [H]; positivity
  have hHcoe : (H : ℝ) = (T : ℝ) + 1 := rfl
  have hTH : T ≤ H := by dsimp [H]; simp
  have hCs : 1 ≤ Real.exp (R ^ 2 / (2 * (H : ℝ))) :=
    Real.one_le_exp (by positivity)
  by_cases hfar : 2 * R < |x|
  · have hh : ∀ᵐ ω ∂P, ω ∈ brownianEndpointHit K x (B i) s t →
        |x| / 2 ≤ compactPrefixAbs (fun u => B i u ω) H := by
      filter_upwards [(hB.1 i).1.cont] with ω hc
      intro hhit
      have hbound (u : Time) (hu : u ≤ T) (hmem : x + B i u ω ∈ K) :
          |x| / 2 ≤ compactPrefixAbs (fun v => B i v ω) H := by
        have hk := hKR hmem
        have hab : |x + B i u ω| ≤ R := abs_le.mpr hk
        have htri : |x| ≤ R + |B i u ω| := by
          calc
            |x| = |(x + B i u ω) - B i u ω| := by congr 1; ring
            _ ≤ |x + B i u ω| + |B i u ω| := abs_sub _ _
            _ ≤ R + |B i u ω| := by gcongr
        exact (by linarith : |x| / 2 ≤ |B i u ω|).trans
          (le_compactPrefixAbs hc (hu.trans hTH))
      exact hhit.elim (hbound s hs) (hbound t ht)
    have hp : P.real (brownianEndpointHit K x (B i) s t) ≤
        P.real {ω | |x| / 2 ≤ compactPrefixAbs (fun u => B i u ω) H} :=
      ENNReal.toReal_mono (by finiteness) (measure_mono_ae hh)
    have htail := hB.compactPrefixAbs_probability_le i H
      (show 0 ≤ |x| / 2 by positivity) (|x| / (2 * (H : ℝ)))
    have he : -(|x| / (2 * (H : ℝ))) * (|x| / 2) +
        (|x| / (2 * (H : ℝ))) ^ 2 * (H : ℝ) / 2 =
          -x ^ 2 / (8 * (H : ℝ)) := by
      rw [← sq_abs x]
      field_simp
      ring
    rw [he] at htail
    rw [← hHcoe]
    exact (hp.trans htail).trans (by
      nlinarith [Real.exp_pos (-x ^ 2 / (8 * (H : ℝ)))])
  · have hxsq : x ^ 2 ≤ 4 * R ^ 2 := by
      have hx := le_of_not_gt hfar
      nlinarith [abs_nonneg x, sq_abs x]
    have he : 0 ≤ R ^ 2 / (2 * (H : ℝ)) - x ^ 2 / (8 * (H : ℝ)) := by
      apply sub_nonneg.mpr
      apply (div_le_div_iff₀ (by positivity : 0 < 8 * (H : ℝ))
        (by positivity : 0 < 2 * (H : ℝ))).mpr
      nlinarith
    have hprod : 1 ≤ Real.exp (R ^ 2 / (2 * (H : ℝ))) *
        Real.exp (-x ^ 2 / (8 * (H : ℝ))) := by
      rw [← Real.exp_add]
      convert Real.one_le_exp he using 1
      congr 1
      ring
    rw [← hHcoe]
    exact measureReal_le_one.trans (by
      nlinarith [Real.exp_pos (R ^ 2 / (2 * (H : ℝ))),
        Real.exp_pos (-x ^ 2 / (8 * (H : ℝ)))])

omit [IsProbabilityMeasure P] in
/-- Distinct coordinate paths give the product of support-hit probabilities.
The observation times within each coordinate can coincide. -/
theorem BrownianFamily.integral_prod_endpointHitIndicator
    {F : Filtration Time m} {B : Particles Ω} (hB : BrownianFamily P F B)
    {n : ℕ} (ℓ : Fin n → ℤ) (hℓ : Injective ℓ) {K : Set ℝ}
    (hK : MeasurableSet K) (x : Fin n → ℝ) (s t : Time) :
    (∫ ω, ∏ j, brownianEndpointHitIndicator K (x j) (B (ℓ j)) s t ω ∂P) =
      ∏ j, P.real (brownianEndpointHit K (x j) (B (ℓ j)) s t) := by
  let ψ : Fin n → (Time → ℝ) → ℝ := fun j =>
    ({f | x j + f s ∈ K ∨ x j + f t ∈ K}).indicator (fun _ => 1)
  have hψ : ∀ j, Measurable (ψ j) := by
    intro j
    exact measurable_const.indicator
      ((hK.preimage (show Measurable (fun f : Time → ℝ => x j + f s) by fun_prop)).union
        (hK.preimage (show Measurable (fun f : Time → ℝ => x j + f t) by fun_prop)))
  have hind : iIndepFun
      (fun j ω => brownianEndpointHitIndicator K (x j) (B (ℓ j)) s t ω) P := by
    convert (hB.2.1.precomp hℓ).comp ψ hψ using 1
    funext j ω
    simp only [brownianEndpointHitIndicator, brownianEndpointHit, ψ,
      Function.comp_apply, Set.indicator_apply, mem_ofPred_eq]
  have hm (j : Fin n) : AEStronglyMeasurable
      (brownianEndpointHitIndicator K (x j) (B (ℓ j)) s t) P := by
    have hh : Measurable (brownianEndpointHitIndicator K (x j) (B (ℓ j)) s t) :=
      measurable_const.indicator (hB.measurableSet_endpointHit (ℓ j) hK (x j) s t)
    exact hh.aestronglyMeasurable
  rw [hind.integral_fun_prod_eq_prod_integral hm]
  apply Finset.prod_congr rfl
  intro j _
  exact integral_indicator_one (hB.measurableSet_endpointHit (ℓ j) hK (x j) s t)

/-- The product of support-hit indicators is an honest integrable random variable. -/
theorem BrownianFamily.integrable_prod_endpointHitIndicator
    {F : Filtration Time m} {B : Particles Ω} (hB : BrownianFamily P F B)
    {n : ℕ} (ℓ : Fin n → ℤ) {K : Set ℝ}
    (hK : MeasurableSet K) (x : Fin n → ℝ) (s t : Time) :
    Integrable (fun ω => ∏ j, brownianEndpointHitIndicator K (x j) (B (ℓ j)) s t ω) P := by
  have hm : Measurable
      (fun ω => ∏ j, brownianEndpointHitIndicator K (x j) (B (ℓ j)) s t ω) := by
    exact Finset.measurable_prod _ (fun j _ => measurable_const.indicator
      (hB.measurableSet_endpointHit (ℓ j) hK (x j) s t))
  apply (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable
  filter_upwards [] with ω
  rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg
    (fun j _ => brownianEndpointHitIndicator_nonneg K (x j) (B (ℓ j)) s t ω))]
  exact Finset.prod_le_one₀ (fun j _ => brownianEndpointHitIndicator_nonneg K (x j) (B (ℓ j)) s t ω)
    (fun j _ => brownianEndpointHitIndicator_le_one K (x j) (B (ℓ j)) s t ω)

/-- The unrooted middle factor in (4.16), with explicit constants uniform
in the initial locations and in both observation times. -/
theorem BrownianFamily.integral_prod_endpointHitIndicator_le
    {F : Filtration Time m} {B : Particles Ω} (hB : BrownianFamily P F B)
    {n : ℕ} (ℓ : Fin n → ℤ) (hℓ : Injective ℓ) {K : Set ℝ}
    (hK : MeasurableSet K) {R : ℝ} (hR : 0 ≤ R) (hKR : K ⊆ Icc (-R) R)
    (x : Fin n → ℝ) {s t T : Time} (hs : s ≤ T) (ht : t ≤ T) :
    (∫ ω, ∏ j, brownianEndpointHitIndicator K (x j) (B (ℓ j)) s t ω ∂P) ≤
      (2 * Real.exp (R ^ 2 / (2 * ((T : ℝ) + 1)))) ^ n *
        Real.exp (-(∑ j, x j ^ 2) / (8 * ((T : ℝ) + 1))) := by
  rw [hB.integral_prod_endpointHitIndicator ℓ hℓ hK x s t]
  calc
    _ ≤ ∏ j, ((2 * Real.exp (R ^ 2 / (2 * ((T : ℝ) + 1)))) *
        Real.exp (-x j ^ 2 / (8 * ((T : ℝ) + 1)))) := by
      exact Finset.prod_le_prod₀ (fun _ _ => measureReal_nonneg)
        (fun j _ => hB.endpointHit_probability_le (ℓ j) hR hKR (x j) hs ht)
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← Real.exp_sum]
      congr 2
      rw [← Finset.sum_div, Finset.sum_neg_distrib]

/-- The exact fourth-root support factor used by Hölder in Lemma 4.7,
(4.16). Its Gaussian rate depends only on the horizon, and its prefactor
only on the number of distinct active coordinates, horizon and support radius. -/
theorem BrownianFamily.rpow_integral_prod_endpointHitIndicator_le
    {F : Filtration Time m} {B : Particles Ω} (hB : BrownianFamily P F B)
    {n : ℕ} (ℓ : Fin n → ℤ) (hℓ : Injective ℓ) {K : Set ℝ}
    (hK : MeasurableSet K) {R : ℝ} (hR : 0 ≤ R) (hKR : K ⊆ Icc (-R) R)
    (x : Fin n → ℝ) {s t T : Time} (hs : s ≤ T) (ht : t ≤ T) :
    (∫ ω, ∏ j, brownianEndpointHitIndicator K (x j) (B (ℓ j)) s t ω ∂P) ^
        (1 / 4 : ℝ) ≤
      ((2 * Real.exp (R ^ 2 / (2 * ((T : ℝ) + 1)))) ^ n) ^ (1 / 4 : ℝ) *
        Real.exp (-(∑ j, x j ^ 2) / (32 * ((T : ℝ) + 1))) := by
  have hn : 0 ≤ ∫ ω, ∏ j, brownianEndpointHitIndicator K (x j) (B (ℓ j)) s t ω ∂P :=
    integral_nonneg (fun ω => Finset.prod_nonneg
      (fun j _ => brownianEndpointHitIndicator_nonneg K (x j) (B (ℓ j)) s t ω))
  have hh := Real.rpow_le_rpow hn
    (hB.integral_prod_endpointHitIndicator_le ℓ hℓ hK hR hKR x hs ht)
    (by norm_num : 0 ≤ (1 / 4 : ℝ))
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.exp_mul] at hh
  convert hh using 1
  congr 2
  field_simp
  ring

/-- Source-facing uniform quantifiers for the compact-support factor.
The constants are chosen before the roots, active labels and observation times. -/
theorem BrownianFamily.exists_endpointHit_decay_constants
    {F : Filtration Time m} {B : Particles Ω} (hB : BrownianFamily P F B)
    (n : ℕ) (T : Time) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C > 0, ∃ c > 0, ∀ (K : Set ℝ), MeasurableSet K → K ⊆ Icc (-R) R →
      ∀ (ℓ : Fin n → ℤ), Injective ℓ → ∀ (x : Fin n → ℝ) (s t : Time),
        s ≤ T → t ≤ T →
        (∫ ω, ∏ j, brownianEndpointHitIndicator K (x j) (B (ℓ j)) s t ω ∂P) ^
            (1 / 4 : ℝ) ≤ C * Real.exp (-c * ∑ j, x j ^ 2) := by
  refine ⟨((2 * Real.exp (R ^ 2 / (2 * ((T : ℝ) + 1)))) ^ n) ^ (1 / 4 : ℝ),
    by positivity, 1 / (32 * ((T : ℝ) + 1)), by positivity, ?_⟩
  intro K hK hKR ℓ hℓ x s t hs ht
  convert hB.rpow_integral_prod_endpointHitIndicator_le ℓ hℓ hK hR hKR x hs ht using 1
  congr 2
  ring

end InfiniteDyson
