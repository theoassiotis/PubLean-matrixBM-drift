module

public import InfiniteDyson.TsaiAdditivePicard
public import InfiniteDyson.BesselNormalizedDriver

/-! Actual adapted cutoff equation of Tsai, arXiv:1405.6692v3, Lemma 3.3.
The reciprocal is regularized below the separation threshold. -/

@[expose] public section

open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

namespace InfiniteDyson

noncomputable section

private theorem lipschitzWith_cutoffReciprocal {δ : ℝ} (hδ : 0 < δ) :
    LipschitzWith ⟨(δ ^ 2)⁻¹, by positivity⟩ (fun x : ℝ => (max δ x)⁻¹) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  let a := max δ x
  let b := max δ y
  have ha : 0 < a := hδ.trans_le (le_max_left _ _)
  have hb : 0 < b := hδ.trans_le (le_max_left _ _)
  change dist a⁻¹ b⁻¹ ≤ (δ ^ 2)⁻¹ * dist x y
  rw [Real.dist_eq, Real.dist_eq]
  have he : a⁻¹ - b⁻¹ = (b - a) / (a * b) := by field_simp
  have hab : δ ^ 2 ≤ a * b := by
    simpa only [pow_two] using mul_le_mul (le_max_left δ x) (le_max_left δ y) hδ.le ha.le
  have hL : |b - a| ≤ |x - y| := by
    rw [abs_sub_comm b a]
    simpa [a,b,max_comm δ] using abs_max_sub_max_le_abs x y δ
  rw [he, abs_div, abs_of_pos (mul_pos ha hb)]
  calc
    |b-a|/(a*b) ≤ |x-y|/(a*b) := div_le_div_of_nonneg_right hL (mul_nonneg ha.le hb.le)
    _ ≤ |x-y|/(δ^2) := div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos hδ) hab
    _ = (δ^2)⁻¹ * |x-y| := by ring

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration Time m} {B : Particles Ω}

/-- Cutoff scalar gap equation with a random adapted, locally uniformly
Lipschitz compression. The solution is built on the supplied Brownian space. -/
theorem exists_tsai_forcedGap_cutoff (hB : BrownianFamily P F B) (i : ℤ)
    (β a δ : ℝ) (hδ : 0 < δ) (C : Ω → Time × ℝ → ℝ)
    (hCa : ∀ Y : Time → Ω → ℝ, StronglyAdapted F Y →
      StronglyAdapted F (fun t ω => C ω (t, Y t ω)))
    (hCc : ∀ᵐ ω ∂P, Continuous (C ω))
    (hL : ∀ᵐ ω ∂P, ∀ T : Time, ∃ L : ℝ≥0, ∀ t ≤ T,
      LipschitzWith L (fun x => C ω (t,x))) :
    ∃ Y : Time → Ω → ℝ, StronglyAdapted F Y ∧
      ∀ᵐ ω ∂P, Continuous (fun t => Y t ω) ∧ ∀ t,
        Y t ω = a + (B (i+1) t ω - B i t ω) +
          β * ∫ r in (0 : ℝ)..(t : ℝ), (max δ (Y r.toNNReal ω))⁻¹ - C ω (r.toNNReal,Y r.toNNReal ω) := by
  let D : Ω → Time × ℝ → ℝ := fun ω p => β * ((max δ p.2)⁻¹ - C ω p)
  let W : Time → Ω → ℝ := fun t ω => a + (B (i+1) t ω - B i t ω)
  have hW : StronglyAdapted F W := fun t =>
    stronglyMeasurable_const.add ((hB.stronglyAdapted (i+1) t).sub (hB.stronglyAdapted i t))
  have hWc : ∀ᵐ ω ∂P, Continuous (fun t => W t ω) := by
    filter_upwards [(hB.1 (i+1)).1.cont,(hB.1 i).1.cont] with ω h₁ h₂
    exact continuous_const.add (h₁.sub h₂)
  have hc := lipschitzWith_cutoffReciprocal hδ
  have hDa (Y : Time → Ω → ℝ) (hYa : StronglyAdapted F Y) :
      StronglyAdapted F (fun t ω => D ω (t, Y t ω)) := fun t =>
    stronglyMeasurable_const.mul ((hc.continuous.comp_stronglyMeasurable (hYa t)).sub (hCa Y hYa t))
  have hDc : ∀ᵐ ω ∂P, Continuous (D ω) := by
    filter_upwards [hCc] with ω h
    exact ((hc.continuous.comp continuous_snd).sub h).const_mul _
  have hDL : ∀ᵐ ω ∂P, ∀ T : Time, ∃ L : ℝ≥0, ∀ t ≤ T,
      LipschitzWith L (fun x => D ω (t,x)) := by
    filter_upwards [hL] with ω h
    intro T
    obtain ⟨L, hLT⟩ := h T
    refine ⟨‖β‖₊ * (⟨(δ^2)⁻¹, by positivity⟩ + L), fun t ht => ?_⟩
    have hsub := hc.sub (hLT t ht)
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have hh := hsub.dist_le_mul x y
    simp only [Real.dist_eq] at hh ⊢
    unfold D
    rw [← mul_sub, abs_mul, NNReal.coe_mul, coe_nnnorm, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left hh (abs_nonneg _)
  obtain ⟨Y,hYa,hY⟩ := exists_additive_integral_of_locally_uniform_lipschitz
    F W hW hWc D hDa hDc hDL
  refine ⟨Y,hYa,hY.mono (fun ω h => ⟨h.1, fun t => ?_⟩)⟩
  simpa only [D, W, intervalIntegral.integral_const_mul] using h.2 t

end
end InfiniteDyson
