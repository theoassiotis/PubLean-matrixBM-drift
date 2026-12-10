module
public import MatrixBMDrift.AppendixAGlobalArbitraryUniquenessSquare

/-! # Actual stopped uniqueness for different compact coefficient extensions -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators
open LaguerreGeneral.Internal
namespace MatrixBMDrift

/-- Two actual same-basis equations agree until a bounded closed exit whenever
both sets of coefficients agree there with one Lipschitz coefficient pair. -/
theorem appendix_localCanonical_stopped_uniqueness {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    (B : Fin n → Time → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration Time mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (b₁ σ₁ b₂ σ₂ b σ : Row n → Row n)
    (Cσ : ℝ≥0) (hσbound : ∀ x i, ‖σ x i‖ ≤ (Cσ:ℝ))
    (Lb Lσ : ℝ≥0) (hbL : ∀ i, LipschitzWith Lb (fun x => b x i))
    (hσL : ∀ i, LipschitzWith Lσ (fun x => σ x i))
    (ξ : Ω → Row n) (X Y : Time → Ω → Row n)
    (hX : IsAppendixLocalCanonicalSolution B hB ℱ hBa hind b₁ σ₁ ξ X)
    (hY : IsAppendixLocalCanonicalSolution B hB ℱ hBa hind b₂ σ₂ ξ Y)
    (f : Time → Ω → ℝ) (hfa : StronglyAdapted ℱ f)
    (hfc : ∀ᵐ ω ∂P, Continuous (fun t => f t ω)) (T : Time) (C : ℝ≥0)
    (hbound : ∀ᵐ ω ∂P, ∀ s ≤ boundedClosedExitTime f T ω, ∀ i,
      ‖X s ω i‖ ≤ (C:ℝ) ∧ ‖Y s ω i‖ ≤ (C:ℝ))
    (hcoeff : ∀ᵐ ω ∂P, ∀ s ≤ boundedClosedExitTime f T ω,
      b₁ (X s ω) = b (X s ω) ∧ b₂ (Y s ω) = b (Y s ω) ∧
      σ₁ (X s ω) = σ (X s ω) ∧ σ₂ (Y s ω) = σ (Y s ω)) :
    ∀ᵐ ω ∂P, ∀ s ≤ boundedClosedExitTime f T ω, X s ω = Y s ω := by
  let q := boundedClosedExitTime f T
  let L := 1+(n:ℝ)*((Lb:ℝ)^2+(Lσ:ℝ)^2)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  let k : ℕ := ⌈(Cσ:ℝ)⌉₊
  have hi (i : Fin n) := appendixLocalCanonicalDifferenceSquareIto hX hY i k (2*C)
  choose M hMm hMc hM0 hIto using hi
  apply appendixStoppedSquare_pathwise_equal ℱ f hfa hfc X Y hX.adapted hY.adapted hX.continuous hY.continuous T C
    hbound M hMm hMc (fun i => hM0 i 0) L hL
  have hIall := ae_all_iff.mpr hIto
  filter_upwards [hIall,hbound,hcoeff,hX.continuous,hY.continuous,
    ae_all_iff.mpr hX.drift_continuous,ae_all_iff.mpr hY.drift_continuous,
    ae_all_iff.mpr hX.diffusion_continuous,ae_all_iff.mpr hY.diffusion_continuous]
    with ω hI hb hc hx hy hbx hby hsx hsy t ht
  let τ := min t (q ω)
  let U := fun r : ℝ => appendixSquareDistance (X (min r.toNNReal (q ω)) ω)
    (Y (min r.toNNReal (q ω)) ω)
  let G := fun r : ℝ => ∑ i, (2*(X r.toNNReal ω i-Y r.toNNReal ω i)*
    (b₁ (X r.toNNReal ω) i-b₂ (Y r.toNNReal ω) i)+
    (σ₁ (X r.toNNReal ω) i-σ₂ (Y r.toNNReal ω) i)^2)
  have hτq : τ ≤ q ω := min_le_right _ _
  have hτt : τ ≤ t := min_le_left _ _
  have hR (s : Time) (hs : s ≤ τ) (i : Fin n) : ‖X s ω i-Y s ω i‖ ≤ ((2*C:ℝ≥0):ℝ) :=
    (norm_sub_le _ _).trans (by have h := hb s (hs.trans hτq) i; norm_num only [NNReal.coe_mul,NNReal.coe_ofNat]; linarith only [h.1,h.2])
  have hσ (s : Time) (hs : s ≤ τ) (i : Fin n) :
      ‖σ₁ (X s ω) i‖ ≤ (k:ℝ) ∧ ‖σ₂ (Y s ω) i‖ ≤ (k:ℝ) := by
    have he := hc s (hs.trans hτq)
    rw [he.2.2.1,he.2.2.2]
    exact ⟨(hσbound _ i).trans (Nat.le_ceil _),(hσbound _ i).trans (Nat.le_ceil _)⟩
  have hident (i : Fin n) := hI i τ (fun s hs => hR s hs i) (fun s hs => hσ s hs i)
  have hxr : Continuous (fun r : ℝ => X r.toNNReal ω) := hx.comp continuous_real_toNNReal
  have hyr : Continuous (fun r : ℝ => Y r.toNNReal ω) := hy.comp continuous_real_toNNReal
  have hGc : Continuous G := by
    apply continuous_finsetSum
    intro i _
    exact ((continuous_const.mul (((continuous_apply i).comp hxr).sub ((continuous_apply i).comp hyr))).mul
      (((hbx i).sub (hby i)).comp continuous_real_toNNReal)).add
      ((((hsx i).sub (hsy i)).comp continuous_real_toNNReal).pow 2)
  have hUc : Continuous U := by
    apply continuous_finsetSum
    intro i _
    exact (((((continuous_apply i).comp hx).sub ((continuous_apply i).comp hy)).comp
      (continuous_real_toNNReal.min continuous_const)).pow 2)
  have hGi : IntegrableOn G (Ioc (0:ℝ) (τ:ℝ)) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le τ.coe_nonneg).mp (hGc.intervalIntegrable _ _)
  have hUi (s : Time) : IntegrableOn U (Ioc (0:ℝ) (s:ℝ)) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le s.coe_nonneg).mp (hUc.intervalIntegrable _ _)
  have hsum : appendixSquareDistance (X τ ω) (Y τ ω) = (∑ i, M i τ ω)+
      ∫ r in Ioc (0:ℝ) (τ:ℝ), G r := by
    rw [appendixSquareDistance]
    simp_rw [hident]
    rw [Finset.sum_add_distrib]
    congr 1
    rw [integral_finsetSum]
    intro i _
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le τ.coe_nonneg).mp
    apply Continuous.intervalIntegrable
    exact ((((continuous_const.mul (((continuous_apply i).comp hxr).sub ((continuous_apply i).comp hyr))).mul
      (((hbx i).sub (hby i)).comp continuous_real_toNNReal)).add
      ((((hsx i).sub (hsy i)).comp continuous_real_toNNReal).pow 2)))
  have hle : (∫ r in Ioc (0:ℝ) (τ:ℝ), G r) ≤
      L*∫ r in Ioc (0:ℝ) (t:ℝ), U r := by
    calc
      _ ≤ ∫ r in Ioc (0:ℝ) (τ:ℝ), L*U r := by
        apply setIntegral_mono_on hGi ((hUi τ).const_mul L) measurableSet_Ioc
        intro r hr
        have hs : r.toNNReal ≤ τ := Real.toNNReal_le_iff_le_coe.mpr hr.2
        have he := hc r.toNNReal (hs.trans hτq)
        dsimp only [G,U]
        rw [min_eq_left (hs.trans hτq)]
        simp_rw [he.1,he.2.1,he.2.2.1,he.2.2.2]
        exact appendixSquare_generator_le b σ Lb Lσ hbL hσL _ _
      _ = L*∫ r in Ioc (0:ℝ) (τ:ℝ), U r := integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (setIntegral_mono_set (hUi t)
          (Eventually.of_forall (fun _ => appendixSquareDistance_nonneg _ _))
          (Eventually.of_forall (fun _ h => ⟨h.1,h.2.trans hτt⟩))) hL
  exact hsum.le.trans (add_le_add (le_refl _) hle)

end MatrixBMDrift
