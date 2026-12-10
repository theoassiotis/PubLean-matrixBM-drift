module
public import MatrixBMDrift.AppendixAGlobalStopped
public import LaguerreEvolution.Internal.SynchronousItoDifference
public import LaguerreEvolution.Internal.ScalarItoFormula
public import LaguerreEvolution.Internal.ClosedExitStoppedProcessControl

/-! # Stopped coupled-vector uniqueness on compact regular charts -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators
open LaguerreGeneral.Internal
namespace MatrixBMDrift

/-- A true continuous martingale supplies the exact squared-difference Itô
identity on every bounded difference prefix of two actual vector solutions. -/
theorem appendixDifferenceSquareIto {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    (B : Fin n → Time → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration Time mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (b₁ σ₁ b₂ σ₂ : Row n → Row n)
    (hb₁ : Continuous b₁) (hb₂ : Continuous b₂) (hσ₁ : Continuous σ₁) (hσ₂ : Continuous σ₂)
    (C₁ C₂ R : ℝ≥0) (hC₁ : ∀ x i, ‖σ₁ x i‖ ≤ (C₁ : ℝ))
    (hC₂ : ∀ x i, ‖σ₂ x i‖ ≤ (C₂ : ℝ))
    (ξ : Ω → Row n) (X Y : Time → Ω → Row n)
    (hX : IsAppendixDiagonalStrongSolution B hB ℱ hBa hind b₁ σ₁ ξ X)
    (hY : IsAppendixDiagonalStrongSolution B hB ℱ hBa hind b₂ σ₂ ξ Y) (i : Fin n) :
    ∃ I : Time → Ω → ℝ, StronglyAdapted ℱ I ∧ Martingale I ℱ P ∧
      (∀ᵐ ω ∂P, Continuous (fun t => I t ω)) ∧ (∀ T, ∫ ω, I T ω ∂P = 0) ∧
      ∀ᵐ ω ∂P, ∀ T, (∀ s ≤ T, ‖X s ω i-Y s ω i‖ ≤ (R : ℝ)) →
        (X T ω i-Y T ω i)^2 = I T ω +
          ∫ r in Ioc (0 : ℝ) (T : ℝ),
            2*(X r.toNNReal ω i-Y r.toNNReal ω i)*
              (b₁ (X r.toNNReal ω) i-b₂ (Y r.toNNReal ω) i) +
              (σ₁ (X r.toNNReal ω) i-σ₂ (Y r.toNNReal ω) i)^2 := by
  let Z := fun t ω => X t ω i-Y t ω i
  let A := fun t ω => b₁ (X t ω) i-b₂ (Y t ω) i
  let N := fun t ω => σ₁ (X t ω) i-σ₂ (Y t ω) i
  have hXa : StronglyAdapted ℱ (fun t ω => X t ω i) :=
    fun t => (continuous_apply i).comp_stronglyMeasurable (hX.1 t)
  have hYa : StronglyAdapted ℱ (fun t ω => Y t ω i) :=
    fun t => (continuous_apply i).comp_stronglyMeasurable (hY.1 t)
  have hXc := hX.2.1.mono (fun _ h => (continuous_apply i).comp h)
  have hYc := hY.2.1.mono (fun _ h => (continuous_apply i).comp h)
  have hZa : StronglyAdapted ℱ Z := fun t => (hXa t).sub (hYa t)
  have hZc : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω) := by
    filter_upwards [hXc,hYc] with ω hx hy
    exact hx.sub hy
  have ha₁ : ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable
      (fun r : ℝ => b₁ (X r.toNNReal ω) i) volume s t := by
    filter_upwards [hX.2.1] with ω hx s t
    exact (((continuous_apply i).comp (hb₁.comp hx)).comp continuous_real_toNNReal).intervalIntegrable s t
  have ha₂ : ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable
      (fun r : ℝ => b₂ (Y r.toNNReal ω) i) volume s t := by
    filter_upwards [hY.2.1] with ω hy s t
    exact (((continuous_apply i).comp (hb₂.comp hy)).comp continuous_real_toNNReal).intervalIntegrable s t
  have hAa : ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable (fun r : ℝ => A r.toNNReal ω) volume s t := by
    filter_upwards [ha₁,ha₂] with ω hx hy
    exact fun s t => (hx s t).sub (hy s t)
  have hAc : ∀ᵐ ω ∂P, Continuous (fun t => A t ω) := by
    filter_upwards [hX.2.1,hY.2.1] with ω hx hy
    exact ((continuous_apply i).comp (hb₁.comp hx)).sub ((continuous_apply i).comp (hb₂.comp hy))
  have hNa : StronglyAdapted ℱ N := fun t =>
    ((continuous_apply i).comp_stronglyMeasurable (hσ₁.comp_stronglyMeasurable (hX.1 t))).sub
      ((continuous_apply i).comp_stronglyMeasurable (hσ₂.comp_stronglyMeasurable (hY.1 t)))
  have hNc : ∀ᵐ ω ∂P, Continuous (fun t => N t ω) := by
    filter_upwards [hX.2.1,hY.2.1] with ω hx hy
    exact ((continuous_apply i).comp (hσ₁.comp hx)).sub ((continuous_apply i).comp (hσ₂.comp hy))
  have hNb : ∀ᵐ ω ∂P, ∀ t, ‖N t ω‖ ≤ ((C₁+C₂ : ℝ≥0) : ℝ) :=
    Eventually.of_forall fun ω t => (norm_sub_le _ _).trans (add_le_add (hC₁ _ i) (hC₂ _ i))
  have hZI := scalar_ito_representation_sub (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i)
    (fun t ω => X t ω i) (fun t ω => Y t ω i)
    (fun t ω => b₁ (X t ω) i) (fun t ω => b₂ (Y t ω) i)
    (fun t ω => σ₁ (X t ω) i) (fun t ω => σ₂ (Y t ω) i) ha₁ ha₂
    (hX.2.2.2.2 i) (hY.2.2.2.2 i)
  obtain ⟨g,hgc,hgs,⟨D₁,D₂,hD₁,hD₂⟩,hjets⟩ :=
    exists_C2_bounded_cutoff (fun z : ℝ => z^2) (by fun_prop) R
  obtain ⟨I,hIa,hIm,hIc,hI2,hIH,hIto⟩ := scalar_ito_C2_bounded_continuous
    (hB i) ℱ (hBa i) (hind i) Z A N hZa hZc hAa hNa hNc (C₁+C₂) hNb hZI
    g hgc D₁ D₂ (Eventually.of_forall (fun ω t => hD₁ (Z t ω)))
      (Eventually.of_forall (fun ω t => hD₂ (Z t ω)))
  have hmean (T : Time) : ∫ ω, I T ω ∂P = 0 := by
    obtain ⟨H,hH,hI⟩ := hIH 0
    have hzero := hI.trans (ito_terminal_cutoff_zero (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) _ H hH)
    have hm := hIm.setIntegral_eq (show (0 : Time) ≤ T from bot_le) (s := univ) MeasurableSet.univ
    simp only [setIntegral_univ] at hm
    exact hm.symm.trans
      ((integral_congr_ae hzero).trans (integral_zero Ω ℝ))
  refine ⟨I,hIa,hIm,hIc,hmean,?_⟩
  filter_upwards [hIto,hX.2.2.2.1,hY.2.2.2.1,hAc,hNc,hZc] with ω hito hx0 hy0 ha hn hz T hbound
  have hzero : Z 0 ω = 0 := by simp only [Z,hx0,hy0,sub_self]
  have hgt := (hjets (Z T ω) (hbound T le_rfl)).1
  have hg0 := (hjets (Z 0 ω) (hbound 0 bot_le)).1
  have hd : (∫ r in Ioc (0 : ℝ) (T : ℝ), deriv g (Z r.toNNReal ω)*A r.toNNReal ω) =
      ∫ r in Ioc (0 : ℝ) (T : ℝ), 2*Z r.toNNReal ω*A r.toNNReal ω := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    dsimp only
    rw [(hjets (Z r.toNNReal ω) (hbound _ (Real.toNNReal_le_iff_le_coe.mpr hr.2))).2.1]
    simp
  have hc : (∫ r in Ioc (0 : ℝ) (T : ℝ), iteratedDeriv 2 g (Z r.toNNReal ω)*N r.toNNReal ω^2) =
      ∫ r in Ioc (0 : ℝ) (T : ℝ), 2*N r.toNNReal ω^2 := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    dsimp only
    rw [(hjets (Z r.toNNReal ω) (hbound _ (Real.toNNReal_le_iff_le_coe.mpr hr.2))).2.2]
    simp [iteratedDeriv_pow]
  have he := hito T
  rw [hgt,hg0,hzero,zero_pow (by norm_num : 2 ≠ 0),sub_zero,hd,hc,integral_const_mul] at he
  have hfirst : IntegrableOn (fun r : ℝ => 2*Z r.toNNReal ω*A r.toNNReal ω) (Ioc 0 (T:ℝ)) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp
      (((((continuous_const (y := (2:ℝ))).mul hz).mul ha).comp continuous_real_toNNReal).intervalIntegrable 0 (T:ℝ))
  have hsecond : IntegrableOn (fun r : ℝ => N r.toNNReal ω^2) (Ioc 0 (T:ℝ)) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp
      (((hn.pow 2).comp continuous_real_toNNReal).intervalIntegrable 0 (T:ℝ))
  rw [integral_add hfirst hsecond]
  dsimp only [Z,A,N] at he ⊢
  linarith only [he]

end MatrixBMDrift
