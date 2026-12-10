module
public import MatrixBMDrift.AppendixAGlobalArbitraryUniqueness

/-! # True square-test martingales for bounded-integrand process realizations -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators
open LaguerreGeneral.Internal
namespace MatrixBMDrift

/-- A true square-test martingale uses no moment assumption on either state.
The drift and diffusion may be arbitrary adapted process inputs; the two
actual canonical integral representations supply the complete stochastic input. -/
theorem appendixProcessDifferenceSquareIto {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : Time → Ω → ℝ}
    (hB : IsBrownianReal B P) (ℱ : Filtration Time mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P)
    (X Y AX AY KX KY : Time → Ω → ℝ)
    (hXa : StronglyAdapted ℱ X) (hYa : StronglyAdapted ℱ Y)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hAXc : ∀ᵐ ω ∂P, Continuous (fun t => AX t ω))
    (hAYc : ∀ᵐ ω ∂P, Continuous (fun t => AY t ω))
    (hKXa : StronglyAdapted ℱ KX) (hKYa : StronglyAdapted ℱ KY)
    (hKXc : ∀ᵐ ω ∂P, Continuous (fun t => KX t ω))
    (hKYc : ∀ᵐ ω ∂P, Continuous (fun t => KY t ω))
    (CX CY R : ℝ≥0)
    (hKXb : ∀ᵐ ω ∂P, ∀ t, ‖KX t ω‖ ≤ (CX:ℝ))
    (hKYb : ∀ᵐ ω ∂P, ∀ t, ‖KY t ω‖ ≤ (CY:ℝ))
    (hX0 : X 0 =ᵐ[P] Y 0)
    (hXI : ∀ T, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ×Ω→ℝ) =ᵐ[volume.prod P] horizonIntegrand KX T ∧
      (fun ω => X T ω-X 0 ω-∫ r in Ioc (0:ℝ) (T:ℝ), AX r.toNNReal ω) =ᵐ[P]
        itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind H)
    (hYI : ∀ T, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ×Ω→ℝ) =ᵐ[volume.prod P] horizonIntegrand KY T ∧
      (fun ω => Y T ω-Y 0 ω-∫ r in Ioc (0:ℝ) (T:ℝ), AY r.toNNReal ω) =ᵐ[P]
        itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind H) :
    ∃ M : Time → Ω → ℝ, Martingale M ℱ P ∧
      (∀ᵐ ω ∂P, Continuous (fun t => M t ω)) ∧ (∀ T, ∫ ω, M T ω ∂P = 0) ∧
      ∀ᵐ ω ∂P, ∀ T, (∀ s ≤ T, ‖X s ω-Y s ω‖ ≤ (R:ℝ)) →
        (X T ω-Y T ω)^2 = M T ω+
          ∫ r in Ioc (0:ℝ) (T:ℝ),
            2*(X r.toNNReal ω-Y r.toNNReal ω)*(AX r.toNNReal ω-AY r.toNNReal ω)+
              (KX r.toNNReal ω-KY r.toNNReal ω)^2 := by
  let Z := fun t ω => X t ω-Y t ω
  let A := fun t ω => AX t ω-AY t ω
  let N := fun t ω => KX t ω-KY t ω
  have hZa : StronglyAdapted ℱ Z := fun t => (hXa t).sub (hYa t)
  have hZc : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω) := by
    filter_upwards [hXc,hYc] with ω hx hy
    exact hx.sub hy
  have hAc : ∀ᵐ ω ∂P, Continuous (fun t => A t ω) := by
    filter_upwards [hAXc,hAYc] with ω hx hy
    exact hx.sub hy
  have haX : ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable (fun r : ℝ => AX r.toNNReal ω) volume s t :=
    hAXc.mono (fun _ h s t => (h.comp continuous_real_toNNReal).intervalIntegrable s t)
  have haY : ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable (fun r : ℝ => AY r.toNNReal ω) volume s t :=
    hAYc.mono (fun _ h s t => (h.comp continuous_real_toNNReal).intervalIntegrable s t)
  have ha : ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable (fun r : ℝ => A r.toNNReal ω) volume s t := by
    filter_upwards [haX,haY] with ω hx hy
    exact fun s t => (hx s t).sub (hy s t)
  have hNa : StronglyAdapted ℱ N := fun t => (hKXa t).sub (hKYa t)
  have hNc : ∀ᵐ ω ∂P, Continuous (fun t => N t ω) := by
    filter_upwards [hKXc,hKYc] with ω hx hy
    exact hx.sub hy
  have hNb : ∀ᵐ ω ∂P, ∀ t, ‖N t ω‖ ≤ ((CX+CY:ℝ≥0):ℝ) := by
    filter_upwards [hKXb,hKYb] with ω hx hy t
    exact (norm_sub_le _ _).trans (add_le_add (hx t) (hy t))
  have hZI := scalar_ito_representation_sub hB.toIsPreBrownianReal ℱ hBa hind
    X Y AX AY KX KY haX haY hXI hYI
  obtain ⟨g,hgc,hgs,⟨D₁,D₂,hD₁,hD₂⟩,hjets⟩ :=
    exists_C2_bounded_cutoff (fun z : ℝ => z^2) (by fun_prop) R
  obtain ⟨M,hMa,hMm,hMc,hM2,hMI,hIto⟩ := scalar_ito_C2_bounded_continuous
    hB ℱ hBa hind Z A N hZa hZc ha hNa hNc (CX+CY) hNb hZI g hgc D₁ D₂
    (ae_of_all _ (fun ω t => hD₁ (Z t ω))) (ae_of_all _ (fun ω t => hD₂ (Z t ω)))
  have hmean (T : Time) : ∫ ω, M T ω ∂P = 0 := by
    obtain ⟨H,hH,hM⟩ := hMI 0
    have hzero := hM.trans (ito_terminal_cutoff_zero hB.toIsPreBrownianReal ℱ hBa hind _ H hH)
    have hm := hMm.setIntegral_eq (show (0:Time) ≤ T from bot_le) (s:=univ) MeasurableSet.univ
    simp only [setIntegral_univ] at hm
    exact hm.symm.trans ((integral_congr_ae hzero).trans (integral_zero Ω ℝ))
  refine ⟨M,hMm,hMc,hmean,?_⟩
  filter_upwards [hIto,hX0,hAc,hNc,hZc] with ω hito hzero hac hnc hzc T hb
  have hz0 : Z 0 ω = 0 := sub_eq_zero.mpr hzero
  have hd : (∫ r in Ioc (0:ℝ) (T:ℝ), deriv g (Z r.toNNReal ω)*A r.toNNReal ω) =
      ∫ r in Ioc (0:ℝ) (T:ℝ), 2*Z r.toNNReal ω*A r.toNNReal ω := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    dsimp only
    rw [(hjets (Z r.toNNReal ω) (hb _ (Real.toNNReal_le_iff_le_coe.mpr hr.2))).2.1]
    simp
  have hc : (∫ r in Ioc (0:ℝ) (T:ℝ), iteratedDeriv 2 g (Z r.toNNReal ω)*N r.toNNReal ω^2) =
      ∫ r in Ioc (0:ℝ) (T:ℝ), 2*N r.toNNReal ω^2 := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    dsimp only
    rw [(hjets (Z r.toNNReal ω) (hb _ (Real.toNNReal_le_iff_le_coe.mpr hr.2))).2.2]
    simp [iteratedDeriv_pow]
  have he := hito T
  rw [(hjets (Z T ω) (hb T le_rfl)).1,(hjets (Z 0 ω) (hb 0 bot_le)).1,
    hz0,zero_pow (by norm_num : 2≠0),sub_zero,hd,hc,integral_const_mul] at he
  have hfirst : IntegrableOn (fun r : ℝ => 2*Z r.toNNReal ω*A r.toNNReal ω) (Ioc 0 (T:ℝ)) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp
      (((continuous_const.mul hzc).mul hac).comp continuous_real_toNNReal |>.intervalIntegrable 0 T)
  have hsecond : IntegrableOn (fun r : ℝ => N r.toNNReal ω^2) (Ioc 0 (T:ℝ)) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp
      ((hnc.pow 2).comp continuous_real_toNNReal |>.intervalIntegrable 0 T)
  rw [integral_add hfirst hsecond]
  dsimp only [Z,A,N] at he ⊢
  linarith only [he]

/-- Actual local-canonical equations have a true square-test martingale on
all prefixes where the diffusion and coordinate difference have fixed bounds. -/
theorem appendixLocalCanonicalDifferenceSquareIto
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    {B : Fin n → Time → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
    {ℱ : Filtration Time mΩ} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
    {hind : ∀ i s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
    {b₁ σ₁ b₂ σ₂ : Row n → Row n} {ξ : Ω → Row n} {X Y : Time → Ω → Row n}
    (hX : IsAppendixLocalCanonicalSolution B hB ℱ hBa hind b₁ σ₁ ξ X)
    (hY : IsAppendixLocalCanonicalSolution B hB ℱ hBa hind b₂ σ₂ ξ Y)
    (i : Fin n) (k : ℕ) (R : ℝ≥0) :
    ∃ M : Time → Ω → ℝ, Martingale M ℱ P ∧
      (∀ᵐ ω ∂P, Continuous (fun t => M t ω)) ∧ (∀ T, ∫ ω, M T ω ∂P = 0) ∧
      ∀ᵐ ω ∂P, ∀ T, (∀ s ≤ T, ‖X s ω i-Y s ω i‖ ≤ (R:ℝ)) →
        (∀ s ≤ T, ‖σ₁ (X s ω) i‖ ≤ (k:ℝ) ∧ ‖σ₂ (Y s ω) i‖ ≤ (k:ℝ)) →
        (X T ω i-Y T ω i)^2 = M T ω+
          ∫ r in Ioc (0:ℝ) (T:ℝ),
            2*(X r.toNNReal ω i-Y r.toNNReal ω i)*
              (b₁ (X r.toNNReal ω) i-b₂ (Y r.toNNReal ω) i)+
                (σ₁ (X r.toNNReal ω) i-σ₂ (Y r.toNNReal ω) i)^2 := by
  obtain ⟨ZX,hZXa,hZXc,hZX0,hZXI,hZXprefix⟩ := hX.bounded_integrand_realization i k
  obtain ⟨ZY,hZYa,hZYc,hZY0,hZYI,hZYprefix⟩ := hY.bounded_integrand_realization i k
  let KX := fun t ω => realAmplitudeClip k (σ₁ (X t ω) i)
  let KY := fun t ω => realAmplitudeClip k (σ₂ (Y t ω) i)
  have hKXa : StronglyAdapted ℱ KX := fun t =>
    (realAmplitudeClip_continuous k).comp_stronglyMeasurable (hX.diffusion_adapted i t)
  have hKYa : StronglyAdapted ℱ KY := fun t =>
    (realAmplitudeClip_continuous k).comp_stronglyMeasurable (hY.diffusion_adapted i t)
  have hKXc : ∀ᵐ ω ∂P, Continuous (fun t => KX t ω) :=
    (hX.diffusion_continuous i).mono (fun _ h => (realAmplitudeClip_continuous k).comp h)
  have hKYc : ∀ᵐ ω ∂P, Continuous (fun t => KY t ω) :=
    (hY.diffusion_continuous i).mono (fun _ h => (realAmplitudeClip_continuous k).comp h)
  have h0 : ZX 0 =ᵐ[P] ZY 0 := by
    filter_upwards [hZX0,hZY0,hX.initial,hY.initial] with ω hx hy hxi hyi
    rw [hx,hy,hxi,hyi]
  obtain ⟨M,hMm,hMc,hM0,hIto⟩ := appendixProcessDifferenceSquareIto (hB i) ℱ (hBa i) (hind i)
    ZX ZY (fun t ω => b₁ (X t ω) i) (fun t ω => b₂ (Y t ω) i) KX KY
    hZXa hZYa hZXc hZYc (hX.drift_continuous i) (hY.drift_continuous i)
    hKXa hKYa hKXc hKYc k k R
    (ae_of_all _ (fun ω t => realAmplitudeClip_bound k _))
    (ae_of_all _ (fun ω t => realAmplitudeClip_bound k _)) h0 hZXI hZYI
  refine ⟨M,hMm,hMc,hM0,?_⟩
  filter_upwards [hIto,hZXprefix,hZYprefix] with ω hi hx hy T hb hσ
  have hxe := hx T (fun s hs => (hσ s hs).1)
  have hye := hy T (fun s hs => (hσ s hs).2)
  have hid := hi T (fun s hs => by rw [hxe s hs,hye s hs]; exact hb s hs)
  rw [hxe T le_rfl,hye T le_rfl] at hid
  rw [hid]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioc
  intro r hr
  have hs : r.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hr.2
  dsimp only [KX,KY]
  rw [hxe _ hs,hye _ hs,realAmplitudeClip_eq_of_bound k _ (hσ _ hs).1,
    realAmplitudeClip_eq_of_bound k _ (hσ _ hs).2]

end MatrixBMDrift
