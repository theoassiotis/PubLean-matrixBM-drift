module

public import MatrixBMDrift.Section3CompactFellerKilled
public import InterlacingDiffusions.Stochastic.ScalarWeakLaw.LifetimeWeakLaw
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeSourceKilledPositivity









@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw
open InterlacingDiffusions.Stochastic.ScalarWeakLaw

namespace MatrixBMDrift

section ActualLifetime

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {B : Time → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration Time mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  (D : DiffusionFamily) {c : ℝ} {E : ScalarInteriorExhaustion D.interval c}
  (F : LifetimeScalarKernelFamily D.a D.b E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn D.a D.b D.interval)

/-- Cross-space lifetime weak uniqueness identifies a supplied transition
with the actual source kernel once its conservative scalar SDE realization
is supplied. No equality of candidate densities is required. -/
theorem DiffusionFamily.baseKernel_eq_actualLifetime_of_conservative_scalarFamily
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {Ω' : Type*} [mΩ' : MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {B' : Time → Ω' → ℝ} (hB' : IsBrownianReal B' P') (𝒢 : Filtration Time mΩ')
    (hBa' : StronglyAdapted 𝒢 B')
    (hind' : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B' t ω-B' s ω) inferInstance) (𝒢 s) P')
    (hNull' : ∀ N : Set Ω', MeasurableSet N → P' N = 0 → MeasurableSet[𝒢 0] N)
    (x : D.interval) {E' : ScalarInteriorExhaustion D.interval x.val}
    (G : ScalarInteriorFamily P' B' hB' 𝒢 hBa' hind' D.a D.b E')
    (hAlive : ∀ᵐ ω ∂P', G.lifetime ω = ⊤)
    (hLaw : HasMarkovLaw P' G.path (D.transitions 0)) (t : Time) :
    (D.transitions 0).kernel t x.val = F.kernel R (x,t) := by
  have hm := hLaw.map_eq_kernel (ae_of_all _ G.path_initial) t
  have hs : G.killedLaw t = P'.map (G.path t) := by
    unfold ScalarInteriorFamily.killedLaw
    rw [Measure.restrict_eq_self_of_ae_mem (hAlive.mono fun ω hω => by
      change (t : WithTop Time) < G.lifetime ω
      rw [hω]
      exact WithTop.coe_lt_top t)]
  rw [← hm,← hs,F.kernel_apply]
  exact regular_lifetime_killedLaw_eq hB' hB 𝒢 ℱ hBa' hBa hind' hind hNull' hNull R G (F.interior x) t

/-- The exact actual scalar source kernel charges every nonempty interior
open target. This is endpoint support, not a path-tube support assertion. -/
theorem DiffusionFamily.baseKernel_pos_open_of_actualLifetime
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (hIdent : D.BaseLifetimeKernelIdentification F R)
    (x : D.interval) {t : Time} (ht : 0 < t) {O : Set ℝ} (hO : IsOpen O)
    (hON : (O ∩ D.interval).Nonempty) : 0 < (D.transitions 0).kernel t x.val O := by
  rw [hIdent t x]
  exact F.kernel_pos_of_isOpen R hNull x ht hO hON

/-- Equality of the zero-time kernels is automatic. Only positive-time
interior identification needs to be established by a source-law argument. -/
theorem DiffusionFamily.baseLifetimeKernelIdentification_of_posTime
    (hIdent : ∀ (t : Time), 0 < t → ∀ x : D.interval,
      (D.transitions 0).kernel t x.val = F.kernel R (x,t)) :
    D.BaseLifetimeKernelIdentification F R := by
  intro t x
  by_cases ht : t = 0
  · subst t
    rw [(D.transitions 0).zero,Kernel.id_apply,F.kernel_zero R]
  · exact hIdent t (pos_iff_ne_zero.mpr ht) x

end ActualLifetime
end MatrixBMDrift
