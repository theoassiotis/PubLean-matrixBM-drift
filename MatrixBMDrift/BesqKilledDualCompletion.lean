module

public import MatrixBMDrift.BesqKilledDualFamily

/-! Restoring the missing mass of a scalar killed kernel at the absorbing
point. Nonpositive ambient starts are held fixed. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw

attribute [local instance] constructedScalarMeasure_probability

namespace MatrixBMDrift

/-- Restore lost mass at zero for a positive starting point. Hold the
complement of the live half-line fixed. -/
def zeroCompletedKernel (K : Kernel ℝ ℝ) : Kernel ℝ ℝ where
  toFun x := if 0 < x then K x + (1 - K x univ) • Measure.dirac 0 else Measure.dirac x
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro A hA
    have hh : Measurable (fun x : ℝ => if 0 < x then
        K x A + (1 - K x univ) * Measure.dirac 0 A else Measure.dirac x A) :=
      Measurable.ite measurableSet_Ioi
        ((K.measurable_coe hA).add
          ((measurable_const.sub (K.measurable_coe MeasurableSet.univ)).mul measurable_const))
        (Kernel.id.measurable_coe hA)
    convert hh using 1
    funext x
    split_ifs <;> rfl

theorem zeroCompletedKernel_apply_pos (K : Kernel ℝ ℝ) {x : ℝ} (hx : 0 < x) :
    zeroCompletedKernel K x = K x + (1 - K x univ) • Measure.dirac 0 :=
  ite_eq_left hx

theorem zeroCompletedKernel_apply_nonpos (K : Kernel ℝ ℝ) {x : ℝ} (hx : ¬ 0 < x) :
    zeroCompletedKernel K x = Measure.dirac x := ite_eq_right hx

/-- The completed kernel is a genuine Markov kernel. -/
theorem zeroCompletedKernel_isMarkov (K : Kernel ℝ ℝ) (hK : ∀ x, K x univ ≤ 1) :
    IsMarkovKernel (zeroCompletedKernel K) := by
  constructor
  intro x
  constructor
  by_cases hx : 0 < x
  · rw [zeroCompletedKernel_apply_pos K hx,Measure.add_apply,Measure.smul_apply,
      Measure.dirac_apply_of_mem (mem_univ (0 : ℝ)),smul_eq_mul,mul_one]
    exact add_tsub_cancel_of_le (hK x)
  · rw [zeroCompletedKernel_apply_nonpos K hx,Measure.dirac_apply_of_mem (mem_univ x)]

/-- Completing a killed transition preserves its restriction off zero. -/
theorem zeroCompletedKernel_restrict_compl_zero (K : Kernel ℝ ℝ) {x : ℝ} (hx : 0 < x)
    (hK : K x {0} = 0) :
    (zeroCompletedKernel K x).restrict ({0}ᶜ) = K x := by
  rw [zeroCompletedKernel_apply_pos K hx,Measure.restrict_add,Measure.restrict_smul,
    restrict_dirac]
  simp only [mem_compl_iff,mem_singleton_iff,not_true_eq_false,ite_false,smul_zero,add_zero]
  apply Measure.restrict_eq_self_of_ae_mem
  rw [ae_iff]
  change K x ({0}ᶜ)ᶜ = 0
  simpa only [compl_compl] using hK

/-- Finite measures with equal total mass are determined by their
restrictions away from one point. -/
theorem finiteMeasure_eq_of_restrict_compl_singleton {μ ν : Measure ℝ}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (z : ℝ)
    (hMass : μ univ = ν univ)
    (h : μ.restrict ({z}ᶜ) = ν.restrict ({z}ᶜ)) : μ = ν := by
  have hC : μ ({z}ᶜ) = ν ({z}ᶜ) := by
    simpa only [Measure.restrict_apply_univ] using congrArg (fun m : Measure ℝ => m univ) h
  have hAtom : μ {z} = ν {z} := by
    have hμ := measure_compl (μ := μ) (measurableSet_singleton z).compl (measure_ne_top μ _)
    have hν := measure_compl (μ := ν) (measurableSet_singleton z).compl (measure_ne_top ν _)
    simp only [compl_compl] at hμ hν
    rw [hμ,hν,hMass,hC]
  calc
    μ = μ.restrict ({z}ᶜ) + μ.restrict {z} := by
      simpa only [compl_compl] using
        (Measure.restrict_add_restrict_compl (μ := μ) (measurableSet_singleton z).compl).symm
    _ = ν.restrict ({z}ᶜ) + ν.restrict {z} := by
      rw [h,Measure.restrict_singleton,Measure.restrict_singleton,hAtom]
    _ = ν := by
      simpa only [compl_compl] using
        (Measure.restrict_add_restrict_compl (μ := ν) (measurableSet_singleton z).compl)

/-- Probability measures have equal total mass, so their restriction away
from zero determines their atom at zero as well. -/
theorem probabilityMeasure_eq_of_restrict_compl_singleton {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (z : ℝ)
    (h : μ.restrict ({z}ᶜ) = ν.restrict ({z}ᶜ)) : μ = ν :=
  finiteMeasure_eq_of_restrict_compl_singleton z (by simp) h

/-- Chapman--Kolmogorov survives completion by the absorbing zero state. -/
theorem zeroCompletedKernel_add (K : Time → Kernel ℝ ℝ)
    (hMass : ∀ t x, K t x univ ≤ 1)
    (hLive : ∀ t x, K t x (Ioi 0)ᶜ = 0)
    (hAdd : ∀ s t x, 0 < x → K (s+t) x = (K s x).bind (K t))
    (s t : Time) :
    zeroCompletedKernel (K (s+t)) =
      (zeroCompletedKernel (K t)).comp (zeroCompletedKernel (K s)) := by
  let hQ (r : Time) : IsMarkovKernel (zeroCompletedKernel (K r)) :=
    zeroCompletedKernel_isMarkov (K r) (hMass r)
  have hAtom (r : Time) (x : ℝ) : K r x {0} = 0 :=
    measure_mono_null (by simp only [singleton_subset_iff,mem_compl_iff,mem_Ioi,lt_self_iff_false,not_false_eq_true])
      (hLive r x)
  have hQ0 (r : Time) : zeroCompletedKernel (K r) 0 = Measure.dirac 0 :=
    zeroCompletedKernel_apply_nonpos _ (lt_irrefl 0)
  ext1 x
  by_cases hx : 0 < x
  · apply probabilityMeasure_eq_of_restrict_compl_singleton 0
    rw [zeroCompletedKernel_restrict_compl_zero _ hx (hAtom (s+t) x)]
    ext A hA
    rw [Measure.restrict_apply hA,Kernel.comp_apply' _ _ _ (hA.inter (measurableSet_singleton 0).compl),
      zeroCompletedKernel_apply_pos _ hx,lintegral_add_measure,lintegral_smul_measure]
    have hm : Measurable (fun y => zeroCompletedKernel (K t) y (A ∩ {0}ᶜ)) :=
      (zeroCompletedKernel (K t)).measurable_coe (hA.inter (measurableSet_singleton 0).compl)
    rw [lintegral_dirac' _ hm,hQ0]
    have hz : Measure.dirac (0 : ℝ) (A ∩ {0}ᶜ) = 0 := by simp
    rw [hz,smul_zero,add_zero]
    rw [hAdd s t x hx,Measure.bind_apply hA (K t).measurable.aemeasurable]
    apply lintegral_congr_ae
    have hAlive : ∀ᵐ y ∂K s x, 0 < y := by
      rw [ae_iff]
      exact hLive s x
    filter_upwards [hAlive] with y hy
    have hr := zeroCompletedKernel_restrict_compl_zero (K t) hy (hAtom t y)
    have he := congrArg (fun m : Measure ℝ => m A) hr
    rw [Measure.restrict_apply hA] at he
    exact he.symm
  · rw [zeroCompletedKernel_apply_nonpos _ hx,Kernel.comp_apply,
      zeroCompletedKernel_apply_nonpos _ hx,Measure.dirac_bind (zeroCompletedKernel (K t)).measurable,
      zeroCompletedKernel_apply_nonpos _ hx]

/-- A live-state sub-Markov semigroup on the positive half-line has a
canonical Markov completion with an absorbing zero state. -/
def zeroCompletedSemigroup (K : Time → Kernel ℝ ℝ)
    (hMass : ∀ t x, K t x univ ≤ 1)
    (hLive : ∀ t x, K t x (Ioi 0)ᶜ = 0)
    (hZero : ∀ x, 0 < x → K 0 x = Measure.dirac x)
    (hAdd : ∀ s t x, 0 < x → K (s+t) x = (K s x).bind (K t)) :
    MarkovSemigroup ℝ where
  kernel t := zeroCompletedKernel (K t)
  isMarkov t := zeroCompletedKernel_isMarkov (K t) (hMass t)
  zero := by
    ext1 x
    rw [Kernel.id_apply]
    by_cases hx : 0 < x
    · rw [zeroCompletedKernel_apply_pos _ hx,hZero x hx]
      simp only [Measure.dirac_apply_of_mem (mem_univ x),tsub_self,zero_smul,add_zero]
    · exact zeroCompletedKernel_apply_nonpos _ hx
  add := zeroCompletedKernel_add K hMass hLive hAdd


/-- The Markov completion of the actual lifetime family, with the original
source kernel on positive states and all missing mass absorbed at zero. -/
def constructedZeroAbsorbedSemigroup {a b : ℝ → ℝ} {c : ℝ}
    {E : ScalarInteriorExhaustion (Ioi 0) c}
    (F : ConstructedBesqLifetimeKernelFamily a b E)
    (R : ScalarDiffusionRegularOn a b (Ioi 0)) : MarkovSemigroup ℝ :=
  zeroCompletedSemigroup (F.realTimeKernel R)
    (fun t x => F.realStartKernel_mass_le_one R (x,t))
    (F.realTimeKernel_compl_eq_zero R)
    (fun x hx => (F.realStartKernel_apply_of_mem R (x,0) hx).trans
      ((F.interior ⟨x,hx⟩).killedLaw_zero))
    (fun s t x hx => by
      change F.realStartKernel R (x,s+t) =
        (F.realStartKernel R (x,s)).bind (fun y => F.realStartKernel R (y,t))
      rw [F.realStartKernel_apply_of_mem R (x,s+t) hx,
        F.realStartKernel_apply_of_mem R (x,s) hx]
      exact F.chapman_kolmogorov R
        (fun N _ hN => constructedScalarFiltration_null_initial N hN) ⟨x,hx⟩ s t)

/-- The completed actual transition has precisely the original lifetime
killed law on the positive half-line. -/
theorem constructedZeroAbsorbedSemigroup_restrict {a b : ℝ → ℝ} {c : ℝ}
    {E : ScalarInteriorExhaustion (Ioi 0) c}
    (F : ConstructedBesqLifetimeKernelFamily a b E)
    (R : ScalarDiffusionRegularOn a b (Ioi 0)) (t : Time) (x : Ioi (0 : ℝ)) :
    ((constructedZeroAbsorbedSemigroup F R).kernel t x.val).restrict (Ioi 0) =
      F.kernel R (x,t) := by
  change (zeroCompletedKernel (F.realTimeKernel R t) x.val).restrict (Ioi 0) = _
  rw [zeroCompletedKernel_apply_pos _ x.property,Measure.restrict_add,Measure.restrict_smul,
    restrict_dirac]
  simp only [mem_Ioi,lt_self_iff_false,ite_false,smul_zero,add_zero]
  have hEq : F.realTimeKernel R t x.val = F.kernel R (x,t) :=
    F.realStartKernel_apply_of_mem R (x.val,t) x.property
  rw [hEq]
  apply Measure.restrict_eq_self_of_ae_mem
  rw [ae_iff]
  exact F.kernel_compl_eq_zero R x t


lemma zeroAbsorbedPath_adapted {a b : ℝ → ℝ} {x : ℝ}
    {E : ScalarInteriorExhaustion (Ioi 0) x} (X : ConstructedBesqInteriorFamily a b E) :
    Adapted constructedScalarFiltration (zeroAbsorbedPath X) := by
  intro t
  exact Measurable.ite (X.survival_measurableSet t) (X.path_adapted t).measurable measurable_const

/-- On any event, restriction of the full zero-absorbed terminal law away
from zero is the actual strict-survival terminal law. -/
theorem zeroAbsorbedPath_map_restrict_event {a b : ℝ → ℝ} {x : ℝ}
    {E : ScalarInteriorExhaustion (Ioi 0) x} (X : ConstructedBesqInteriorFamily a b E)
    (A : Set ConstructedScalarSample) (_hA : MeasurableSet A) (t : Time) :
    ((constructedScalarMeasure.restrict A).map (zeroAbsorbedPath X t)).restrict ({0}ᶜ) =
      (constructedScalarMeasure.restrict
        (A ∩ {ω | (t : WithTop Time) < X.lifetime ω})).map (X.path t) := by
  ext D hD
  have hm := ((X.path_adapted t).mono (constructedScalarFiltration.le t)).measurable
  rw [Measure.restrict_apply hD,
    Measure.map_apply (zeroAbsorbedPath_measurable X t) (hD.inter (measurableSet_singleton 0).compl),
    Measure.restrict_apply ((zeroAbsorbedPath_measurable X t) (hD.inter (measurableSet_singleton 0).compl)),
    Measure.map_apply hm hD,Measure.restrict_apply (hm hD)]
  apply measure_congr
  filter_upwards [X.path_mem_before_lifetime] with ω hp
  by_cases ht : (t : WithTop Time) < X.lifetime ω
  · have hp' : X.path t ω ≠ 0 := (show 0 < X.path t ω from hp t ht).ne'
    have hz : zeroAbsorbedPath X t ω = X.path t ω := ite_eq_left ht
    change ((zeroAbsorbedPath X t ω ∈ D ∧ zeroAbsorbedPath X t ω ∈ ({0}ᶜ : Set ℝ)) ∧ ω ∈ A) =
      (X.path t ω ∈ D ∧ ω ∈ A ∧ (t : WithTop Time) < X.lifetime ω)
    simp only [hz,mem_compl_iff,mem_singleton_iff,hp',not_false_eq_true,ht,and_true]
  · have hz : zeroAbsorbedPath X t ω = 0 := ite_eq_right ht
    change ((zeroAbsorbedPath X t ω ∈ D ∧ zeroAbsorbedPath X t ω ∈ ({0}ᶜ : Set ℝ)) ∧ ω ∈ A) =
      (X.path t ω ∈ D ∧ ω ∈ A ∧ (t : WithTop Time) < X.lifetime ω)
    simp only [hz,mem_compl_iff,mem_singleton_iff,not_true_eq_false,ht,and_false,false_and]


/-- Deterministic restart for the full real absorbed process, including the
atom at zero. This is the source killed-restart theorem plus equal mass. -/
theorem zeroAbsorbedPath_restart {a b : ℝ → ℝ} {c : ℝ}
    {E : ScalarInteriorExhaustion (Ioi 0) c}
    (F : ConstructedBesqLifetimeKernelFamily a b E)
    (R : ScalarDiffusionRegularOn a b (Ioi 0)) (x : Ioi (0 : ℝ))
    (s t : Time) (A : Set ConstructedScalarSample)
    (hA : MeasurableSet[constructedScalarFiltration s] A) :
    let X := F.interior x
    let Q := constructedZeroAbsorbedSemigroup F R
    (constructedScalarMeasure.restrict A).map (zeroAbsorbedPath X (s+t)) =
      ((constructedScalarMeasure.restrict A).map (zeroAbsorbedPath X s)).bind (Q.kernel t) := by
  let X := F.interior x
  let Q := constructedZeroAbsorbedSemigroup F R
  change (constructedScalarMeasure.restrict A).map (zeroAbsorbedPath X (s+t)) =
    ((constructedScalarMeasure.restrict A).map (zeroAbsorbedPath X s)).bind (Q.kernel t)
  let := Q.isMarkov t
  have hAm : MeasurableSet A := constructedScalarFiltration.le s A hA
  have hZs := zeroAbsorbedPath_measurable X s
  have hZt := zeroAbsorbedPath_measurable X (s+t)
  apply finiteMeasure_eq_of_restrict_compl_singleton 0
  · rw [Measure.bind_apply MeasurableSet.univ (Q.kernel t).measurable.aemeasurable]
    simp only [measure_univ,lintegral_one]
    rw [Measure.map_apply hZt MeasurableSet.univ,Measure.map_apply hZs MeasurableSet.univ,
      preimage_univ]
    simp only [preimage_univ]
  · rw [zeroAbsorbedPath_map_restrict_event X A hAm (s+t)]
    have hRestart := F.restart_of_regular R
      (fun N _ hN => constructedScalarFiltration_null_initial N hN) x s t hA
    change (constructedScalarMeasure.restrict
      (A ∩ {ω | ((s+t : Time) : WithTop Time) < X.lifetime ω})).map (X.path (s+t)) =
      (((constructedScalarMeasure.restrict A).map (zeroAbsorbedPath X s)).bind (Q.kernel t)).restrict ({0}ᶜ)
    rw [hRestart]
    ext D hD
    have hDm := hD.inter (measurableSet_singleton (0 : ℝ)).compl
    have hKm : Measurable (fun y => F.realStartKernel R (y,t)) :=
      (F.realStartKernel R).measurable.comp (measurable_id.prodMk measurable_const)
    have hKeval : Measurable (fun y => F.realStartKernel R (y,t) D) :=
      (Measure.measurable_coe hD).comp hKm
    have hQeval : Measurable (fun y => Q.kernel t y (D ∩ {0}ᶜ)) :=
      (Q.kernel t).measurable_coe hDm
    have hXm := ((X.path_adapted s).mono (constructedScalarFiltration.le s)).measurable
    rw [Measure.restrict_apply hD,Measure.bind_apply hD hKm.aemeasurable,
      Measure.bind_apply hDm (Q.kernel t).measurable.aemeasurable,
      lintegral_map hKeval hXm,lintegral_map hQeval hZs]
    have hS : MeasurableSet {ω | (s : WithTop Time) < X.lifetime ω} :=
      constructedScalarFiltration.le s _ (X.survival_measurableSet s)
    have hRestr : constructedScalarMeasure.restrict
        (A ∩ {ω | (s : WithTop Time) < X.lifetime ω}) =
        (constructedScalarMeasure.restrict A).restrict {ω | (s : WithTop Time) < X.lifetime ω} := by
      rw [Measure.restrict_restrict hS,inter_comm]
    rw [hRestr,← lintegral_indicator hS]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_of_ae X.path_mem_before_lifetime] with ω hp
    by_cases hs : (s : WithTop Time) < X.lifetime ω
    · have hpos : 0 < X.path s ω := hp s hs
      simp only [indicator_apply,mem_ofPred_eq,hs,ite_true,zeroAbsorbedPath]
      have hAtom : F.realTimeKernel R t (X.path s ω) {0} = 0 :=
        measure_mono_null (by simp) (F.realTimeKernel_compl_eq_zero R t (X.path s ω))
      have hh := zeroCompletedKernel_restrict_compl_zero (F.realTimeKernel R t) hpos hAtom
      have he := congrArg (fun m : Measure ℝ => m D) hh
      rw [Measure.restrict_apply hD] at he
      exact he.symm
    · simp only [indicator_apply,mem_ofPred_eq,hs,ite_false,zeroAbsorbedPath]
      change 0 = zeroCompletedKernel (F.realTimeKernel R t) 0 (D ∩ {0}ᶜ)
      rw [zeroCompletedKernel_apply_nonpos _ (lt_irrefl 0)]
      simp

/-- The true absorbed source process has its full natural-filtration
Markov law for the completed transition family. -/
theorem zeroAbsorbedPath_hasMarkovLaw {a b : ℝ → ℝ} {c : ℝ}
    {E : ScalarInteriorExhaustion (Ioi 0) c}
    (F : ConstructedBesqLifetimeKernelFamily a b E)
    (R : ScalarDiffusionRegularOn a b (Ioi 0)) (x : Ioi (0 : ℝ)) :
    HasMarkovLaw constructedScalarMeasure (zeroAbsorbedPath (F.interior x))
      (constructedZeroAbsorbedSemigroup F R) := by
  let X := F.interior x
  let Q := constructedZeroAbsorbedSemigroup F R
  have hM : HasMarkovLawIn constructedScalarMeasure (zeroAbsorbedPath X) Q
      (fun s => constructedScalarFiltration s) := by
    refine ⟨inferInstance,zeroAbsorbedPath_measurable X,?_⟩
    intro s t A D hA hD
    have h := congrArg (fun m : Measure ℝ => m D) (zeroAbsorbedPath_restart F R x s t A hA)
    rw [Measure.map_apply (zeroAbsorbedPath_measurable X (s+t)) hD,
      Measure.restrict_apply ((zeroAbsorbedPath_measurable X (s+t)) hD),
      Measure.bind_apply hD (Q.kernel t).measurable.aemeasurable,
      lintegral_map ((Q.kernel t).measurable_coe hD) (zeroAbsorbedPath_measurable X s)] at h
    rw [inter_comm] at h
    exact h
  apply hM.mono
  intro s
  apply iSup_le
  intro r
  exact ((zeroAbsorbedPath_adapted X r.val).mono (constructedScalarFiltration.mono r.property) le_rfl).comap_le

end MatrixBMDrift
