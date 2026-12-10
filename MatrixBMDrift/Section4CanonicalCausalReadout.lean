module

public import MatrixBMDrift.Interacting
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelCausalReflectedRowPushes
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SuppliedDoobCanonicalPrefix

/-! Borel causal prefix factors for the actual canonical position, with
transfer to a supplied probability space. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open InterlacingDiffusions InterlacingDiffusions.Stochastic ContinuousPathHorizon
open InterlacingDiffusions.Stochastic.ScalarStartLaw
open LaguerreGeneral.Internal

namespace MatrixBMDrift

abbrev Section4CanonicalRowPath (m n : ℕ) := C(Time, ReflectedPathValues (Fin m) (Fin (n+1)))

/-- The canonical causal inputs through a closed deterministic prefix. -/
def section4CanonicalRowHistory {m n : ℕ} (T : Time) (f : Section4CanonicalRowPath m n) :
    ReflectedRowHistory (Row m) (Row m) (Row (n+1)) T :=
  ((f 0).1.1, (fun s => (f s.val).2.2.2), (fun s => (f s.val).1.2))

/-- The canonical reflected equation has a Borel local prefix factor for
its actual original upper position. -/
theorem section4Canonical_prefixPositionFactor
    {m n : ℕ} {a b : ℝ → ℝ}
    (R : ScalarDiffusionRegularOn a b (Ioi 0))
    (L K : ℝ≥0) (hb : LipschitzOnWith L b (Ioi 0))
    {ρ : ℝ → ℝ} (hρ : InterlacingDiffusions.Analysis.YWModulusData ρ)
    (hNoise : ∀ z ∈ Ioi (0 : ℝ), ∀ z' ∈ Ioi (0 : ℝ), z ≠ z' →
      (Real.sqrt (2*a z)-Real.sqrt (2*a z'))^2 ≤ (K : ℝ) * ρ |z-z'|)
    (w : InterlacingWallIndices (Fin m) (Fin (n+1)))
    (μ : Measure (Section4CanonicalRowPath m n)) [IsProbabilityMeasure μ]
    (hSDER : HasCanonicalReflectedSDER μ a b (Ioi 0) w)
    (hLower : ∀ᵐ f ∂μ, ∀ t, StrictMono (f t).1.2 ∧ ∀ k, (f t).1.2 k ∈ Ioi (0 : ℝ))
    (hInc : ∀ᵐ f ∂μ, ∀ t,
      (∀ i k, w.lower i = some k → (f t).1.2 k ≤ (f t).1.1 i) ∧
      (∀ i k, w.upper i = some k → (f t).1.1 i ≤ (f t).1.2 k))
    (T : Time) :
    ∃ F : ReflectedRowHistory (Row m) (Row m) (Row (n+1)) T →
        Iic T → Row m,
      Measurable F ∧ ∀ᵐ f ∂μ, ∀ s : Iic T,
        (f s.val).1.1 = F (section4CanonicalRowHistory T f) s := by
  let V := ReflectedPathValues (Fin m) (Fin (n+1))
  let X (t : Time) (f : Section4CanonicalRowPath m n) := (f t).1.1
  let Y (t : Time) (f : Section4CanonicalRowPath m n) := (f t).1.2
  let B (i : Fin m) (t : Time) (f : Section4CanonicalRowPath m n) := canonicalReflectedDriver i (f t)
  have hEval : StronglyAdapted (canonicalFiltration (E := V))
      (fun t (f : Section4CanonicalRowPath m n) => f t) :=
    Filtration.stronglyAdapted_natural (fun t => (ContinuousMap.measurable_eval t).stronglyMeasurable)
  have hXA : StronglyAdapted (canonicalFiltration (E := V)) X := fun t =>
    (continuous_fst.comp continuous_fst).comp_stronglyMeasurable (hEval t)
  have hYA : StronglyAdapted (canonicalFiltration (E := V)) Y := fun t =>
    canonicalReflectedLowerRow.continuous.comp_stronglyMeasurable (hEval t)
  have hXC : ∀ᵐ f ∂μ, Continuous (fun t => X t f) := ae_of_all _ fun f =>
    (continuous_fst.comp continuous_fst).comp f.continuous
  have hYC : ∀ᵐ f ∂μ, Continuous (fun t => Y t f) := ae_of_all _ fun f =>
    canonicalReflectedLowerRow.continuous.comp f.continuous
  have hXI : ∀ᵐ f ∂μ, ∀ t i, X t f i ∈ Ioi (0 : ℝ) := by
    have hi (i : Fin m) : ∀ᵐ f ∂μ, ∀ t, X t f i ∈ Ioi (0 : ℝ) := by
      obtain ⟨_,_,_,_,hPhys,_⟩ := hSDER i
      exact hPhys.mono fun _ hf t => (hf t).1
    exact (ae_all_iff.mpr hi).mono fun _ h t i => h i t
  obtain ⟨E⟩ := exists_scalarInteriorExhaustion R.isOpen R.ordConnected
    (show (1 : ℝ) ∈ Ioi 0 from zero_lt_one)
  let U := hSDER.toRankedPrefix R.isOpen.measurableSet R.drift (fun _ => T)
    (hInc.mono fun _ h t _ => h t)
  obtain ⟨F,hF,hFactor⟩ := suppliedRandomLiveReflectedRow_prefixDataFactor
    canonicalFiltration B hSDER.driver_isBrownian
    (fun i => canonicalFiltration_adapted (canonicalReflectedDriver (κ := Fin (n+1)) i))
    hSDER.driver_increment_indep E w (X 0) (hXA 0) X Y hXA hYA hXC hYC L K hb
    (Real.continuous_sqrt.comp_continuousOn (continuousOn_const.mul R.diffusion.continuousOn))
    hρ hNoise EventuallyEq.rfl hXI hLower hInc T U
  let G (p : ReflectedRowHistory (Row m) (Row m) (Row (n+1)) T)
      (s : Iic T) (i : Fin m) := (F p s i).1
  have hG : Measurable G := Measurable.of_eval fun s => Measurable.of_eval fun i =>
    measurable_fst.comp ((measurable_pi_apply i).comp ((measurable_pi_apply s).comp hF))
  refine ⟨G,hG,?_⟩
  exact hFactor.mono fun f h s => congrArg (fun z i => (z i).1) (h s)

/-- Pull a canonical prefix factor to the original probability space
through the same full position/push/driver readout. -/
theorem section4_prefixPositionFactor_transfer
    {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    (P : Measure Ω) (V : Ω → Section4CanonicalRowPath m n) (hV : Measurable V)
    (X : Time → Ω → Row m) (Y : Time → Ω → Row (n+1))
    (LP UP B : Time → Ω → Row m)
    (hRead : ∀ᵐ ω ∂P, ∀ t, V ω t = ((X t ω,Y t ω),LP t ω,UP t ω,B t ω))
    (T : Time)
    (F : ReflectedRowHistory (Row m) (Row m) (Row (n+1)) T →
      Iic T → Row m)
    (hF : Measurable F)
    (hFactor : ∀ᵐ f ∂P.map V, ∀ s : Iic T,
      (f s.val).1.1 = F (section4CanonicalRowHistory T f) s) :
    Measurable F ∧ ∀ᵐ ω ∂P, ∀ s : Iic T,
      X s.val ω =
        F (reflectedRowHistory (X 0) B Y T ω) s := by
  refine ⟨hF,?_⟩
  have hPull := ae_of_ae_map hV.aemeasurable hFactor
  filter_upwards [hPull,hRead] with ω hFactor hRead s
  have hHistory : section4CanonicalRowHistory T (V ω) = reflectedRowHistory (X 0) B Y T ω := by
    simp only [section4CanonicalRowHistory,reflectedRowHistory,hRead]
  have hData : (V ω s.val).1.1 = X s.val ω := by rw [hRead]
  exact hData.symm.trans ((hFactor s).trans (congrArg (fun p => F p s) hHistory))

/-- A prefix factor supplies a version measurable for the raw local
input sigma algebra. Equality is almost everywhere, simultaneously on
all times of the selected closed prefix. -/
theorem section4_prefixPositionFactor_measurable_version
    {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    (P : Measure Ω) (X : Time → Ω → Row m) (Y : Time → Ω → Row (n+1))
    (B : Time → Ω → Row m) (T : Time)
    (F : ReflectedRowHistory (Row m) (Row m) (Row (n+1)) T →
      Iic T → Row m) (hF : Measurable F)
    (hFactor : ∀ᵐ ω ∂P, ∀ s : Iic T,
      X s.val ω =
        F (reflectedRowHistory (X 0) B Y T ω) s) :
    ∃ G : Ω → Iic T → Row m,
      Measurable[MeasurableSpace.comap (reflectedRowHistory (X 0) B Y T) inferInstance] G ∧
      (fun ω (s : Iic T) => X s.val ω) =ᵐ[P] G := by
  refine ⟨F ∘ reflectedRowHistory (X 0) B Y T,
    hF.comp (Measurable.of_comap_le le_rfl),?_⟩
  exact hFactor.mono fun _ h => funext h

/-- Reorder the local factor into the upper-row causal-map input order,
using the same full driver path as the array driver-block contract. -/
theorem section4_prefixPositionFactor_upperReadout
    {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    (P : Measure Ω) (X : Time → Ω → Row m) (Y : Time → Ω → Row (n+1))
    (B : Time → Ω → Row m) (T : Time)
    (F : ReflectedRowHistory (Row m) (Row m) (Row (n+1)) T → Iic T → Row m)
    (hF : Measurable F)
    (hFactor : ∀ᵐ ω ∂P, ∀ s : Iic T,
      X s.val ω = F (reflectedRowHistory (X 0) B Y T ω) s) :
    ∃ G : (Iic T → Row (n+1)) × (Row m × (Time → Row m)) → Iic T → Row m,
      Measurable G ∧ ∀ᵐ ω ∂P,
        G ((fun s : Iic T => Y s.val ω),X 0 ω,(fun t => B t ω)) =
          fun s : Iic T => X s.val ω := by
  let read (p : (Iic T → Row (n+1)) × (Row m × (Time → Row m))) :
      ReflectedRowHistory (Row m) (Row m) (Row (n+1)) T :=
    (p.2.1,(fun s => p.2.2 s.val),p.1)
  have hRead : Measurable read := measurable_snd.fst.prodMk
    ((Measurable.of_eval fun s => (measurable_pi_apply s.val).comp measurable_snd.snd).prodMk
      measurable_fst)
  refine ⟨F ∘ read,hF.comp hRead,?_⟩
  exact hFactor.mono fun _ h => (funext h).symm

/-- One-call original-space upper causal readout, retaining the full own
driver path and the actual closed lower prefix. -/
theorem section4_original_prefixUpperReadout_of_canonical
    {m n : ℕ} {a b : ℝ → ℝ}
    (R : ScalarDiffusionRegularOn a b (Ioi 0))
    (L K : ℝ≥0) (hb : LipschitzOnWith L b (Ioi 0))
    {ρ : ℝ → ℝ} (hρ : InterlacingDiffusions.Analysis.YWModulusData ρ)
    (hNoise : ∀ z ∈ Ioi (0 : ℝ), ∀ z' ∈ Ioi (0 : ℝ), z ≠ z' →
      (Real.sqrt (2*a z)-Real.sqrt (2*a z'))^2 ≤ (K : ℝ) * ρ |z-z'|)
    (w : InterlacingWallIndices (Fin m) (Fin (n+1)))
    (μ : Measure (Section4CanonicalRowPath m n)) [IsProbabilityMeasure μ]
    (hSDER : HasCanonicalReflectedSDER μ a b (Ioi 0) w)
    (hLower : ∀ᵐ f ∂μ, ∀ t, StrictMono (f t).1.2 ∧ ∀ k, (f t).1.2 k ∈ Ioi (0 : ℝ))
    (hInc : ∀ᵐ f ∂μ, ∀ t,
      (∀ i k, w.lower i = some k → (f t).1.2 k ≤ (f t).1.1 i) ∧
      (∀ i k, w.upper i = some k → (f t).1.1 i ≤ (f t).1.2 k))
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (V : Ω → Section4CanonicalRowPath m n) (hV : Measurable V)
    (hLaw : P.map V = μ)
    (X : Time → Ω → Row m) (Y : Time → Ω → Row (n+1))
    (LP UP B : Time → Ω → Row m)
    (hRead : ∀ᵐ ω ∂P, ∀ t, V ω t = ((X t ω,Y t ω),LP t ω,UP t ω,B t ω))
    (T : Time) :
    ∃ G : (Iic T → Row (n+1)) × (Row m × (Time → Row m)) → Iic T → Row m,
      Measurable G ∧ ∀ᵐ ω ∂P,
        G ((fun s : Iic T => Y s.val ω),X 0 ω,(fun t => B t ω)) =
          fun s : Iic T => X s.val ω := by
  obtain ⟨F,hF,hFactor⟩ := section4Canonical_prefixPositionFactor R L K hb hρ hNoise w μ
    hSDER hLower hInc T
  have hFactor' : ∀ᵐ f ∂P.map V, ∀ s : Iic T,
      (f s.val).1.1 = F (section4CanonicalRowHistory T f) s := by rwa [hLaw]
  have hRaw := (section4_prefixPositionFactor_transfer P V hV X Y LP UP B hRead T F hF hFactor').2
  exact section4_prefixPositionFactor_upperReadout P X Y B T F hF hRaw

end MatrixBMDrift
