module

public import MatrixBMDrift.Section5BesqArrayRestartRegulators
public import InterlacingDiffusions.Stochastic.PositiveTimeCenteredPathLaw

/-! Joint continuous records of the actual positions, both separate wall
pushes and the original Brownian drivers. Centered shifts retain positions
and reset all three additive coordinates. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw PositiveTimePathLaw
namespace MatrixBMDrift

/-- All individual regulators and drivers are retained, indexed by the
literal finite particle carrier. -/
abbrev BesqArrayAdditiveRecord (n : ℕ) :=
  (Particle n → ℝ) × (Particle n → ℝ) × (Particle n → ℝ)

abbrev BesqArrayJointRecord (n : ℕ) := HalfArray n × BesqArrayAdditiveRecord n

/-- The supplied values, with no quotient or unidentified regulator. -/
def besqArrayJointValue {Ω : Type*} {n : ℕ}
    (X W L U : Time → Ω → HalfArray n) (t : Time) (ω : Ω) : BesqArrayJointRecord n :=
  (X t ω,(fun j => L t ω j.1 j.2),(fun j => U t ω j.1 j.2),(fun j => W t ω j.1 j.2))

/-- The joint path has a measurable continuous realization, retaining all
literal supplied values simultaneously almost surely at every time. -/
theorem Section5FilteredArrayEquation.exists_jointRecord
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {n : ℕ} {P : Measure Ω}
    {ℱ : Filtration Time mΩ} {X W L U : Time → Ω → HalfArray n}
    {a : ℝ → ℝ} {b : Level n → ℝ → ℝ}
    (h : Section5FilteredArrayEquation P ℱ X W L U a b) :
    ∃ R : Ω → C(Time,BesqArrayJointRecord n), Measurable R ∧
      (∀ᵐ ω ∂P, ∀ t, R ω t = besqArrayJointValue X W L U t ω) := by
  have hm (t : Time) : Measurable (besqArrayJointValue X W L U t) :=
    ((h.adapted t).measurable.mono (ℱ.le t) le_rfl).prodMk
      ((Measurable.of_eval fun j : Particle n => (measurable_pi_apply j.2).comp
        ((measurable_pi_apply j.1).comp ((h.lower_adapted t).measurable.mono (ℱ.le t) le_rfl))).prodMk
        ((Measurable.of_eval fun j : Particle n => (measurable_pi_apply j.2).comp
          ((measurable_pi_apply j.1).comp ((h.upper_adapted t).measurable.mono (ℱ.le t) le_rfl))).prodMk
          (Measurable.of_eval fun j : Particle n => (measurable_pi_apply j.2).comp
            ((measurable_pi_apply j.1).comp ((h.driver_adapted t).measurable.mono (ℱ.le t) le_rfl)))))
  have hc : ∀ᵐ ω ∂P, Continuous (fun t => besqArrayJointValue X W L U t ω) := by
    filter_upwards [h.geometry,ae_all_iff.mpr (fun j => (h.brownian j).cont)] with ω hg hw
    exact hg.2.1.prodMk ((continuous_pi fun j => (hg.2.2 j).1.2.1).prodMk
      ((continuous_pi fun j => (hg.2.2 j).2.2.1).prodMk (continuous_pi hw)))
  exact exists_measurable_continuous_path_of_eval P _ hm hc



theorem IsReflectedHalfArray.exists_jointRecord
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {P : Measure Ω}
    {X W L U : Time → Ω → HalfArray n}
    {a : ℝ → ℝ} {b : Level n → ℝ → ℝ}
    (h : IsReflectedHalfArray P X W L U a b) :
    ∃ R : Ω → C(Time,BesqArrayJointRecord n), Measurable R ∧
      (∀ᵐ ω ∂P, ∀ t, R ω t = besqArrayJointValue X W L U t ω) :=
  h.filteredArrayEquation.exists_jointRecord

/-- Centering the joint continuous record gives precisely the original
shifted positions and the literal increments of BOTH pushes and the driver. -/
theorem besqArrayJointRecord_shiftCentered_readout
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {P : Measure Ω}
    {X W L U : Time → Ω → HalfArray n} (s : Time)
    {R : Ω → C(Time,BesqArrayJointRecord n)}
    (hR : ∀ᵐ ω ∂P, ∀ t, R ω t=besqArrayJointValue X W L U t ω) :
    ∀ᵐ ω ∂P, ∀ t, shiftCentered s (R ω) t =
      besqArrayJointValue (besqArrayRestartPath X s) (besqArrayRestartDriver W s)
        (besqArrayRestartPush L s) (besqArrayRestartPush U s) t ω := by
  filter_upwards [hR] with ω hr t
  simp only [shiftCentered,recenter_apply,shift_apply,add_zero,hr]
  rfl

/-- A native reference agreeing with the actual restart in positions and
both pushes has exactly the centered joint record law on the original
space. No entrance-time finiteness of pushes is involved. -/
theorem besqArrayJointRecord_restart_law
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {P : Measure Ω}
    {X W L U Y LP UP : Time → Ω → HalfArray n} (s : Time)
    {R S : Ω → C(Time,BesqArrayJointRecord n)}
    (hRm : Measurable R) (hSm : Measurable S)
    (hR : ∀ᵐ ω ∂P, ∀ t, R ω t=besqArrayJointValue X W L U t ω)
    (hS : ∀ᵐ ω ∂P, ∀ t, S ω t=
      besqArrayJointValue Y (besqArrayRestartDriver W s) LP UP t ω)
    (hAgree : ∀ᵐ ω ∂P, ∀ t, Y t ω=X (s+t) ω ∧
      LP t ω=L (s+t) ω-L s ω ∧ UP t ω=U (s+t) ω-U s ω) :
    (P.map R).map (shiftCentered s) = P.map S := by
  rw [Measure.map_map (measurable_shiftCentered s) hRm]
  apply Measure.map_congr
  filter_upwards [besqArrayJointRecord_shiftCentered_readout s hR,hS,hAgree] with ω hr hs ha
  apply ContinuousMap.ext
  intro t
  change shiftCentered s (R ω) t = S ω t
  rw [hr t,hs t]
  obtain ⟨hx,hl,hu⟩ := ha t
  simp only [besqArrayJointValue,besqArrayRestartPath,besqArrayRestartPush,hx,hl,hu,
    Pi.sub_apply]

/-- The same-space initial-Gibbs restart produces a native strong solution
and an exact centered law for its joint positions/pushes/drivers record. -/
theorem IsReflectedHalfArray.besq_deterministicRestart_jointRecord
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n)
    (δ : ℝ) (hδ : 2 ≤ δ) (μ : ClosedChamber n) (hμ : StrictMono μ.val)
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X W L U : Time → Ω → HalfArray n}
    (hRef : IsReflectedHalfArray P X W L U (fun z => 2*z)
      (levelDrift (fun z => 2*z) (fun _ => δ) (besselPhi (δ/2-1)) (fun i => μ.val i/2)))
    (M : Measure (Row n)) [IsProbabilityMeasure M] (hM : M (positiveChamber n)ᶜ=0)
    (hInitial : P.map (X 0)=gibbsLaw hn (fun z => 2*z) (fun _ => δ)
      (besselPhi (δ/2-1)) (fun i => μ.val i/2) M) (s : Time)
    {R : Ω → C(Time,BesqArrayJointRecord n)} (hRm : Measurable R)
    (hR : ∀ᵐ ω ∂P, ∀ t, R ω t=besqArrayJointValue X W L U t ω) :
    ∃ (Y LP UP : Time → Ω → HalfArray n) (S : Ω → C(Time,BesqArrayJointRecord n)),
      Y 0=X s ∧
      IsReflectedHalfArray P Y (besqArrayRestartDriver W s) LP UP (fun z => 2*z)
        (levelDrift (fun z => 2*z) (fun _ => δ) (besselPhi (δ/2-1)) (fun i => μ.val i/2)) ∧
      Measurable S ∧
      (∀ᵐ ω ∂P, ∀ t, S ω t=
        besqArrayJointValue Y (besqArrayRestartDriver W s) LP UP t ω) ∧
      (P.map R).map (shiftCentered s)=P.map S := by
  obtain ⟨Y,LP,UP,h0,hY,ha⟩ :=
    hRef.besq_deterministicRestart_of_initialGibbs_with_regulators hn δ hδ μ hμ M hM hInitial s
  obtain ⟨S,hSm,hS⟩ := hY.exists_jointRecord
  exact ⟨Y,LP,UP,S,h0,hY,hSm,hS,besqArrayJointRecord_restart_law s hRm hSm hR hS ha⟩

end MatrixBMDrift
