module
public import MatrixBMDrift.Section5DegenerateArrayStrongChainUniqueness
public import MatrixBMDrift.Section4LocalTimeArrayContactGeometry
public import InterlacingDiffusions.Stochastic.ReflectedYWContactConsistency
public import InterlacingDiffusions.Stochastic.YamadaWatanabePrefixRestriction

/-! Genuine prefix-only comparisons for the unperturbed half array.
No equation or continuation in the original coefficients is imposed after
the cutoff. All scalar equations retain the original Brownian basis and
both separate Stieltjes regulators. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open LaguerreGeneral.Internal
namespace MatrixBMDrift

/-- A finite artificial bound is used only when the physical wall is absent. -/
def degenerateStoppedWall {Ω : Type*} {n : ℕ} (X : Time → Ω → HalfArray n)
    (wall : Option (ℕ × ℕ)) (outside : Ω → ℝ) (t : Time) (ω : Ω) : ℝ :=
  wall.elim (outside ω) (fun p => arrayAt (X t ω) p.1 p.2)

/-- Actual scalar prefix equations of a half-array, with literal array and
push readouts. The physical walls are the preceding row. Off-prefix values
of the continuous wall extensions are unrestricted. -/
structure DegenerateStoppedArrayPrefix
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {n : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Time → Ω → HalfArray n)
    (hB : ∀ j : Particle n, IsBrownianReal (fun t ω => W t ω j.1 j.2) P)
    (ℱ : Filtration Time mΩ)
    (hBa : ∀ j : Particle n, StronglyAdapted ℱ (fun t ω => W t ω j.1 j.2))
    (hind : ∀ (j : Particle n) s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => W t ω j.1 j.2-W s ω j.1 j.2) inferInstance) (ℱ s) P)
    (a b : ℝ → ℝ) (l u : Ω → ℝ) (cutoff : Ω → Time)
    (X L U : Time → Ω → HalfArray n) where
  lower : Particle n → Ω → C(Time,ℝ)
  upper : Particle n → Ω → C(Time,ℝ)
  equation : ∀ j : Particle n, ReflectedPrefixEquation P (fun t ω => W t ω j.1 j.2)
    (hB j) ℱ (hBa j) (hind j) (fun z => Real.sqrt (2*a z))
    (degenerateArrayDrift a b j.1) (lower j) (upper j) cutoff
  path_eq : ∀ᵐ ω ∂P, ∀ t ≤ cutoff ω, ∀ j : Particle n, (equation j).path t ω=X t ω j.1 j.2
  push_eq : ∀ᵐ ω ∂P, ∀ t ≤ cutoff ω, ∀ j : Particle n,
    (equation j).lowerPush ω t=L t ω j.1 j.2 ∧ (equation j).upperPush ω t=U t ω j.1 j.2
  lower_eq : ∀ᵐ ω ∂P, ∀ t ≤ cutoff ω, ∀ j : Particle n,
    lower j ω t=degenerateStoppedWall X (lowerNeighbor j) l t ω
  upper_eq : ∀ᵐ ω ∂P, ∀ t ≤ cutoff ω, ∀ j : Particle n,
    upper j ω t=degenerateStoppedWall X (upperNeighbor j) u t ω
  positive : ∀ᵐ ω ∂P, ∀ t ≤ cutoff ω, ∀ j : Particle n, 0<X t ω j.1 j.2
  bounds : ∀ᵐ ω ∂P, ∀ t ≤ cutoff ω, ∀ j : Particle n, l ω<X t ω j.1 j.2 ∧ X t ω j.1 j.2<u ω

private theorem degenerateStoppedWall_separated {Ω : Type*} {n : ℕ}
    {X : Time → Ω → HalfArray n} {l u : Ω → ℝ} (hlu : ∀ ω, l ω<u ω) (t : Time) (ω : Ω)
    (hg : InHalfArray (X t ω))
    (hb : ∀ j : Particle n, l ω<X t ω j.1 j.2 ∧ X t ω j.1 j.2<u ω) (j : Particle n) :
    degenerateStoppedWall X (lowerNeighbor j) l t ω <
      degenerateStoppedWall X (upperNeighbor j) u t ω := by
  cases hl : lowerNeighbor j with
  | none =>
    cases hu : upperNeighbor j with
    | none => exact hlu ω
    | some p =>
      obtain ⟨k,hk,_⟩ := upperNeighbor_particle_exists j p hu
      simp only [degenerateStoppedWall,hu,hl,Option.elim_none,Option.elim_some]
      rw [hk,arrayAt_particle]
      exact (hb k).1
  | some p =>
    cases hu : upperNeighbor j with
    | none =>
      obtain ⟨k,hk,_⟩ := lowerNeighbor_particle_exists j p hl
      simp only [degenerateStoppedWall,hu,hl,Option.elim_none,Option.elim_some]
      rw [hk,arrayAt_particle]
      exact (hb k).2
    | some q => exact halfArray_lowerNeighbor_lt_upperNeighbor hg j hl hu

/-- Two genuine stopped half-array equations on the same original basis
agree through their common raw closed-exit clock, including BOTH pushes.
The competitor need not solve any equation after that clock. -/
theorem degenerateStoppedArrayPrefix_path_push_unique
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {W : Time → Ω → HalfArray n}
    {hB : ∀ j : Particle n, IsBrownianReal (fun t ω => W t ω j.1 j.2) P}
    {ℱ : Filtration Time mΩ}
    {hBa : ∀ j : Particle n, StronglyAdapted ℱ (fun t ω => W t ω j.1 j.2)}
    {hind : ∀ (j : Particle n) s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => W t ω j.1 j.2-W s ω j.1 j.2) inferInstance) (ℱ s) P}
    {a b : ℝ → ℝ} (hYW : YamadaWatanabe a b)
    (hYWD : YamadaWatanabe a (fun z => deriv a z-b z))
    {l u : Ω → ℝ} (hlu : ∀ ω, l ω<u ω) {q : Time → Ω → ℝ} {T : Time}
    (hqa : StronglyAdapted ℱ q) (hqc : ∀ᵐ ω ∂P, Continuous (fun t => q t ω))
    {X Y L U L' U' : Time → Ω → HalfArray n}
    (S : DegenerateStoppedArrayPrefix P W hB ℱ hBa hind a b l u (boundedClosedExitTime q T) X L U)
    (R : DegenerateStoppedArrayPrefix P W hB ℱ hBa hind a b l u (boundedClosedExitTime q T) Y L' U')
    (hGeometry : ∀ᵐ ω ∂P, ∀ t ≤ boundedClosedExitTime q T ω, InHalfArray (X t ω))
    (h0 : X 0 =ᵐ[P] Y 0) :
    ∀ᵐ ω ∂P, ∀ t ≤ boundedClosedExitTime q T ω,
      X t ω=Y t ω ∧ L t ω=L' t ω ∧ U t ω=U' t ω := by
  let cut := boundedClosedExitTime q T
  have hRow (k : ℕ) : ∀ j : Particle n, j.1.val=k →
      ∀ᵐ ω ∂P, ∀ t ≤ cut ω,
        X t ω j.1 j.2=Y t ω j.1 j.2 ∧
        L t ω j.1 j.2=L' t ω j.1 j.2 ∧ U t ω j.1 j.2=U' t ω j.1 j.2 := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro j hj
      have hLower (p : ℕ × ℕ) (hp : lowerNeighbor j=some p) :
          ∀ᵐ ω ∂P, ∀ t ≤ cut ω, arrayAt (X t ω) p.1 p.2=arrayAt (Y t ω) p.1 p.2 := by
        obtain ⟨v,hv,hvk⟩ := lowerNeighbor_particle_exists j p hp
        have hh := ih v.1.val (hj ▸ hvk) v rfl
        filter_upwards [hh] with ω he t ht
        rw [hv,arrayAt_particle,arrayAt_particle]
        exact (he t ht).1
      have hUpper (p : ℕ × ℕ) (hp : upperNeighbor j=some p) :
          ∀ᵐ ω ∂P, ∀ t ≤ cut ω, arrayAt (X t ω) p.1 p.2=arrayAt (Y t ω) p.1 p.2 := by
        obtain ⟨v,hv,hvk⟩ := upperNeighbor_particle_exists j p hp
        have hh := ih v.1.val (hj ▸ hvk) v rfl
        filter_upwards [hh] with ω he t ht
        rw [hv,arrayAt_particle,arrayAt_particle]
        exact (he t ht).1
      have hWallL : ∀ᵐ ω ∂P, ∀ t ≤ cut ω, R.lower j ω t=S.lower j ω t := by
        have he : ∀ᵐ ω ∂P, ∀ t ≤ cut ω,
            degenerateStoppedWall X (lowerNeighbor j) l t ω=
              degenerateStoppedWall Y (lowerNeighbor j) l t ω := by
          cases hp : lowerNeighbor j with
          | none => exact ae_of_all _ fun _ _ _ => rfl
          | some p => exact hLower p hp
        filter_upwards [he,S.lower_eq,R.lower_eq] with ω he hs hr t ht
        exact (hr t ht j).trans ((he t ht).symm.trans (hs t ht j).symm)
      have hWallU : ∀ᵐ ω ∂P, ∀ t ≤ cut ω, R.upper j ω t=S.upper j ω t := by
        have he : ∀ᵐ ω ∂P, ∀ t ≤ cut ω,
            degenerateStoppedWall X (upperNeighbor j) u t ω=
              degenerateStoppedWall Y (upperNeighbor j) u t ω := by
          cases hp : upperNeighbor j with
          | none => exact ae_of_all _ fun _ _ _ => rfl
          | some p => exact hUpper p hp
        filter_upwards [he,S.upper_eq,R.upper_eq] with ω he hs hr t ht
        exact (hr t ht j).trans ((he t ht).symm.trans (hs t ht j).symm)
      let R' := (R.equation j).restrictPrefix cut (ae_of_all _ fun _ => le_rfl)
        (S.lower j) (S.upper j) hWallL hWallU
      have hYWj : YamadaWatanabe a (degenerateArrayDrift a b j.1) := by
        by_cases he : j.1.val%2=0
        · have hd : degenerateArrayDrift a b j.1=b := by funext z; simp [degenerateArrayDrift,he]
          rw [hd]
          exact hYW
        · have hd : degenerateArrayDrift a b j.1=(fun z => deriv a z-b z) := by
            funext z; simp [degenerateArrayDrift,he]
          rw [hd]
          exact hYWD
      obtain ⟨ρ,C,_,_,hρ,hLip,hNoise⟩ := hYWj.pinnedCompatibility
      have hSep : ∀ᵐ ω ∂P, ∀ t ≤ cut ω, S.lower j ω t<S.upper j ω t := by
        filter_upwards [hGeometry,S.bounds,S.lower_eq,S.upper_eq] with ω hg hb hl hu t ht
        rw [hl t ht j,hu t ht j]
        exact degenerateStoppedWall_separated hlu t ω (hg t ht) (hb t ht) j
      have hsD : ∀ᵐ ω ∂P, ∀ t ≤ cut ω, (S.equation j).path t ω∈Ioi (0:ℝ) := by
        filter_upwards [S.path_eq,S.positive] with ω hp hg t ht
        rw [hp t ht j]
        exact hg t ht j
      have hrD : ∀ᵐ ω ∂P, ∀ t ≤ cut ω, R'.path t ω∈Ioi (0:ℝ) := by
        filter_upwards [R.path_eq,R.positive] with ω hp hg t ht
        change (R.equation j).path t ω∈Ioi (0:ℝ)
        rw [hp t ht j]
        exact hg t ht j
      have hStart : (S.equation j).path 0 =ᵐ[P] R'.path 0 := by
        filter_upwards [S.path_eq,R.path_eq,h0] with ω hs hr he
        exact (hs 0 bot_le j).trans ((congrArg (fun x => x j.1 j.2) he).trans (hr 0 bot_le j).symm)
      have hCompare := (S.equation j).path_push_unique_of_contact R' hqa hqc hρ 2
        (fun x hx y hy _ => hNoise x hx y hy) hsD hrD C hLip hStart hSep
      filter_upwards [hCompare,S.path_eq,R.path_eq,S.push_eq,R.push_eq] with ω hc hs hr hsl hrl t ht
      have hh := hc t ht
      exact ⟨(hs t ht j).symm.trans (hh.1.trans (hr t ht j)),
        (hsl t ht j).1.symm.trans (hh.2.1.trans (hrl t ht j).1),
        (hsl t ht j).2.symm.trans (hh.2.2.trans (hrl t ht j).2)⟩
  filter_upwards [ae_all_iff.mpr (fun j : Particle n => hRow j.1.val j rfl)] with ω hh t ht
  exact ⟨funext fun k => funext fun i => (hh ⟨k,i⟩ t ht).1,
    funext fun k => funext fun i => (hh ⟨k,i⟩ t ht).2.1,
    funext fun k => funext fun i => (hh ⟨k,i⟩ t ht).2.2⟩

end MatrixBMDrift
