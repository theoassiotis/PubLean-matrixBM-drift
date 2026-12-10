module

public import MatrixBMDrift.Section4StrongBesqArrayInputs
public import MatrixBMDrift.HalfArrayPosterior

/-! Finite causal row recursion on the original probability space.  The
row-law predicate and the adjacent reflected certificate remain explicit,
so the induction does not identify different parity-dependent densities. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open InterlacingDiffusions InterlacingDiffusions.Multilevel

namespace MatrixBMDrift

/-- The data retained at each completed native row.  The full-path factor
uses only the original initial rows below it and its driver prefix. -/
structure Section4CausalRowState {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (ℱ : Filtration Time mΩ)
    (ξ : ∀ j, Ω → HalfArrayRow j)
    (noise : ∀ j, Ω → Time → HalfArrayRow j)
    (Law : ∀ j, (Time → Ω → HalfArrayRow j) → Prop) (j : ℕ) where
  path : Time → Ω → HalfArrayRow j
  lowerPush : Time → Ω → HalfArrayRow j
  upperPush : Time → Ω → HalfArrayRow j
  initial : path 0 = ξ j
  adapted : StronglyAdapted ℱ path
  lowerPush_adapted : StronglyAdapted ℱ lowerPush
  upperPush_adapted : StronglyAdapted ℱ upperPush
  continuous_positive : ∀ᵐ ω ∂P,
    Continuous (fun t => path t ω) ∧ ∀ t, path t ω ∈ positiveChamber ((j+2)/2)
  lowerPush_continuous : ∀ᵐ ω ∂P, Continuous (fun t => lowerPush t ω)
  upperPush_continuous : ∀ᵐ ω ∂P, Continuous (fun t => upperPush t ω)
  law : Law j path
  factor : ∃ read : (HalfArrayRow j × LowerRows HalfArrayRow j) ×
      DriverPrefix (fun k => Time → HalfArrayRow k) j → Time → HalfArrayRow j,
    Measurable read ∧
    (fun ω => read ((ξ j ω,lowerRowsAt (fun k _ => ξ k) 0 j ω),
      driverPrefixAt noise j ω)) =ᵐ[P] fun ω t => path t ω

/-- A completed row's local causal readout extends the lower causal
prefix. This is the factor required by the next Gibbs autonomy step. -/
theorem Section4CausalRowState.next_factor
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {ℱ : Filtration Time mΩ}
    {ξ : ∀ j, Ω → HalfArrayRow j}
    {noise : ∀ j, Ω → Time → HalfArrayRow j}
    {Law : ∀ j, (Time → Ω → HalfArrayRow j) → Prop} {j : ℕ}
    (S : Section4CausalRowState P ℱ ξ noise Law j)
    (upper : Time → Ω → HalfArrayRow (j+1))
    (readUpper : (Time → HalfArrayRow j) ×
      (HalfArrayRow (j+1) × (Time → HalfArrayRow (j+1))) → Time → HalfArrayRow (j+1))
    (hReadUpper : Measurable readUpper)
    (hUpper : (fun ω => readUpper ((fun t => S.path t ω),ξ (j+1) ω,noise (j+1) ω)) =ᵐ[P]
      fun ω t => upper t ω) :
    ∃ read : (HalfArrayRow (j+1) × LowerRows HalfArrayRow (j+1)) ×
        DriverPrefix (fun k => Time → HalfArrayRow k) (j+1) → Time → HalfArrayRow (j+1),
      Measurable read ∧
      (fun ω => read ((ξ (j+1) ω,lowerRowsAt (fun k _ => ξ k) 0 (j+1) ω),
        driverPrefixAt noise (j+1) ω)) =ᵐ[P] fun ω t => upper t ω := by
  obtain ⟨readLower,hReadLower,hLower⟩ := S.factor
  exact adjacent_full_path_factor P ξ noise j (fun ω t => S.path t ω)
    (fun ω t => upper t ω) readLower hReadLower hLower readUpper hReadUpper hUpper

/-- The scalar bottom readout is already a causal prefix factor. -/
theorem section4CausalRow_bottom_factor
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (ξ : ∀ j, Ω → HalfArrayRow j)
    (noise : ∀ j, Ω → Time → HalfArrayRow j)
    (X : Time → Ω → HalfArrayRow 0)
    (g : HalfArrayRow 0 × (Time → HalfArrayRow 0) → Time → HalfArrayRow 0)
    (hg : Measurable g)
    (hX : (fun ω => g (ξ 0 ω,noise 0 ω)) =ᵐ[P] fun ω t => X t ω) :
    ∃ read : (HalfArrayRow 0 × LowerRows HalfArrayRow 0) ×
        DriverPrefix (fun k => Time → HalfArrayRow k) 0 → Time → HalfArrayRow 0,
      Measurable read ∧
      (fun ω => read ((ξ 0 ω,lowerRowsAt (fun k _ => ξ k) 0 0 ω),
        driverPrefixAt noise 0 ω)) =ᵐ[P] fun ω t => X t ω := by
  exact ⟨fun p => g (p.1.1,p.2),hg.comp (measurable_fst.fst.prodMk measurable_snd),hX⟩

/-- A dependent finite sequence with its actual adjacent certificates.
This is ordinary finite recursion; no extension of the probability space
or replacement of the original random input is involved. -/
theorem exists_section4FiniteRowChain
    {State : ℕ → Type*}
    (Bottom : State 0 → Prop)
    (Local : ∀ j, State j → State (j+1) → Prop)
    (N : ℕ)
    (hBottom : ∃ s : State 0, Bottom s)
    (hStep : ∀ j, j < N → ∀ s : State j, ∃ u : State (j+1), Local j s u) :
    ∃ rows : ∀ j : Fin (N+1), State j.val,
      Bottom (rows ⟨0,Nat.zero_lt_succ N⟩) ∧
      ∀ j : Fin N, Local j.val (rows j.castSucc) (rows j.succ) := by
  classical
  induction N with
  | zero =>
      obtain ⟨s,hs⟩ := hBottom
      refine ⟨fun j => Fin.cases (motive := fun i => State i.val) s (fun i => Fin.elim0 i) j,?_,?_⟩
      · simpa using hs
      · intro j
        exact Fin.elim0 j
  | succ N ih =>
      obtain ⟨rows,hBase,hLocal⟩ := ih (fun j hj => hStep j (by omega))
      obtain ⟨u,hu⟩ := hStep N (Nat.lt_succ_self N) (rows (Fin.last N))
      let rows' : ∀ j : Fin (N+2), State j.val :=
        fun j => Fin.lastCases (motive := fun i => State i.val) u rows j
      refine ⟨rows',?_,?_⟩
      · change Bottom (rows' (Fin.castSucc (0 : Fin (N+1))))
        have hz : rows' (Fin.castSucc (0 : Fin (N+1))) = rows 0 :=
          Fin.lastCases_castSucc _
        rw [hz]
        simpa using hBase
      · intro j
        refine Fin.lastCases (motive := fun i =>
          Local i.val (rows' i.castSucc) (rows' i.succ)) ?_ (fun i => ?_) j
        · simpa only [rows',Fin.lastCases_castSucc,Fin.lastCases_last,
            Fin.val_last,Fin.succ_last] using hu
        · simpa only [rows',Fin.lastCases_castSucc,Fin.succ_castSucc,Fin.val_castSucc] using hLocal i

/-- The causal-state specialization used for alternating original BESQ
rows. All state fields, including exact initial values and raw adapted
pushes, are retained by the finite recursion. -/
theorem exists_section4CausalRowChain
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (ℱ : Filtration Time mΩ)
    (ξ : ∀ j, Ω → HalfArrayRow j)
    (noise : ∀ j, Ω → Time → HalfArrayRow j)
    (Law : ∀ j, (Time → Ω → HalfArrayRow j) → Prop)
    (Bottom : Section4CausalRowState P ℱ ξ noise Law 0 → Prop)
    (Local : ∀ j, Section4CausalRowState P ℱ ξ noise Law j →
      Section4CausalRowState P ℱ ξ noise Law (j+1) → Prop)
    (N : ℕ)
    (hBottom : ∃ s : Section4CausalRowState P ℱ ξ noise Law 0, Bottom s)
    (hStep : ∀ j, j<N → ∀ s : Section4CausalRowState P ℱ ξ noise Law j,
      ∃ u : Section4CausalRowState P ℱ ξ noise Law (j+1), Local j s u) :
    ∃ rows : ∀ j : Fin (N+1), Section4CausalRowState P ℱ ξ noise Law j.val,
      Bottom (rows ⟨0,Nat.zero_lt_succ N⟩) ∧
      ∀ j : Fin N, Local j.val (rows j.castSucc) (rows j.succ) :=
  exists_section4FiniteRowChain Bottom Local N hBottom hStep

end MatrixBMDrift
