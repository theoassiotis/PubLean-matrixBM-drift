module

public import MatrixBMDrift.Section4StrongBesqBasis
public import MatrixBMDrift.Section4ArrayRowGeometry

/-! Reassemble the native finite rows, original pushes and original
Brownian driver into the receiving reflected half-array predicate. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory

namespace MatrixBMDrift

/-- Reassemble native row-indexed records without changing any coordinate. -/
def section4AssembleRows {Ω : Type*} {n : ℕ}
    (R : ∀ k : Level n, Time → Ω → Row (rowWidth k))
    (t : Time) (ω : Ω) : HalfArray n := fun k => R k t ω

@[simp] theorem section4AssembleRows_apply {Ω : Type*} {n : ℕ}
    (R : ∀ k : Level n, Time → Ω → Row (rowWidth k))
    (t : Time) (ω : Ω) (k : Level n) : section4AssembleRows R t ω k = R k t ω := rfl

/-- Native rows with exact initial labels and raw global adaptation give
the literal original-space reflected array, including both named pushes. -/
theorem section4StrongBesqAssembly
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Ω → HalfArray n) (W : Time → Ω → HalfArray n)
    (hZ : Measurable Z) (hW : ∀ t, Measurable (W t))
    (hB : ∀ j : Particle n, IsBrownianReal (fun t ω => W t ω j.1 j.2) P)
    (hInd : iIndepFun (fun j : Particle n => fun ω t => W t ω j.1 j.2) P)
    (hFresh : IndepFun Z (fun ω t => W t ω) P)
    (a : ℝ → ℝ) (b : Level n → ℝ → ℝ)
    (R L U : ∀ k : Level n, Time → Ω → Row (rowWidth k))
    (hInitial : ∀ k, R k 0 = fun ω => Z ω k)
    (hRa : ∀ k, StronglyAdapted (halfArrayDriverFiltration W Z hW hZ) (R k))
    (hLa : ∀ k, StronglyAdapted (halfArrayDriverFiltration W Z hW hZ) (L k))
    (hUa : ∀ k, StronglyAdapted (halfArrayDriverFiltration W Z hW hZ) (U k))
    (hContinuous : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t => R k t ω))
    (hPositive : ∀ k, ∀ᵐ ω ∂P, ∀ t, R k t ω ∈ positiveChamber (rowWidth k))
    (hBounds : ∀ᵐ ω ∂P, ∀ (t : Time) (j : Particle n),
      (∀ v ∈ lowerNeighbor j, arrayAt (section4AssembleRows R t ω) v.1 v.2 ≤ R j.1 t ω j.2) ∧
      (∀ v ∈ upperNeighbor j, R j.1 t ω j.2 ≤ arrayAt (section4AssembleRows R t ω) v.1 v.2))
    (hRegulators : ∀ᵐ ω ∂P, ∀ j : Particle n,
      IsWallRegulator (fun t => R j.1 t ω j.2)
        ((lowerNeighbor j).map fun v t => arrayAt (section4AssembleRows R t ω) v.1 v.2)
        (fun t => L j.1 t ω j.2) ∧
      IsWallRegulator (fun t => R j.1 t ω j.2)
        ((upperNeighbor j).map fun v t => arrayAt (section4AssembleRows R t ω) v.1 v.2)
        (fun t => U j.1 t ω j.2))
    (hIto : ∀ (j : Particle n) (t : Time),
      TendstoInMeasure P
        (fun m => itoSum (fun s ω => Real.sqrt (2*a (R j.1 s ω j.2)))
          (fun s ω => W s ω j.1 j.2) t m) atTop
        (fun ω => R j.1 t ω j.2-R j.1 0 ω j.2-
          (∫ s in (0 : ℝ)..(t : ℝ), b j.1 (R j.1 s.toNNReal ω j.2))-
          L j.1 t ω j.2+U j.1 t ω j.2)) :
    section4AssembleRows R 0 = Z ∧
      IsReflectedHalfArray P (section4AssembleRows R) W
        (section4AssembleRows L) (section4AssembleRows U) a b := by
  have hInit : section4AssembleRows R 0 = Z := by
    funext ω k
    exact congrFun (hInitial k) ω
  have hAdapt (t : Time) :
      Measurable[(halfArrayDriverFiltration W Z hW hZ) t] (section4AssembleRows R t) ∧
      Measurable[(halfArrayDriverFiltration W Z hW hZ) t] (section4AssembleRows L t) ∧
      Measurable[(halfArrayDriverFiltration W Z hW hZ) t] (section4AssembleRows U t) := by
    let : MeasurableSpace Ω := (halfArrayDriverFiltration W Z hW hZ) t
    exact ⟨Measurable.of_eval fun k => (hRa k t).measurable,
      Measurable.of_eval fun k => (hLa k t).measurable,
      Measurable.of_eval fun k => (hUa k t).measurable⟩
  refine ⟨hInit, inferInstance, hW, hInit.symm ▸ hZ, hB, hInd, ?_, ?_, ?_, hIto⟩
  · rwa [hInit]
  · intro t
    rw [hInit]
    exact hAdapt t
  · filter_upwards [ae_all_iff.mpr hContinuous, ae_all_iff.mpr hPositive,
      hBounds,hRegulators] with ω hContinuous hPositive hBounds hRegulators
    refine ⟨fun t => ⟨fun k => hPositive k t,hBounds t⟩,
      continuous_pi fun k => hContinuous k,?_⟩
    exact hRegulators

/-- A local reflected-row certificate gives literal original-particle
bounds and regulators once its two finite neighbors have been identified. -/
theorem section4StrongBesq_local_reflected_geometry
    {Ω : Type*} [MeasurableSpace Ω] {n k l m r : ℕ}
    {P : Measure Ω} {X W Kplus Kminus : Time → Ω → HalfArray n}
    {a β : ℝ → ℝ}
    (hk : k < 2*n-1) (hl : l < 2*n-1)
    (hu : (k+2)/2 = m) (hd : (l+2)/2 = r)
    (walls : InterlacingDiffusions.Stochastic.InterlacingWallIndices (Fin m) (Fin r))
    (hLocal : IsReflectedAbove P (section4Row X l hd) (section4Row X k hu)
      (section4Row W k hu) (section4Row Kplus k hu) (section4Row Kminus k hu)
      a β walls.lower walls.upper)
    (hLower : ∀ i, lowerNeighbor (section4Particle hk hu i) = (walls.lower i).map (fun j => (l,j.val)))
    (hUpper : ∀ i, upperNeighbor (section4Particle hk hu i) = (walls.upper i).map (fun j => (l,j.val))) :
    ∀ᵐ ω ∂P, ∀ i : Fin m,
      (∀ v ∈ lowerNeighbor (section4Particle hk hu i), ∀ t,
        arrayAt (X t ω) v.1 v.2 ≤ X t ω (section4Particle hk hu i).1 (section4Particle hk hu i).2) ∧
      (∀ v ∈ upperNeighbor (section4Particle hk hu i), ∀ t,
        X t ω (section4Particle hk hu i).1 (section4Particle hk hu i).2 ≤ arrayAt (X t ω) v.1 v.2) ∧
      IsRegulator (section4Particle hk hu i) (lowerNeighbor (section4Particle hk hu i))
        (fun t => X t ω) (fun t => Kplus t ω (section4Particle hk hu i).1 (section4Particle hk hu i).2) ∧
      IsRegulator (section4Particle hk hu i) (upperNeighbor (section4Particle hk hu i))
        (fun t => X t ω) (fun t => Kminus t ω (section4Particle hk hu i).1 (section4Particle hk hu i).2) := by
  obtain ⟨_,_,_,_,_,_,hGeometry,_⟩ := hLocal
  filter_upwards [hGeometry] with ω hGeometry i
  have h := hGeometry.2.2 i
  refine ⟨?_,?_,?_,?_⟩
  · rw [hLower i]
    intro v hv t
    obtain ⟨j,hj,rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_def.mp hv)
    have hb := h.1 j (Option.mem_def.mpr hj) t
    rwa [section4Row_apply X hk hu,section4Row_eq_arrayAt X hl hd] at hb
  · rw [hUpper i]
    intro v hv t
    obtain ⟨j,hj,rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_def.mp hv)
    have hb := h.2.1 j (Option.mem_def.mpr hj) t
    rwa [section4Row_apply X hk hu,section4Row_eq_arrayAt X hl hd] at hb
  · have hK := h.2.2.1
    rw [← section4_neighbor_wall X hl hd ω _ _ (hLower i)] at hK
    simpa only [IsRegulator, section4Row_apply X hk hu, section4Row_apply Kplus hk hu] using hK
  · have hK := h.2.2.2
    rw [← section4_neighbor_wall X hl hd ω _ _ (hUpper i)] at hK
    simpa only [IsRegulator, section4Row_apply X hk hu, section4Row_apply Kminus hk hu] using hK

/-- The same local certificate retains the literal original particle's
Itô sums and both original push coordinates. -/
theorem section4StrongBesq_local_reflected_ito
    {Ω : Type*} [MeasurableSpace Ω] {n k l m r : ℕ}
    {P : Measure Ω} {X W Kplus Kminus : Time → Ω → HalfArray n}
    {a β : ℝ → ℝ}
    (hk : k < 2*n-1) (hu : (k+2)/2 = m) (hd : (l+2)/2 = r)
    (walls : InterlacingDiffusions.Stochastic.InterlacingWallIndices (Fin m) (Fin r))
    (hLocal : IsReflectedAbove P (section4Row X l hd) (section4Row X k hu)
      (section4Row W k hu) (section4Row Kplus k hu) (section4Row Kminus k hu)
      a β walls.lower walls.upper) (i : Fin m) (t : Time) :
    let j := section4Particle hk hu i
    let x := fun s ω => X s ω j.1 j.2
    TendstoInMeasure P
      (fun q => itoSum (fun s ω => Real.sqrt (2*a (x s ω))) (fun s ω => W s ω j.1 j.2) t q) atTop
      (fun ω => x t ω-x 0 ω-(∫ s in (0 : ℝ)..(t : ℝ), β (x s.toNNReal ω))-
        Kplus t ω j.1 j.2+Kminus t ω j.1 j.2) := by
  obtain ⟨_,_,_,_,_,_,_,hIto⟩ := hLocal
  simpa only [section4Row_apply X hk hu,section4Row_apply W hk hu,
    section4Row_apply Kplus hk hu,section4Row_apply Kminus hk hu] using hIto i t

/-- Every genuine particle is either on the bottom row, on an equal
upper row, or on an unequal upper row, with the literal finite indices. -/
theorem section4StrongBesq_particle_cases {n : ℕ} (hn : 0 < n) (j : Particle n) :
    (∃ i : Fin 1, j = section4Particle (by omega : 0 < 2*n-1) (halfArrayRow_width_even 0) i) ∨
    (∃ (m : ℕ) (hm : m+1 < n) (i : Fin (m+1)),
      j = section4Particle (by omega : 2*m+1 < 2*n-1) (halfArrayRow_width_odd m) i) ∨
    (∃ (m : ℕ) (hm : m+1 < n) (i : Fin (m+2)),
      j = section4Particle (by omega : 2*m+2 < 2*n-1) (halfArrayRow_width_even (m+1)) i) := by
  rcases j with ⟨⟨k,hk⟩,i⟩
  by_cases h0 : k = 0
  · subst k
    exact Or.inl ⟨⟨i.val,by simpa only [rowWidth] using i.isLt⟩,rfl⟩
  · by_cases heven : k % 2 = 0
    · obtain ⟨m,rfl⟩ : ∃ m, k = 2*m+2 := ⟨(k-2)/2,by omega⟩
      have hm : m+1 < n := by omega
      exact Or.inr (Or.inr ⟨m,hm,⟨i.val,by have := i.isLt; simp only [rowWidth] at this; omega⟩,rfl⟩)
    · obtain ⟨m,rfl⟩ : ∃ m, k = 2*m+1 := ⟨k/2,by omega⟩
      have hm : m+1 < n := by omega
      exact Or.inr (Or.inl ⟨m,hm,⟨i.val,by have := i.isLt; simp only [rowWidth] at this; omega⟩,rfl⟩)

/-- The original-space equation, incidence and both regulators for one
literal finite-array particle. -/
def Section4StrongParticleData {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (P : Measure Ω) (X W Kplus Kminus : Time → Ω → HalfArray n)
    (a : ℝ → ℝ) (b : Level n → ℝ → ℝ) (j : Particle n) : Prop :=
  (∀ᵐ ω ∂P,
    (∀ v ∈ lowerNeighbor j, ∀ t, arrayAt (X t ω) v.1 v.2 ≤ X t ω j.1 j.2) ∧
    (∀ v ∈ upperNeighbor j, ∀ t, X t ω j.1 j.2 ≤ arrayAt (X t ω) v.1 v.2) ∧
    IsRegulator j (lowerNeighbor j) (fun t => X t ω) (fun t => Kplus t ω j.1 j.2) ∧
    IsRegulator j (upperNeighbor j) (fun t => X t ω) (fun t => Kminus t ω j.1 j.2)) ∧
  ∀ t : Time,
    TendstoInMeasure P
      (fun q => itoSum (fun s ω => Real.sqrt (2*a (X s ω j.1 j.2)))
        (fun s ω => W s ω j.1 j.2) t q) atTop
      (fun ω => X t ω j.1 j.2-X 0 ω j.1 j.2-
        (∫ s in (0 : ℝ)..(t : ℝ), b j.1 (X s.toNNReal ω j.1 j.2))-
        Kplus t ω j.1 j.2+Kminus t ω j.1 j.2)

/-- The preserved bottom and adjacent certificates cover every actual
particle and retain its original equation and named pushes. -/
theorem section4StrongBesq_particleData_of_local_reflected
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n)
    (P : Measure Ω) (X W Kplus Kminus : Time → Ω → HalfArray n)
    (a : ℝ → ℝ) (b : Level n → ℝ → ℝ)
    (hEqual : ∀ (m : ℕ) (hm : m+1 < n),
      IsReflectedAbove P (section4Row X (2*m) (halfArrayRow_width_even m))
        (section4Row X (2*m+1) (halfArrayRow_width_odd m))
        (section4Row W (2*m+1) (halfArrayRow_width_odd m))
        (section4Row Kplus (2*m+1) (halfArrayRow_width_odd m))
        (section4Row Kminus (2*m+1) (halfArrayRow_width_odd m))
        a (b ⟨2*m+1,by omega⟩)
        (InterlacingDiffusions.Stochastic.InterlacingWallIndices.equal (m+1)).lower
        (InterlacingDiffusions.Stochastic.InterlacingWallIndices.equal (m+1)).upper)
    (hUnequal : ∀ (m : ℕ) (hm : m+1 < n),
      IsReflectedAbove P (section4Row X (2*m+1) (halfArrayRow_width_odd m))
        (section4Row X (2*m+2) (halfArrayRow_width_even (m+1)))
        (section4Row W (2*m+2) (halfArrayRow_width_even (m+1)))
        (section4Row Kplus (2*m+2) (halfArrayRow_width_even (m+1)))
        (section4Row Kminus (2*m+2) (halfArrayRow_width_even (m+1)))
        a (b ⟨2*m+2,by omega⟩)
        (InterlacingDiffusions.Stochastic.InterlacingWallIndices.unequal (m+1)).lower
        (InterlacingDiffusions.Stochastic.InterlacingWallIndices.unequal (m+1)).upper)
    (hBottomZero : ∀ᵐ ω ∂P, ∀ (t : Time) (i : Fin 1),
      section4Row Kplus 0 (halfArrayRow_width_even 0) t ω i = 0 ∧
      section4Row Kminus 0 (halfArrayRow_width_even 0) t ω i = 0)
    (hBottomIto : ∀ (i : Fin 1) (t : Time),
      let j := section4Particle (by omega : 0 < 2*n-1) (halfArrayRow_width_even 0) i
      TendstoInMeasure P
        (fun q => itoSum (fun s ω => Real.sqrt (2*a (X s ω j.1 j.2)))
          (fun s ω => W s ω j.1 j.2) t q) atTop
        (fun ω => X t ω j.1 j.2-X 0 ω j.1 j.2-
          (∫ s in (0 : ℝ)..(t : ℝ), b j.1 (X s.toNNReal ω j.1 j.2))-
          Kplus t ω j.1 j.2+Kminus t ω j.1 j.2)) :
    ∀ j : Particle n, Section4StrongParticleData P X W Kplus Kminus a b j := by
  intro j
  rcases section4StrongBesq_particle_cases hn j with ⟨i,rfl⟩ | ⟨m,hm,i,rfl⟩ | ⟨m,hm,i,rfl⟩
  · refine ⟨?_,hBottomIto i⟩
    filter_upwards [hBottomZero] with ω hZero
    have hL : (fun t => Kplus t ω
        (section4Particle (by omega : 0 < 2*n-1) (halfArrayRow_width_even 0) i).1
        (section4Particle (by omega : 0 < 2*n-1) (halfArrayRow_width_even 0) i).2) = fun _ => 0 := by
      funext t
      simpa only [section4Row_apply Kplus (by omega) (halfArrayRow_width_even 0)] using (hZero t i).1
    have hU : (fun t => Kminus t ω
        (section4Particle (by omega : 0 < 2*n-1) (halfArrayRow_width_even 0) i).1
        (section4Particle (by omega : 0 < 2*n-1) (halfArrayRow_width_even 0) i).2) = fun _ => 0 := by
      funext t
      simpa only [section4Row_apply Kminus (by omega) (halfArrayRow_width_even 0)] using (hZero t i).2
    have hNL : lowerNeighbor (section4Particle (by omega : 0 < 2*n-1) (halfArrayRow_width_even 0) i) = none := by
      simp [lowerNeighbor,section4Particle]
    have hNU : upperNeighbor (section4Particle (by omega : 0 < 2*n-1) (halfArrayRow_width_even 0) i) = none := by
      simp [upperNeighbor,section4Particle]
    rw [hNL,hNU]
    refine ⟨by simp,by simp,?_,?_⟩
    · unfold IsRegulator
      rw [hL]
      simp only [Option.map_none]
      exact ⟨rfl,continuous_const,monotone_const,by simp,by simp⟩
    · unfold IsRegulator
      rw [hU]
      simp only [Option.map_none]
      exact ⟨rfl,continuous_const,monotone_const,by simp,by simp⟩
  · refine ⟨?_,?_⟩
    · exact (section4StrongBesq_local_reflected_geometry (by omega) (by omega)
        (halfArrayRow_width_odd m) (halfArrayRow_width_even m)
        (InterlacingDiffusions.Stochastic.InterlacingWallIndices.equal (m+1)) (hEqual m hm)
        (section4_equal_lowerNeighbor hm) (section4_equal_upperNeighbor hm)).mono fun _ h => h i
    · exact section4StrongBesq_local_reflected_ito (by omega) (halfArrayRow_width_odd m)
        (halfArrayRow_width_even m)
        (InterlacingDiffusions.Stochastic.InterlacingWallIndices.equal (m+1)) (hEqual m hm) i
  · refine ⟨?_,?_⟩
    · exact (section4StrongBesq_local_reflected_geometry (by omega) (by omega)
        (halfArrayRow_width_even (m+1)) (halfArrayRow_width_odd m)
        (InterlacingDiffusions.Stochastic.InterlacingWallIndices.unequal (m+1)) (hUnequal m hm)
        (section4_unequal_lowerNeighbor hm) (section4_unequal_upperNeighbor hm)).mono fun _ h => h i
    · exact section4StrongBesq_local_reflected_ito (by omega) (halfArrayRow_width_even (m+1))
        (halfArrayRow_width_odd m)
        (InterlacingDiffusions.Stochastic.InterlacingWallIndices.unequal (m+1)) (hUnequal m hm) i

/-- Reassembly with one bundled original-space equation certificate per
particle. Adjacent certificates supply this bundle through the preceding
cover theorem. -/
theorem section4StrongBesqAssembly_of_particleData
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Ω → HalfArray n) (W : Time → Ω → HalfArray n)
    (hZ : Measurable Z) (hW : ∀ t, Measurable (W t))
    (hB : ∀ j : Particle n, IsBrownianReal (fun t ω => W t ω j.1 j.2) P)
    (hInd : iIndepFun (fun j : Particle n => fun ω t => W t ω j.1 j.2) P)
    (hFresh : IndepFun Z (fun ω t => W t ω) P)
    (a : ℝ → ℝ) (b : Level n → ℝ → ℝ)
    (R L U : ∀ k : Level n, Time → Ω → Row (rowWidth k))
    (hInitial : ∀ k, R k 0 = fun ω => Z ω k)
    (hRa : ∀ k, StronglyAdapted (halfArrayDriverFiltration W Z hW hZ) (R k))
    (hLa : ∀ k, StronglyAdapted (halfArrayDriverFiltration W Z hW hZ) (L k))
    (hUa : ∀ k, StronglyAdapted (halfArrayDriverFiltration W Z hW hZ) (U k))
    (hContinuous : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t => R k t ω))
    (hPositive : ∀ k, ∀ᵐ ω ∂P, ∀ t, R k t ω ∈ positiveChamber (rowWidth k))
    (hData : ∀ j : Particle n,
      Section4StrongParticleData P (section4AssembleRows R) W
        (section4AssembleRows L) (section4AssembleRows U) a b j) :
    section4AssembleRows R 0 = Z ∧
      IsReflectedHalfArray P (section4AssembleRows R) W
        (section4AssembleRows L) (section4AssembleRows U) a b := by
  have hFull := ae_all_iff.mpr (fun j => (hData j).1)
  apply section4StrongBesqAssembly P Z W hZ hW hB hInd hFresh a b R L U
    hInitial hRa hLa hUa hContinuous hPositive
  · exact hFull.mono fun ω h t j =>
      ⟨fun v hv => (h j).1 v hv t,fun v hv => (h j).2.1 v hv t⟩
  · exact hFull.mono fun ω h j => ⟨(h j).2.2.1,(h j).2.2.2⟩
  · exact fun j => (hData j).2

end MatrixBMDrift
