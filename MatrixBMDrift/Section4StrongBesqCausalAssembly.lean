module

public import MatrixBMDrift.Section4StrongBesqArrayRecursion
public import MatrixBMDrift.Section4StrongBesqAssembly
public import MatrixBMDrift.Section4ArrayDriverBlocks
public import MatrixBMDrift.BesqKilledDualFamily

/-! Reassemble finite causal row states on the original supplied basis,
retaining exact initial labels, original drivers, and both named pushes. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open InterlacingDiffusions InterlacingDiffusions.Stochastic

namespace MatrixBMDrift

abbrev Section4StrongBesqCausalRows {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (P : Measure Ω) (Z : Ω → HalfArray n) (W : Time → Ω → HalfArray n)
    (hZ : Measurable Z) (hW : ∀ t, Measurable (W t))
    (Law : ∀ j, (Time → Ω → HalfArrayRow j) → Prop) :=
  ∀ j : Fin ((2*n-2)+1), Section4CausalRowState P (halfArrayDriverFiltration W Z hW hZ)
    (fun j ω => halfArrayRow (Z ω) j) (halfArrayDriverPath W) Law j.val

section Records

variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {P : Measure Ω}
  {Z : Ω → HalfArray n} {W : Time → Ω → HalfArray n}
  {hZ : Measurable Z} {hW : ∀ t, Measurable (W t)}
  {Law : ∀ j, (Time → Ω → HalfArrayRow j) → Prop}

/-- Native position rows of the completed finite causal chain. -/
def section4CausalNativePath (rows : Section4StrongBesqCausalRows P Z W hZ hW Law)
    (k : Level n) : Time → Ω → Row (rowWidth k) :=
  (rows ⟨k.val,by have := k.isLt; omega⟩).path

def section4CausalNativeLowerPush (rows : Section4StrongBesqCausalRows P Z W hZ hW Law)
    (k : Level n) : Time → Ω → Row (rowWidth k) :=
  (rows ⟨k.val,by have := k.isLt; omega⟩).lowerPush

def section4CausalNativeUpperPush (rows : Section4StrongBesqCausalRows P Z W hZ hW Law)
    (k : Level n) : Time → Ω → Row (rowWidth k) :=
  (rows ⟨k.val,by have := k.isLt; omega⟩).upperPush

/-- Concrete coordinate readouts of the preserved native row states. -/
def section4CausalRowPosition (rows : Section4StrongBesqCausalRows P Z W hZ hW Law)
    (j : ℕ) (hj : j < 2*n-1) {r : ℕ} (hw : (j+2)/2=r) : Time → Ω → Row r :=
  fun t ω => halfArrayRowEquiv hw ((rows ⟨j,by omega⟩).path t ω)

def section4CausalRowLowerPush (rows : Section4StrongBesqCausalRows P Z W hZ hW Law)
    (j : ℕ) (hj : j < 2*n-1) {r : ℕ} (hw : (j+2)/2=r) : Time → Ω → Row r :=
  fun t ω => halfArrayRowEquiv hw ((rows ⟨j,by omega⟩).lowerPush t ω)

def section4CausalRowUpperPush (rows : Section4StrongBesqCausalRows P Z W hZ hW Law)
    (j : ℕ) (hj : j < 2*n-1) {r : ℕ} (hw : (j+2)/2=r) : Time → Ω → Row r :=
  fun t ω => halfArrayRowEquiv hw ((rows ⟨j,by omega⟩).upperPush t ω)

@[simp] theorem section4CausalNativePath_row
    (rows : Section4StrongBesqCausalRows P Z W hZ hW Law)
    (j : ℕ) (hj : j < 2*n-1) {r : ℕ} (hw : (j+2)/2=r) :
    section4Row (section4AssembleRows (section4CausalNativePath rows)) j hw =
      section4CausalRowPosition rows j hj hw := by
  funext t ω i
  rw [section4Row_apply _ hj hw]
  rfl

@[simp] theorem section4CausalNativeLowerPush_row
    (rows : Section4StrongBesqCausalRows P Z W hZ hW Law)
    (j : ℕ) (hj : j < 2*n-1) {r : ℕ} (hw : (j+2)/2=r) :
    section4Row (section4AssembleRows (section4CausalNativeLowerPush rows)) j hw =
      section4CausalRowLowerPush rows j hj hw := by
  funext t ω i
  rw [section4Row_apply _ hj hw]
  rfl

@[simp] theorem section4CausalNativeUpperPush_row
    (rows : Section4StrongBesqCausalRows P Z W hZ hW Law)
    (j : ℕ) (hj : j < 2*n-1) {r : ℕ} (hw : (j+2)/2=r) :
    section4Row (section4AssembleRows (section4CausalNativeUpperPush rows)) j hw =
      section4CausalRowUpperPush rows j hj hw := by
  funext t ω i
  rw [section4Row_apply _ hj hw]
  rfl

end Records

/-- Finite native causal states and their preserved adjacent certificates
reassemble into the original strong reflected wide BESQ array. -/
theorem section4StrongBesqCausalAssembly
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Ω → HalfArray n) (W : Time → Ω → HalfArray n)
    (hZ : Measurable Z) (hW : ∀ t, Measurable (W t))
    (hB : ∀ j : Particle n, IsBrownianReal (fun t ω => W t ω j.1 j.2) P)
    (hInd : iIndepFun (fun j : Particle n => fun ω t => W t ω j.1 j.2) P)
    (hFresh : IndepFun Z (fun ω t => W t ω) P)
    (ν : ℝ) (parameter : ℕ → ℝ)
    (Law : ∀ j, (Time → Ω → HalfArrayRow j) → Prop)
    (rows : Section4StrongBesqCausalRows P Z W hZ hW Law)
    (hEqual : ∀ (m : ℕ) (hm : m+1 < n),
      IsReflectedAbove P
        (section4CausalRowPosition rows (2*m) (by omega) (halfArrayRow_width_even m))
        (section4CausalRowPosition rows (2*m+1) (by omega) (halfArrayRow_width_odd m))
        (section4Row W (2*m+1) (halfArrayRow_width_odd m))
        (section4CausalRowLowerPush rows (2*m+1) (by omega) (halfArrayRow_width_odd m))
        (section4CausalRowUpperPush rows (2*m+1) (by omega) (halfArrayRow_width_odd m))
        (fun z => 2*z) (wideBesqDualDrift ν (parameter (m+1)))
        (InterlacingWallIndices.equal (m+1)).lower (InterlacingWallIndices.equal (m+1)).upper)
    (hUnequal : ∀ (m : ℕ) (hm : m+1 < n),
      IsReflectedAbove P
        (section4CausalRowPosition rows (2*m+1) (by omega) (halfArrayRow_width_odd m))
        (section4CausalRowPosition rows (2*m+2) (by omega) (halfArrayRow_width_even (m+1)))
        (section4Row W (2*m+2) (halfArrayRow_width_even (m+1)))
        (section4CausalRowLowerPush rows (2*m+2) (by omega) (halfArrayRow_width_even (m+1)))
        (section4CausalRowUpperPush rows (2*m+2) (by omega) (halfArrayRow_width_even (m+1)))
        (fun z => 2*z) (wideDrift (fun z => 2*z) (fun _ => 2*(ν+1)) (besselPhi ν (parameter (m+1))))
        (InterlacingWallIndices.unequal (m+1)).lower (InterlacingWallIndices.unequal (m+1)).upper)
    (hBottomZero : ∀ᵐ ω ∂P, ∀ (t : Time) (i : Fin 1),
      section4CausalRowLowerPush rows 0 (by omega) (halfArrayRow_width_even 0) t ω i = 0 ∧
      section4CausalRowUpperPush rows 0 (by omega) (halfArrayRow_width_even 0) t ω i = 0)
    (hBottomIto : ∀ (i : Fin 1) (t : Time),
      let x := fun s ω => section4CausalRowPosition rows 0 (by omega) (halfArrayRow_width_even 0) s ω i
      TendstoInMeasure P
        (itoSum (fun s ω => Real.sqrt (2*(2*x s ω)))
          (fun s ω => section4Row W 0 (halfArrayRow_width_even 0) s ω i) t) atTop
        (fun ω => x t ω-x 0 ω-(∫ s in (0 : ℝ)..(t : ℝ),
          wideDrift (fun z => 2*z) (fun _ => 2*(ν+1)) (besselPhi ν (parameter 0)) (x s.toNNReal ω)))) :
    section4AssembleRows (section4CausalNativePath rows) 0 = Z ∧
      IsReflectedHalfArray P (section4AssembleRows (section4CausalNativePath rows)) W
        (section4AssembleRows (section4CausalNativeLowerPush rows))
        (section4AssembleRows (section4CausalNativeUpperPush rows)) (fun z => 2*z)
        (levelDrift (fun z => 2*z) (fun _ => 2*(ν+1)) (besselPhi ν) (gibbsRatePrefix parameter n)) := by
  let R := section4CausalNativePath rows
  let L := section4CausalNativeLowerPush rows
  let U := section4CausalNativeUpperPush rows
  let X := section4AssembleRows R
  let KP := section4AssembleRows L
  let KM := section4AssembleRows U
  let b := levelDrift (fun z => 2*z) (fun _ => 2*(ν+1)) (besselPhi ν) (gibbsRatePrefix parameter n)
  have hZero : ∀ᵐ ω ∂P, ∀ (t : Time) (i : Fin 1),
      section4Row KP 0 (halfArrayRow_width_even 0) t ω i=0 ∧
      section4Row KM 0 (halfArrayRow_width_even 0) t ω i=0 := by
    dsimp only [KP,L,KM,U]
    rw [section4CausalNativeLowerPush_row rows 0 (by omega) (halfArrayRow_width_even 0),
      section4CausalNativeUpperPush_row rows 0 (by omega) (halfArrayRow_width_even 0)]
    exact hBottomZero
  have hData : ∀ j : Particle n, Section4StrongParticleData P X W KP KM (fun z => 2*z) b j := by
    apply section4StrongBesq_particleData_of_local_reflected hn P X W KP KM (fun z => 2*z) b
    · intro m hm
      have hDrift : b ⟨2*m+1,by omega⟩ = wideBesqDualDrift ν (parameter (m+1)) :=
        funext fun z => section4_levelDrift_odd hm (by omega) _ _ _ parameter z
      rw [hDrift]
      dsimp only [X,R,KP,L,KM,U]
      rw [section4CausalNativePath_row rows (2*m) (by omega) (halfArrayRow_width_even m),
        section4CausalNativePath_row rows (2*m+1) (by omega) (halfArrayRow_width_odd m),
        section4CausalNativeLowerPush_row rows (2*m+1) (by omega) (halfArrayRow_width_odd m),
        section4CausalNativeUpperPush_row rows (2*m+1) (by omega) (halfArrayRow_width_odd m)]
      exact hEqual m hm
    · intro m hm
      have hDrift : b ⟨2*m+2,by omega⟩ =
          wideDrift (fun z => 2*z) (fun _ => 2*(ν+1)) (besselPhi ν (parameter (m+1))) :=
        funext fun z => section4_levelDrift_next_even hm (by omega) _ _ _ parameter z
      rw [hDrift]
      dsimp only [X,R,KP,L,KM,U]
      rw [section4CausalNativePath_row rows (2*m+1) (by omega) (halfArrayRow_width_odd m),
        section4CausalNativePath_row rows (2*m+2) (by omega) (halfArrayRow_width_even (m+1)),
        section4CausalNativeLowerPush_row rows (2*m+2) (by omega) (halfArrayRow_width_even (m+1)),
        section4CausalNativeUpperPush_row rows (2*m+2) (by omega) (halfArrayRow_width_even (m+1))]
      exact hUnequal m hm
    · exact hZero
    · intro i t
      let j := section4Particle (by omega : 0 < 2*n-1) (halfArrayRow_width_even 0) i
      have hDrift : b j.1 = wideDrift (fun z => 2*z) (fun _ => 2*(ν+1)) (besselPhi ν (parameter 0)) :=
        funext fun z => section4_levelDrift_bottom hn _ _ _ parameter z
      dsimp only
      rw [hDrift]
      have hIt := hBottomIto i t
      dsimp only at hIt
      rw [← section4CausalNativePath_row rows 0 (by omega) (halfArrayRow_width_even 0)] at hIt
      simp only [section4Row_apply _ (by omega : 0 < 2*n-1) (halfArrayRow_width_even 0)] at hIt
      apply TendstoInMeasure.congr_right (μ := P) _ hIt
      filter_upwards [hZero] with ω hz
      have hp := (hz t i).1
      have hm := (hz t i).2
      rw [section4Row_apply KP (by omega : 0 < 2*n-1) (halfArrayRow_width_even 0)] at hp
      rw [section4Row_apply KM (by omega : 0 < 2*n-1) (halfArrayRow_width_even 0)] at hm
      simp only [hp,hm,sub_zero,add_zero]
      rfl
  apply section4StrongBesqAssembly_of_particleData P Z W hZ hW hB hInd hFresh (fun z => 2*z) b R L U
  · intro k
    funext ω
    have h := congrFun (rows ⟨k.val,by have := k.isLt; omega⟩).initial ω
    exact h.trans (halfArrayRow_of_lt (Z ω) k.val k.isLt)
  · exact fun k => (rows ⟨k.val,by have := k.isLt; omega⟩).adapted
  · exact fun k => (rows ⟨k.val,by have := k.isLt; omega⟩).lowerPush_adapted
  · exact fun k => (rows ⟨k.val,by have := k.isLt; omega⟩).upperPush_adapted
  · exact fun k => (rows ⟨k.val,by have := k.isLt; omega⟩).continuous_positive.mono fun _ h => h.1
  · exact fun k => (rows ⟨k.val,by have := k.isLt; omega⟩).continuous_positive.mono fun _ h => h.2
  · exact hData

end MatrixBMDrift
