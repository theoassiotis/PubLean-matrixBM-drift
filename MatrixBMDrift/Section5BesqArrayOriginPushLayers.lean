module
public import MatrixBMDrift.Section5BesqArrayOriginPushPair
public import MatrixBMDrift.AppendixBArrayFactorization

/-! Rate-uniform domination of the full actual Gibbs interaction product
by its explicit BESQ power weights, with all weak contacts retained. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory InterlacingDiffusions
open InterlacingDiffusions.Stochastic LaguerreGeneral.Internal
open scoped NNReal ENNReal Topology BigOperators
namespace MatrixBMDrift

/-- The singular speed/scale part of one actual odd/even Gibbs layer. -/
def besqGibbsPowerLayerWeight {n : ℕ} (ν : ℝ) (x : HalfArray n) (j : ℕ) : ℝ :=
  ∏ i ∈ Finset.range (j+1),
    speedDensity (fun z => 2*z) (fun _ => 2*(ν+1)) (arrayAt x (2*j) i) *
    scaleDensity (fun z => 2*z) (fun _ => 2*(ν+1)) (arrayAt x (2*j+1) i)

/-- Full weak-carrier domination of one literal Gibbs layer, uniform in
all ordered nonnegative adjacent rates, including zero rate separation. -/
theorem besq_gibbsLayerFactor_nonneg_le_power {n : ℕ} {ν : ℝ} (hν : 0 ≤ ν)
    (rate : Row n) (hr : Monotone rate) (hr0 : ∀ i, 0 ≤ rate i)
    {x : HalfArray n} (hx : InHalfArray x) {j : ℕ} (hj : j < n-1) :
    0 ≤ gibbsLayerFactor (fun z => 2*z) (fun _ => 2*(ν+1)) (besselPhi ν) (gibbsParameter rate) x j ∧
    gibbsLayerFactor (fun z => 2*z) (fun _ => 2*(ν+1)) (besselPhi ν) (gibbsParameter rate) x j ≤
      besqGibbsPowerLayerWeight ν x j := by
  have hodd (i : ℕ) (hi : i < j+1) : 0 < arrayAt x (2*j) i :=
    hx.arrayAt_pos (by omega) (by dsimp [rowWidth]; omega)
  have heven (i : ℕ) (hi : i < j+1) : 0 < arrayAt x (2*j+1) i :=
    hx.arrayAt_pos (by omega) (by dsimp [rowWidth]; omega)
  have hrj : 0 ≤ gibbsParameter rate j := by
    simpa only [gibbsParameter,show j<n by omega,dite_true] using hr0 ⟨j,by omega⟩
  have hrs : gibbsParameter rate j ≤ gibbsParameter rate (j+1) := by
    simp only [gibbsParameter,show j<n by omega,show j+1<n by omega,dite_true]
    exact hr (by simp)
  have hxy (i : ℕ) (hi : i < j+1) : arrayAt x (2*j) i ≤ arrayAt x (2*j+1) i := by
    have he := (AppendixB.array_layer_geometry hx (show j+1<n by omega)).2.2.2.1.1 ⟨i,hi⟩
    exact he
  have heq : gibbsLayerFactor (fun z => 2*z) (fun _ => 2*(ν+1)) (besselPhi ν) (gibbsParameter rate) x j =
      ∏ i ∈ Finset.range (j+1), besqGibbsScalarPairWeight ν (gibbsParameter rate j)
        (gibbsParameter rate (j+1)) (arrayAt x (2*j) i) (arrayAt x (2*j+1) i) := rfl
  rw [heq]
  constructor
  · exact Finset.prod_nonneg (fun i hi => besqGibbsScalarPairWeight_nonneg hν hrj hrs
      (hodd i (Finset.mem_range.mp hi)) (heven i (Finset.mem_range.mp hi)))
  · exact Finset.prod_le_prod₀
      (fun i hi => besqGibbsScalarPairWeight_nonneg hν hrj hrs
        (hodd i (Finset.mem_range.mp hi)) (heven i (Finset.mem_range.mp hi)))
      (fun i hi => besqGibbsScalarPairWeight_le_speed_scale hν hrj hrs
        (hodd i (Finset.mem_range.mp hi)) (hxy i (Finset.mem_range.mp hi)))

/-- All rate eigenfunction factors in the actual interaction product can
be removed in one global upper bound. Singular power weights remain explicit. -/
theorem besq_gibbsInteractionProduct_nonneg_le_power {n : ℕ} {ν : ℝ} (hν : 0 ≤ ν)
    (rate : Row n) (hr : Monotone rate) (hr0 : ∀ i, 0 ≤ rate i)
    {x : HalfArray n} (hx : InHalfArray x) :
    0 ≤ gibbsInteractionProduct (fun z => 2*z) (fun _ => 2*(ν+1)) (besselPhi ν) rate x ∧
    gibbsInteractionProduct (fun z => 2*z) (fun _ => 2*(ν+1)) (besselPhi ν) rate x ≤
      ∏ j ∈ Finset.range (n-1), besqGibbsPowerLayerWeight ν x j := by
  constructor
  · exact Finset.prod_nonneg (fun j hj =>
      (besq_gibbsLayerFactor_nonneg_le_power hν rate hr hr0 hx (Finset.mem_range.mp hj)).1)
  · exact Finset.prod_le_prod₀
      (fun j hj => (besq_gibbsLayerFactor_nonneg_le_power hν rate hr hr0 hx (Finset.mem_range.mp hj)).1)
      (fun j hj => (besq_gibbsLayerFactor_nonneg_le_power hν rate hr hr0 hx (Finset.mem_range.mp hj)).2)

end MatrixBMDrift
