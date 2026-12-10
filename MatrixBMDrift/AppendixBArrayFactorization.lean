module

public import MatrixBMDrift.AppendixBArrayLinks
public import MatrixBMDrift.Section4ArrayRowGeometry
public import MatrixBMDrift.Section5BesqEntranceMassStrict





@[expose] public section
noncomputable section
open Matrix
open scoped BigOperators

namespace MatrixBMDrift.AppendixB

/-- Zero-based odd row (paper level 2j+1), in ordinary finite coordinates. -/
def arrayOddRow {n : ℕ} (x : HalfArray n) (j : ℕ) : Row (j+1) :=
  fun i => arrayAt x (2*j) i.val

/-- The equal-width row immediately above `arrayOddRow`. -/
def arrayEvenRow {n : ℕ} (x : HalfArray n) (j : ℕ) : Row (j+1) :=
  fun i => arrayAt x (2*j+1) i.val

/-- Only adjacent cross-coordinate ties are excluded. Every one of these
finitely many hyperplanes is null for ambient array Lebesgue measure. -/
def ArrayAdjacentSeparated {n : ℕ} (x : HalfArray n) : Prop :=
  ∀ j < n-1,
    (∀ i k, arrayOddRow x j i ≠ arrayEvenRow x j k) ∧
      (∀ i k, arrayEvenRow x j i ≠ arrayOddRow x (j+1) k)

/-- One equal/unequal pair with all scalar speed/eigenfunction factors
absorbed into real rows; the unequal matrix retains a virtual last row one. -/
def arrayLayerDeterminant {n : ℕ} (a b : ℝ → ℝ) (ψ : ℝ → ℝ → ℝ)
    (parameter : ℕ → ℝ) (x : HalfArray n) (j : ℕ) : ℝ :=
  (arrayWeightedEqualMatrix
    (fun u => ψ (parameter (j+1)) u * ψ (parameter j) u * speedDensity a b u)
    (arrayOddRow x j) (arrayEvenRow x j)).det *
  (arrayWeightedUnequalMatrix
    (fun u => (ψ (parameter (j+1)) u)⁻¹ ^ 2 * scaleDensity a b u)
    (arrayEvenRow x j) (arrayOddRow x (j+1))).det

theorem array_layer_geometry {n j : ℕ} {x : HalfArray n}
    (hx : InHalfArray x) (hj : j+1 < n) :
    StrictMono (arrayOddRow x j) ∧ StrictMono (arrayEvenRow x j) ∧
      StrictMono (arrayOddRow x (j+1)) ∧
      equalInterlaces (arrayOddRow x j) (arrayEvenRow x j) ∧
      unequalInterlaces (arrayEvenRow x j) (arrayOddRow x (j+1)) := by
  let X : Time → Unit → HalfArray n := fun _ _ => x
  have he := section4_equal_geometry X hj 0 () hx
  have hu := section4_unequal_geometry X hj 0 () hx
  have ho : section4Row X (2*j) (halfArrayRow_width_even j) 0 () = arrayOddRow x j := by
    funext i
    exact section4Row_eq_arrayAt X (by omega) _ 0 () i
  have hv : section4Row X (2*j+1) (halfArrayRow_width_odd j) 0 () = arrayEvenRow x j := by
    funext i
    exact section4Row_eq_arrayAt X (by omega) _ 0 () i
  have hn : section4Row X (2*j+2) (halfArrayRow_width_even (j+1)) 0 () = arrayOddRow x (j+1) := by
    funext i
    simpa only [arrayOddRow, Nat.mul_add, Nat.mul_one] using
      section4Row_eq_arrayAt X (by omega) (halfArrayRow_width_even (j+1)) 0 () i
  rw [ho,hv] at he
  rw [hv,hn] at hu
  refine ⟨he.1.2,he.2.1.2,hu.2.1.2,?_,?_⟩
  · constructor
    · intro i
      exact he.2.2.1 i i (InterlacingDiffusions.Stochastic.InterlacingWallIndices.equal_lower i)
    · intro i k hik
      exact he.2.2.2 i k (InterlacingDiffusions.Stochastic.InterlacingWallIndices.equal_upper_of_succ hik.symm)
  · intro i
    exact ⟨hu.2.2.2 i.castSucc i
        (InterlacingDiffusions.Stochastic.InterlacingWallIndices.unequal_upper_castSucc i),
      hu.2.2.1 i.succ i
        (InterlacingDiffusions.Stochastic.InterlacingWallIndices.unequal_lower_succ i)⟩

/-- Each scalar Gibbs layer is literally its two weighted determinants,
with all interlacing indicators accounted for. -/
theorem gibbsLayerFactor_eq_arrayLayerDeterminant {n : ℕ}
    (a b : ℝ → ℝ) (ψ : ℝ → ℝ → ℝ) (parameter : ℕ → ℝ)
    {x : HalfArray n} (hx : InHalfArray x) (hsep : ArrayAdjacentSeparated x)
    {j : ℕ} (hj : j < n-1) :
    gibbsLayerFactor a b ψ parameter x j = arrayLayerDeterminant a b ψ parameter x j := by
  obtain ⟨ho,he,hn,hEq,hUn⟩ := array_layer_geometry hx (by omega : j+1<n)
  rw [arrayLayerDeterminant,
    det_arrayWeightedEqualMatrix _ _ _ ho he.monotone (hsep j hj).1,
    det_arrayWeightedUnequalMatrix _ _ _ he hn (hsep j hj).2,
    ite_eq_left hEq, ite_eq_left hUn, mul_one, mul_one, ← Finset.prod_mul_distrib]
  unfold gibbsLayerFactor
  rw [← Fin.prod_univ_eq_prod_range]
  apply Finset.prod_congr rfl
  intro i _
  simp only [arrayOddRow,arrayEvenRow]
  ring

/-- Determinant-product form of the complete interaction part of the
actual Gibbs density, with no determinant-ratio assumption. -/
theorem gibbsInteractionProduct_eq_arrayLayerDeterminants {n : ℕ}
    (a b : ℝ → ℝ) (ψ : ℝ → ℝ → ℝ) (rate : Row n)
    {x : HalfArray n} (hx : InHalfArray x) (hsep : ArrayAdjacentSeparated x) :
    gibbsInteractionProduct a b ψ rate x =
      ∏ j ∈ Finset.range (n-1), arrayLayerDeterminant a b ψ (gibbsParameter rate) x j := by
  apply Finset.prod_congr rfl
  intro j hj
  exact gibbsLayerFactor_eq_arrayLayerDeterminant a b ψ _ hx hsep (Finset.mem_range.mp hj)

/-- The scalar density of the concrete positive-time zero-entrance Gibbs
ensemble, before normalization into a measure. -/
def zeroEntranceArrayDensity {n : ℕ} (hn : 0<n) (δ : ℝ) (μ : Row n)
    (t : Time) (x : HalfArray n) : ℝ :=
  driftSpectralDensity (δ/2-1) μ t 0 (topRow hn x) *
    gibbsDensity hn (fun u => 2*u) (fun _ => δ) (besselPhi (δ/2-1))
      (fun i => μ i/2) x

/-- The explicit top determinant left after the entrance/Gibbs character
cancellation; its columns contain the top scalar eigenfunction weight. -/
def zeroEntranceArrayTerminal {n : ℕ} (hn : 0<n) (δ : ℝ) (μ : Row n)
    (t : Time) (x : HalfArray n) : ℝ :=
  (Matrix.of fun i j : Fin n =>
    dividedDerivative i.val (fun u => besqDensity (δ/2-1) t u (topRow hn x j)) 0 *
      besselPhi (δ/2-1) (μ ⟨n-1,by omega⟩/2) (topRow hn x j)).det

/-- Concrete array normalization, retaining the exact source parameter
Vandermondes and zero-start coefficients. -/
def zeroEntranceArrayConstant {n : ℕ} (δ : ℝ) (μ : Row n) (t : Time) : ℝ :=
  Real.exp (-(∑ i,μ i)*(t:ℝ)/2) /
    ((∏ i : Fin n, doubleBesselZeroCoefficient (δ/2-1) i.val)*crossBlockVandermonde μ) *
      crossBlockVandermonde (fun i => μ i/2)




theorem zeroEntranceArrayConstant_pos {n : ℕ} (δ : ℝ) (hδ : 2≤δ)
    (μ : Row n) (hμ : StrictMono μ) (t : Time) :
    0<zeroEntranceArrayConstant δ μ t := by
  unfold zeroEntranceArrayConstant
  exact mul_pos (div_pos (Real.exp_pos _) (mul_pos
    (Finset.prod_pos fun i _=>doubleBesselZeroCoefficient_pos (by linarith : 0≤δ/2-1) i.val)
    (crossBlockVandermonde_pos hμ)))
    (crossBlockVandermonde_pos (hμ.div_const (by norm_num)))

/-- Exact Appendix-B product of determinants for the concrete strict
BESQ zero-entrance Gibbs density. Every unequal step has its virtual row.
The top eigenfunction determinant cancels rather than being assumed absent. -/
theorem zeroEntranceArrayDensity_eq_product {n : ℕ} (hn : 0<n)
    (δ : ℝ) (hδ : 2≤δ) (μ : Row n) (hμ : StrictMono μ) (hμ0 : ∀ i, 0≤μ i) (t : Time)
    {x : HalfArray n} (hx : InHalfArray x) (hsep : ArrayAdjacentSeparated x) :
    zeroEntranceArrayDensity hn δ μ t x =
      zeroEntranceArrayConstant δ μ t * zeroEntranceArrayTerminal hn δ μ t x *
        ∏ j ∈ Finset.range (n-1), arrayLayerDeterminant (fun u=>2*u) (fun _=>δ)
          (besselPhi (δ/2-1)) (gibbsParameter (fun i=>μ i/2)) x j := by
  have hν : 0≤δ/2-1 := by linarith
  have htop := topRow_mem_positiveChamber hn hx.1
  have hH := (determinantH_besselPhi_pos hν (fun i=>μ i/2) (topRow hn x)
    (hμ.div_const (by norm_num)) htop.2 (fun i=>div_nonneg (hμ0 i) (by norm_num)) htop.1).ne'
  have hterm : zeroEntranceArrayTerminal hn δ μ t x =
      (∏ j, besselPhi (δ/2-1) (μ ⟨n-1,by omega⟩/2) (topRow hn x j)) *
        (Matrix.of fun i j : Fin n =>
          dividedDerivative i.val (fun u=>besqDensity (δ/2-1) t u (topRow hn x j)) 0).det := by
    unfold zeroEntranceArrayTerminal
    simpa only [Matrix.of_apply,mul_comm] using Matrix.det_mul_row
      (fun j=>besselPhi (δ/2-1) (μ ⟨n-1,by omega⟩/2) (topRow hn x j))
      (Matrix.of fun i j : Fin n =>
        dividedDerivative i.val (fun u=>besqDensity (δ/2-1) t u (topRow hn x j)) 0)
  rw [zeroEntranceArrayDensity, section5_driftSpectralDensity_zero_eq_alternants hν hμ t htop,
    gibbsDensity_eq_product, gibbsInteractionProduct_eq_arrayLayerDeterminants _ _ _ _ hx hsep]
  rw [hterm]
  unfold determinantH at hH ⊢
  unfold zeroEntranceArrayConstant
  dsimp only at hH
  generalize hdet : (Matrix.of fun i j : Fin n =>
    besselPhi (δ/2-1) (μ i/2) (topRow hn x j)).det = H at *
  field_simp [hH]

end MatrixBMDrift.AppendixB
