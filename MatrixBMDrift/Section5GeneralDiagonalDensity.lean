module

public import MatrixBMDrift.Section5GeneralEntrance
public import MatrixBMDrift.UnitaryBesselConfluence
public import MatrixBMDrift.UnitarySchurOrthogonalityAlternants

/-! The literal Wronskian quotient in equation (46), obtained from the
strict density under the finite jet regularity and nonvanishing required
for the diagonal limit. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal Topology
open MatrixBMDrift.CompactHaarSchur
namespace MatrixBMDrift

/-- Rows are derivative orders and columns are the scalar functions. -/
def diagonalDerivativeDeterminant {n : ℕ} (g : Fin n → ℝ → ℝ) (z : ℝ) : ℝ :=
  (Matrix.of fun i j : Fin n => iteratedDeriv i.val (g j) z).det

/-- The ordinary derivative quotient of equation (46). A common product
of factorials cancels between the numerator and denominator. -/
def generalDiagonalEntranceDensity {n : ℕ} (ψ : ℝ → ℝ → ℝ)
    (p : Time → ℝ → ℝ → ℝ) (rate : Row n) (z : ℝ) (t : Time) (y : Row n) : ℝ :=
  Real.exp (-(∑ i, rate i) * (t : ℝ)) * determinantH ψ rate y *
    (diagonalDerivativeDeterminant (fun j u => p t u (y j)) z /
      diagonalDerivativeDeterminant (fun j => ψ (rate j)) z)

private def diagonalJetScale (n : ℕ) : ℝ := ∏ i : Fin n, ((i.val.factorial : ℝ)⁻¹)

private theorem diagonalJetScale_ne_zero (n : ℕ) : diagonalJetScale n ≠ 0 := by
  exact (Finset.prod_pos fun i _ => inv_pos.mpr (by exact_mod_cast Nat.factorial_pos i.val)).ne'

private theorem singleAlternant_const_eq_diagonalDerivative {n : ℕ}
    (g : Fin n → ℝ → ℝ) (z : ℝ) :
    singleAlternant g (fun _ => z) = diagonalJetScale n * diagonalDerivativeDeterminant g z := by
  simp only [singleAlternant,confluenceOrder_const,crossBlockVandermonde_const,div_one,dividedDerivative]
  unfold diagonalDerivativeDeterminant diagonalJetScale
  let C : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal fun i : Fin n => ((i.val.factorial : ℝ)⁻¹)
  let J : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => iteratedDeriv i.val (g j) z
  have hCJ : C * J = Matrix.of (fun i j : Fin n => iteratedDeriv i.val (g j) z / (i.val.factorial : ℝ)) := by
    ext i j
    simp only [C,J,Matrix.diagonal_mul,Matrix.of_apply,div_eq_mul_inv]
    ring
  rw [← hCJ,Matrix.det_mul,Matrix.det_diagonal]

private theorem singleAlternant_strict {n : ℕ} (g : Fin n → ℝ → ℝ) {x : Row n} (hx : StrictMono x) :
    singleAlternant g x = (Matrix.of fun i j => g j (x i)).det / crossBlockVandermonde x := by
  simp only [singleAlternant,confluenceOrder_eq_zero_of_injective hx.injective,dividedDerivative_zero]

/-- The diagonal limit in equation (46) for a fixed positive-time terminal
row. The regularity assumptions are exactly the finite derivative orders
at the coincident starting point. -/
theorem tendsto_generalConditionedDensity_diagonal {n : ℕ}
    (ψ : ℝ → ℝ → ℝ) (p : Time → ℝ → ℝ → ℝ) (rate : Row n)
    (z : ℝ) (t : Time) (y : Row n)
    (hψ : ∀ i j : Fin n, ContDiffAt ℝ i.val (ψ (rate j)) z)
    (hp : ∀ i j : Fin n, ContDiffAt ℝ i.val (fun u => p t u (y j)) z)
    (hden : diagonalDerivativeDeterminant (fun j => ψ (rate j)) z ≠ 0) :
    Tendsto (fun x => generalConditionedDensity ψ p rate t x y)
      (𝓝[positiveChamber n] (fun _ => z)) (𝓝 (generalDiagonalEntranceDensity ψ p rate z t y)) := by
  let x₀ : Row n := fun _ => z
  let g : Fin n → ℝ → ℝ := fun j u => p t u (y j)
  let f : Fin n → ℝ → ℝ := fun j => ψ (rate j)
  have hg0 : Tendsto (singleAlternant g) (𝓝[positiveChamber n] x₀) (𝓝 (singleAlternant g x₀)) :=
    (tendsto_singleAlternant_of_strict x₀ g (by simpa only [x₀,confluenceOrder_const] using hp)).mono_left
      (nhdsWithin_mono _ (fun _ hx => hx.2))
  have hf0 : Tendsto (singleAlternant f) (𝓝[positiveChamber n] x₀) (𝓝 (singleAlternant f x₀)) :=
    (tendsto_singleAlternant_of_strict x₀ f (by simpa only [x₀,confluenceOrder_const] using hψ)).mono_left
      (nhdsWithin_mono _ (fun _ hx => hx.2))
  have hne : singleAlternant f x₀ ≠ 0 := by
    change singleAlternant f (fun _ => z) ≠ 0
    rw [singleAlternant_const_eq_diagonalDerivative]
    exact mul_ne_zero (diagonalJetScale_ne_zero n) hden
  have hr := hg0.div hf0 hne
  have hScale : singleAlternant g x₀ / singleAlternant f x₀ =
      diagonalDerivativeDeterminant g z / diagonalDerivativeDeterminant f z := by
    change singleAlternant g (fun _ => z) / singleAlternant f (fun _ => z) = _
    rw [singleAlternant_const_eq_diagonalDerivative,singleAlternant_const_eq_diagonalDerivative]
    exact mul_div_mul_left _ _ (diagonalJetScale_ne_zero n)
  rw [hScale] at hr
  let c := Real.exp (-(∑ i, rate i) * (t : ℝ)) * determinantH ψ rate y
  change Tendsto _ _ (𝓝 (c * _))
  apply (hr.const_mul c).congr'
  filter_upwards [self_mem_nhdsWithin (a := x₀) (s := positiveChamber n)] with x hx
  have hV := (crossBlockVandermonde_pos hx.2).ne'
  have htranspose : (Matrix.of fun i j : Fin n => f j (x i)).det = determinantH ψ rate x := by
    rw [← Matrix.det_transpose]
    rfl
  change c * (singleAlternant g x / singleAlternant f x) = _
  rw [singleAlternant_strict _ hx.2,singleAlternant_strict _ hx.2,htranspose]
  dsimp only [c,g,generalConditionedDensity]
  rw [div_div_div_cancel_right₀ hV]
  ring

/-- A normalized Wronskian density with the required jets gives consistent
entrance measures by the same Scheffé argument as the BESQ specialization. -/
theorem strictChamberEntrance_of_generalDiagonalDensity {n : ℕ}
    (ψ : ℝ → ℝ → ℝ) (p : Time → ℝ → ℝ → ℝ) (rate : Row n) (z : ℝ)
    [NeBot (𝓝[positiveChamber n] (fun _ : Fin n => z))]
    (Q : MarkovSemigroup (Row n)) (hQ : HasInteriorDensity Q (generalConditionedDensity ψ p rate))
    (M : Time → Measure (Row n))
    (hψ : ∀ i j : Fin n, ContDiffAt ℝ i.val (ψ (rate j)) z)
    (hden : diagonalDerivativeDeterminant (fun j => ψ (rate j)) z ≠ 0)
    (hp : ∀ t : Time, 0<t → ∀ᵐ y ∂(volume : Measure (Row n)).restrict (positiveChamber n),
      ∀ i j : Fin n, ContDiffAt ℝ i.val (fun u => p t u (y j)) z)
    (hProb : ∀ t : Time, 0<t → IsProbabilityMeasure (M t))
    (hM : ∀ t : Time, 0<t → HasDensityOn (M t) volume (positiveChamber n)
      (generalDiagonalEntranceDensity ψ p rate z t)) :
    IsStrictChamberEntranceLaw M Q := by
  apply strictChamberEntrance_of_density_limit (fun _ => z) Q _ hQ M _ hProb hM
  intro t ht
  exact (hp t ht).mono fun y h => tendsto_generalConditionedDensity_diagonal ψ p rate z t y hψ h hden

/-- The same normalized Wronskian densities satisfy the weak convergence
part of (E), using bounded continuous test functions. -/
theorem diagonalChamberEntrance_of_generalDiagonalDensity {n : ℕ}
    (ψ : ℝ → ℝ → ℝ) (p : Time → ℝ → ℝ → ℝ) (rate : Row n) (z : ℝ) (hz : 0≤z)
    [NeBot (𝓝[positiveChamber n] (fun _ : Fin n => z))]
    (Q : MarkovSemigroup (Row n)) (hQ : HasInteriorDensity Q (generalConditionedDensity ψ p rate))
    (M : Time → Measure (Row n))
    (hψ : ∀ i j : Fin n, ContDiffAt ℝ i.val (ψ (rate j)) z)
    (hden : diagonalDerivativeDeterminant (fun j => ψ (rate j)) z ≠ 0)
    (hp : ∀ t : Time, 0<t → ∀ᵐ y ∂(volume : Measure (Row n)).restrict (positiveChamber n),
      ∀ i j : Fin n, ContDiffAt ℝ i.val (fun u => p t u (y j)) z)
    (hProb : ∀ t : Time, 0<t → IsProbabilityMeasure (M t))
    (hM : ∀ t : Time, 0<t → HasDensityOn (M t) volume (positiveChamber n)
      (generalDiagonalEntranceDensity ψ p rate z t)) :
    IsDiagonalChamberEntranceAt z M Q := by
  refine ⟨hz,strictChamberEntrance_of_generalDiagonalDensity ψ p rate z Q hQ M hψ hden hp hProb hM,?_⟩
  intro t ht
  let C := positiveChamber n
  let V : Measure (Row n) := volume.restrict C
  let f := generalConditionedDensity ψ p rate t
  let g := generalDiagonalEntranceDensity ψ p rate z t
  let l := 𝓝[C] (fun _ : Fin n => z)
  let : IsProbabilityMeasure (M t) := hProb t ht
  let : IsMarkovKernel (Q.kernel t) := Q.isMarkov t
  have hf : ∀ᶠ x in l, Integrable (f x) V ∧ (∀ᵐ y ∂V, 0≤f x y) ∧ (∫ y, f x y ∂V)=1 := by
    filter_upwards [self_mem_nhdsWithin (a := (fun _ : Fin n => z)) (s := C)] with x hx
    have hd := hQ x hx t ht
    exact ⟨hd.integrable_of_probability,hd.2.1,hd.integral_eq_one⟩
  have hg := hM t ht
  have hlim : ∀ᵐ y ∂V, Tendsto (fun x => f x y) l (𝓝 (g y)) :=
    (hp t ht).mono fun y h => tendsto_generalConditionedDensity_diagonal ψ p rate z t y hψ h hden
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro F
  let b := ‖F‖+1
  have hb : 0<b := by dsimp [b]; positivity
  let H (y : Row n) : ℝ := F y/b
  have hH : Measurable H := F.continuous.measurable.div_const b
  have hBound (y : Row n) : |H y|≤1 := by
    rw [show H y=F y/b from rfl,abs_div,abs_of_pos hb,div_le_one hb,← Real.norm_eq_abs]
    exact (BoundedContinuousFunction.norm_coe_le_norm F y).trans (le_add_of_nonneg_right zero_le_one)
  have hTest {N : Measure (Row n)} {d : Row n → ℝ} (hd : HasDensityOn N volume C d) :
      (∫ y, F y ∂N) = b * ∫ y, d y * H y ∂V := by
    rw [hd.2.2,densityOn,integral_withDensity_eq_integral_toReal_smul₀
      hd.1.ennreal_ofReal (ae_of_all _ fun _ => lt_top_iff_ne_top.mpr ENNReal.ofReal_ne_top),← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hd.2.1] with y hy
    rw [ENNReal.toReal_ofReal hy,smul_eq_mul]
    dsimp only [H]
    field_simp
  have h := (tendsto_integral_mul_of_density_limit V hf hg.integrable_of_probability hg.2.1
    hg.integral_eq_one hlim H hH hBound).const_mul b
  change Tendsto (fun x => ∫ y, F y ∂Q.kernel t x) l (𝓝 (∫ y, F y ∂M t))
  rw [hTest hg]
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin (a := (fun _ : Fin n => z)) (s := C)] with x hx
  exact (hTest (hQ x hx t ht)).symm

end MatrixBMDrift
