module

public import InfiniteDyson.FiniteDysonBrownianRepresentation
public import InfiniteDyson.FiniteBrownianGridDrift

/-! The finite Dyson configuration cylinder representation with independent
real and imaginary Brownian families and a constant common drift (Theorem 4.5). -/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory Function
open InterlacingDiffusions
open scoped NNReal ENNReal ProbabilityTheory BigOperators

namespace InfiniteDyson

/-- An observable of the unordered configuration at each observation time
is unchanged by independent permutations at those times. -/
theorem configurationGridObservable_symmetric {m n : ℕ}
    {D : Type*} (G : (Fin m → Configuration) → D)
    (σ : Fin m → Equiv.Perm (Fin n)) (y : Fin m → Fin n → ℝ) :
    G (fun k => Configuration.ofTuple (finiteRowCoordinatePerm σ y k)) =
      G (fun k => Configuration.ofTuple (y k)) := by
  congr 1
  funext k
  apply Configuration.ext_mass
  change (∑ i : Fin n, Measure.dirac (y k (σ k i))) = ∑ i : Fin n, Measure.dirac (y k i)
  exact Equiv.sum_comp (σ k) (fun i => Measure.dirac (y k i))

/-- The actual complex Brownian grid representation for an ordered finite
Dyson law, with drift `-c` in the tested Dyson coordinates. The product
measure is formed from the two supplied independent Brownian families. -/
theorem HasGaussianDysonTransitions.integral_grid_eq_complex_brownian
    {Ω Ω' Ψ : Type*} {mΩ : MeasurableSpace Ω}
    [mΩ' : MeasurableSpace Ω'] [mΨ : MeasurableSpace Ψ]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} {R : Measure Ψ}
    {F : Filtration Time mΩ} {F' : Filtration Time mΩ'} {H : Filtration Time mΨ}
    {B : Particles Ω'} {W : Particles Ψ} {n : ℕ} {Y : Time → Ω → StrictY n}
    (hY : Adapted F Y) (hK : HasGaussianDysonTransitions P F Y)
    (hB : BrownianFamily Q F' B) (hW : BrownianFamily R H W)
    (x : StrictY n) (h0 : ∀ᵐ ω ∂P, Y 0 ω = x)
    (ℓ ι : Fin n → ℤ) (hℓ : Injective ℓ) (hι : Injective ι)
    {m : ℕ} (t : Fin m → Time) (ht : StrictMono t) (hpos : ∀ k, 0 < t k) (c : ℝ)
    (G : (Fin m → Fin n → ℝ) → ℝ) (hG : Measurable G)
    (C : ℝ) (hC : ∀ y, ‖G y‖ ≤ C)
    (hsym : ∀ σ y, G (finiteRowCoordinatePerm σ y) = G y) :
    let T := finiteGridLast 0 m t
    let Z (ω : Ω') (k : Fin m) (i : Fin n) := x.val i + B (ℓ i) (t k) ω
    let b (ω : Ω') (i : Fin n) := x.val i + B (ℓ i) T ω
    let w (ω : Ψ) (i : Fin n) := W (ι i) T ω
    (↑(∫ ω, G (fun k i => (Y (t k) ω).val i - c * (t k : ℝ)) ∂P) : ℂ) =
      ∫ p : Ω' × Ψ, (G (Z p.1) : ℂ) *
        (finiteComplexGaussianDriftWeight x.val c (b p.1) (w p.2) *
          finiteComplexLagrangeDeterminant (fun i => (x.val i : ℂ))
            (fun i => (b p.1 i : ℂ)) (w p.2)) ∂Q.prod R := by
  let times := Fin.cons (α := fun _ : Fin (m+1) => Time) 0 t
  let T := finiteGridLast 0 m t
  let Z (ω : Ω') (k : Fin m) (i : Fin n) := x.val i + B (ℓ i) (t k) ω
  let b (ω : Ω') (i : Fin n) := x.val i + B (ℓ i) T ω
  let w (ω : Ψ) (i : Fin n) := W (ι i) T ω
  let shift (y : Fin m → Fin n → ℝ) (k : Fin m) (i : Fin n) := y k i - c * (t k : ℝ)
  have hshift : Measurable shift := by
    apply Measurable.of_eval
    intro k
    apply Measurable.of_eval
    intro i
    have hm : Measurable (fun y : Fin m → Fin n → ℝ => y k i) :=
      (measurable_pi_apply i).comp (measurable_pi_apply k)
    exact hm.sub measurable_const
  have hsymShift (σ : Fin m → Equiv.Perm (Fin n)) (y : Fin m → Fin n → ℝ) :
      (G ∘ shift) (finiteRowCoordinatePerm σ y) = (G ∘ shift) y := by
    exact hsym σ (shift y)
  have hreal := hK.integral_grid_eq_brownian_vandermonde hY hB x h0 ℓ hℓ t ht hpos
    (G ∘ shift) (hG.comp hshift) C (fun y => hC (shift y)) hsymShift
  have hT : times (Fin.last m) = T := by cases m <;> rfl
  have hterminal : ∀ᵐ ω ∂Q, finiteChronologicalTerminalRow m x.val (Z ω) = b ω := by
    cases m with
    | zero =>
      filter_upwards [ae_all_iff.mpr (fun i : Fin n =>
        (hB.1 (ℓ i)).1.toIsPreBrownianReal.eval_zero_ae_eq_zero)] with ω hω
      funext i
      simp [finiteChronologicalTerminalRow, b, T, finiteGridLast, hω i]
    | succ m => exact Eventually.of_forall fun ω => finiteChronologicalTerminalRow_eq_last _ _
  have hGcomplex : Measurable (fun y => (G y : ℂ)) := Complex.continuous_ofReal.measurable.comp hG
  have hb := hB.integral_grid_complex_drift_product_brownian hW ℓ ι hℓ hι x.property.injective
    times (strictMono_finiteGridWithZero ht hpos).monotone rfl c (fun y => (G y : ℂ))
    hGcomplex C (fun y => by simpa only [Complex.norm_real] using hC y)
  have htimes (k : Fin m) : times k.succ = t k := rfl
  simp only [hT, htimes] at hb
  change (↑(∫ ω, (G ∘ shift) (fun k => (Y (t k) ω).val) ∂P) : ℂ) = _
  rw [hreal]
  refine (integral_complex_ofReal (μ:=Q) (f:=fun ω => (G ∘ shift) (Z ω) *
    vandermonde (finiteChronologicalTerminalRow m x.val (Z ω)) / vandermonde x.val)).symm.trans ?_
  refine Eq.trans ?_ hb.symm
  apply integral_congr_ae
  filter_upwards [hterminal] with ω hω
  change (↑((G ∘ shift) (Z ω) * vandermonde (finiteChronologicalTerminalRow m x.val (Z ω)) /
    vandermonde x.val) : ℂ) = (G (shift (Z ω)) : ℂ) *
      (↑(vandermonde (b ω) / vandermonde x.val) : ℂ)
  rw [hω, mul_div_assoc, Complex.ofReal_mul]
  rfl

end InfiniteDyson
