module

public import InfiniteDyson.FiniteGaussianCylinderDensity

/-! The finite common-drift Gaussian identity on actual Brownian observation
grids. The imaginary terminal vector is an independent product Gaussian law. -/

@[expose] public section
open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal BigOperators Topology

namespace InfiniteDyson
noncomputable section

private theorem fin_Iic_succ {m : ℕ} (k : Fin m) :
    Finset.Iic k.succ = insert 0 ((Finset.Iic k).image Fin.succ) := by
  ext j
  refine Fin.cases ?_ (fun i => ?_) j
  · simp
  · simp

/-- The recursive affine cumulative map is literally the partial-sum cylinder
used in the Gaussian common-drift calculation. -/
theorem finiteGaussianCumulativeRows_eq_partialSum {m n : ℕ}
    (x : Fin n → ℝ) (y : Fin m → Fin n → ℝ) (k : Fin m) (i : Fin n) :
    finiteGaussianCumulativeRows x y k i = x i + ∑ j ∈ Finset.Iic k, y j i := by
  induction m generalizing x with
  | zero => exact Fin.elim0 k
  | succ m ih =>
    refine Fin.cases ?_ (fun j => ?_) k
    · have hz : Finset.Iic (0 : Fin (m + 1)) = {0} := by
        ext j
        simp only [Finset.mem_Iic, Finset.mem_singleton]
        constructor
        · intro h
          apply Fin.ext
          have hj : j.val ≤ 0 := h
          exact Nat.eq_zero_of_le_zero hj
        · rintro rfl
          exact le_rfl
      simp [finiteGaussianCumulativeRows, hz]
    · simp only [finiteGaussianCumulativeRows, Fin.cons_succ]
      rw [ih, fin_Iic_succ]
      have hz : (0 : Fin (m + 1)) ∉ (Finset.Iic j).image Fin.succ := by simp
      rw [Finset.sum_insert hz, Finset.sum_image (by
        intro a ha b hb hab
        exact Fin.succ_inj.mp hab)]
      simp only [Fin.tail, Pi.add_apply]
      ring

theorem finiteGaussianCumulativeRows_eq_finiteBrownianCylinder {m n : ℕ}
    (x : Fin n → ℝ) (y : Fin m × Fin n → ℝ) :
    finiteGaussianCumulativeRows x (fun k i => y (k, i)) = finiteBrownianCylinder x y := by
  funext k i
  exact finiteGaussianCumulativeRows_eq_partialSum x _ k i

/-- Telescoping over every interval of a finite grid. -/
theorem finite_sum_grid_sub {m : ℕ} (b : Fin (m + 1) → ℝ) :
    (∑ k : Fin m, (b k.succ - b k.castSucc)) = b (Fin.last m) - b 0 := by
  have hfirst := Fin.sum_univ_succ b
  have hlast := Fin.sum_univ_castSucc b
  rw [Finset.sum_sub_distrib]
  linarith

/-- Telescoping through an individual observation time. -/
theorem finite_sum_Iic_grid_sub {m : ℕ} (b : Fin (m + 1) → ℝ) (k : Fin m) :
    (∑ j ∈ Finset.Iic k, (b j.succ - b j.castSucc)) = b k.succ - b 0 := by
  have h := congrFun (congrFun (finiteGaussianCumulativeRows_centered_sub
    (fun _ : Fin 1 => (0 : ℝ)) (fun j (_ : Fin 1) => b j)) k) 0
  rw [finiteGaussianCumulativeRows_eq_partialSum] at h
  simpa only [Pi.sub_apply, Pi.add_apply, zero_add] using h

/-- The sum of Brownian interval variances is the terminal elapsed time. -/
theorem finite_sum_grid_elapsed {m : ℕ} (t : Fin (m + 1) → Time)
    (ht : Monotone t) (hzero : t 0 = 0) :
    (∑ k : Fin m, (t k.succ - t k.castSucc)) = t (Fin.last m) := by
  apply NNReal.eq
  rw [NNReal.coe_sum]
  simp_rw [NNReal.coe_sub (ht (Fin.castSucc_le_succ _))]
  rw [finite_sum_grid_sub (fun j => (t j : ℝ)), hzero]
  simp

theorem finite_sum_Iic_grid_elapsed {m : ℕ} (t : Fin (m + 1) → Time)
    (ht : Monotone t) (hzero : t 0 = 0) (k : Fin m) :
    (∑ j ∈ Finset.Iic k, ((t j.succ - t j.castSucc : Time) : ℝ)) = (t k.succ : ℝ) := by
  simp_rw [NNReal.coe_sub (ht (Fin.castSucc_le_succ _))]
  rw [finite_sum_Iic_grid_sub (fun j => (t j : ℝ)) k, hzero]
  simp

/-- Actual Brownian grid increments reconstruct all observed positions and
terminal positions simultaneously outside one null set. -/
theorem BrownianFamily.ae_grid_reconstruction
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration Time mΩ} {B : Particles Ω} (hB : BrownianFamily P F B)
    {m n : ℕ} (ℓ : Fin n → ℤ) (x : Fin n → ℝ)
    (t : Fin (m + 1) → Time) (hzero : t 0 = 0) :
    ∀ᵐ ω ∂P,
      finiteBrownianCylinder x (fun a : Fin m × Fin n =>
        B (ℓ a.2) (t a.1.succ) ω - B (ℓ a.2) (t a.1.castSucc) ω) =
          (fun k i => x i + B (ℓ i) (t k.succ) ω) ∧
      finiteBrownianTerminal x (fun a : Fin m × Fin n =>
        B (ℓ a.2) (t a.1.succ) ω - B (ℓ a.2) (t a.1.castSucc) ω) =
          (fun i => x i + B (ℓ i) (t (Fin.last m)) ω) := by
  filter_upwards [ae_all_iff.mpr (fun i : Fin n =>
    (hB.1 (ℓ i)).1.toIsPreBrownianReal.eval_zero_ae_eq_zero)] with ω hω
  constructor
  · funext k i
    simp only [finiteBrownianCylinder]
    rw [finite_sum_Iic_grid_sub (fun j => B (ℓ i) (t j) ω) k]
    simp only [hzero, hω i, sub_zero]
  · funext i
    simp only [finiteBrownianTerminal]
    rw [finite_sum_grid_sub (fun j => B (ℓ i) (t j) ω)]
    simp only [hzero, hω i, sub_zero]


/-- Integrability of the common-drift determinant after pulling an actual
independent-increment law back to any sample space. -/
theorem integrable_finiteBrownianCylinder_complex_drift_of_increment_law
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [SigmaFinite P]
    {m n : ℕ} (x : Fin n → ℝ) (v : Fin m → ℝ≥0)
    (I : Ω → Fin m × Fin n → ℝ)
    (hI : MeasurePreserving I P (Measure.pi (fun a => gaussianReal 0 (v a.1))))
    (c : ℝ) (G : (Fin m → Fin n → ℝ) → ℂ) (hG : Measurable G)
    (C : ℝ) (hC : ∀ q, ‖G q‖ ≤ C) :
    Integrable (fun p : Ω × (Fin n → ℝ) =>
      G (finiteBrownianCylinder x (I p.1)) *
        (finiteComplexGaussianDriftWeight x c (finiteBrownianTerminal x (I p.1)) p.2 *
          finiteComplexLagrangeDeterminant (fun i => (x i : ℂ))
            (fun j => (finiteBrownianTerminal x (I p.1) j : ℂ)) p.2))
      (P.prod (Measure.pi (fun _ : Fin n => gaussianReal 0 (∑ k, v k)))) :=
  by
  have hJoint := hI.prod (MeasurePreserving.id (Measure.pi (fun _ : Fin n => gaussianReal 0 (∑ k, v k))))
  exact hJoint.integrable_comp_of_integrable (integrable_finiteBrownianCylinder_complex_drift x v c G hG C hC)

/-- Common drift on an actual increment sample space. The imaginary terminal
vector is independent by the displayed product law, and the signed real
Vandermonde ratio is exactly a complex cast. -/
theorem integral_finiteBrownianCylinder_complex_drift_of_increment_law
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [SigmaFinite P]
    {m n : ℕ} {x : Fin n → ℝ} (hx : Function.Injective x) (v : Fin m → ℝ≥0)
    (I : Ω → Fin m × Fin n → ℝ)
    (hI : MeasurePreserving I P (Measure.pi (fun a => gaussianReal 0 (v a.1))))
    (c : ℝ) (G : (Fin m → Fin n → ℝ) → ℂ) (hG : Measurable G)
    (C : ℝ) (hC : ∀ q, ‖G q‖ ≤ C) :
    (∫ p : Ω × (Fin n → ℝ),
      G (finiteBrownianCylinder x (I p.1)) *
        (finiteComplexGaussianDriftWeight x c (finiteBrownianTerminal x (I p.1)) p.2 *
          finiteComplexLagrangeDeterminant (fun i => (x i : ℂ))
            (fun j => (finiteBrownianTerminal x (I p.1) j : ℂ)) p.2)
      ∂P.prod (Measure.pi (fun _ : Fin n => gaussianReal 0 (∑ k, v k)))) =
      ∫ ω : Ω,
        G (fun k i => finiteBrownianCylinder x (I ω) k i - c * (∑ j ∈ Finset.Iic k, (v j : ℝ))) *
          ((InterlacingDiffusions.vandermonde (finiteBrownianTerminal x (I ω)) /
            InterlacingDiffusions.vandermonde x : ℝ) : ℂ) ∂P := by
  have hcore := integral_finiteBrownianCylinder_complex_drift hx v c G hG C hC
  simp only [complex_vandermonde_ofReal, ← Complex.ofReal_div] at hcore
  have hJoint := hI.prod (MeasurePreserving.id (Measure.pi (fun _ : Fin n => gaussianReal 0 (∑ k, v k))))
  have hleft := hJoint.hasLaw.integral_comp
    (integrable_finiteBrownianCylinder_complex_drift x v c G hG C hC).aestronglyMeasurable
  have hV : Measurable (fun y : Fin m × Fin n → ℝ =>
      InterlacingDiffusions.vandermonde (finiteBrownianTerminal x y)) :=
    InterlacingDiffusions.continuous_vandermonde.measurable.comp (measurable_finiteBrownianTerminal x)
  have hrightMeas : Measurable (fun y : Fin m × Fin n → ℝ =>
      G (fun k i => finiteBrownianCylinder x y k i - c * (∑ j ∈ Finset.Iic k, (v j : ℝ))) *
        ((InterlacingDiffusions.vandermonde (finiteBrownianTerminal x y) /
          InterlacingDiffusions.vandermonde x : ℝ) : ℂ)) := by
    apply Measurable.mul
    · apply hG.comp
      fun_prop
    · fun_prop
  have hright := hI.hasLaw.integral_comp hrightMeas.aestronglyMeasurable
  simpa only [Function.comp_def, Prod.map_fst, Prod.map_snd, id_eq] using
    hleft.trans (hcore.trans hright.symm)


/-- Actual real Brownian paths with independent imaginary Gaussian terminal
endpoints satisfy the integrability needed by the common-drift representation. -/
theorem BrownianFamily.integrable_grid_complex_drift
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration Time mΩ} {B : Particles Ω} (hB : BrownianFamily P F B)
    {m n : ℕ} (ℓ : Fin n → ℤ) (hℓ : Function.Injective ℓ)
    (x : Fin n → ℝ) (t : Fin (m + 1) → Time) (ht : Monotone t) (hzero : t 0 = 0)
    (c : ℝ) (G : (Fin m → Fin n → ℝ) → ℂ) (hG : Measurable G)
    (C : ℝ) (hC : ∀ q, ‖G q‖ ≤ C) :
    Integrable (fun p : Ω × (Fin n → ℝ) =>
      G (fun k i => x i + B (ℓ i) (t k.succ) p.1) *
        (finiteComplexGaussianDriftWeight x c
          (fun i => x i + B (ℓ i) (t (Fin.last m)) p.1) p.2 *
          finiteComplexLagrangeDeterminant (fun i => (x i : ℂ))
            (fun j => ((x j + B (ℓ j) (t (Fin.last m)) p.1 : ℝ) : ℂ)) p.2))
      (P.prod (Measure.pi (fun _ : Fin n => gaussianReal 0 (t (Fin.last m))))) := by
  have : IsProbabilityMeasure P := ((hB.1 0).1.toIsPreBrownianReal.hasLaw_eval 0).isProbabilityMeasure
  have hi := integrable_finiteBrownianCylinder_complex_drift_of_increment_law P x
    (fun k : Fin m => t k.succ - t k.castSucc)
    (fun ω a => B (ℓ a.2) (t a.1.succ) ω - B (ℓ a.2) (t a.1.castSucc) ω)
    (hB.measurePreserving_grid_increments ℓ hℓ t ht) c G hG C hC
  rw [finite_sum_grid_elapsed t ht hzero] at hi
  have hr := (Measure.quasiMeasurePreserving_fst
    (μ := P) (ν := Measure.pi (fun _ : Fin n => gaussianReal 0 (t (Fin.last m))))).ae (hB.ae_grid_reconstruction ℓ x t hzero)
  apply hi.congr
  filter_upwards [hr] with p hp
  rw [hp.1, hp.2]

/-- The finite-grid common-drift identity for the actual supplied Brownian
family. All dimensions, including empty observation grids, are permitted.
The only shift on the real side is the source's `-c t` path shift. -/
theorem BrownianFamily.integral_grid_complex_drift
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration Time mΩ} {B : Particles Ω} (hB : BrownianFamily P F B)
    {m n : ℕ} (ℓ : Fin n → ℤ) (hℓ : Function.Injective ℓ)
    {x : Fin n → ℝ} (hx : Function.Injective x)
    (t : Fin (m + 1) → Time) (ht : Monotone t) (hzero : t 0 = 0)
    (c : ℝ) (G : (Fin m → Fin n → ℝ) → ℂ) (hG : Measurable G)
    (C : ℝ) (hC : ∀ q, ‖G q‖ ≤ C) :
    (∫ p : Ω × (Fin n → ℝ),
      G (fun k i => x i + B (ℓ i) (t k.succ) p.1) *
        (finiteComplexGaussianDriftWeight x c
          (fun i => x i + B (ℓ i) (t (Fin.last m)) p.1) p.2 *
          finiteComplexLagrangeDeterminant (fun i => (x i : ℂ))
            (fun j => ((x j + B (ℓ j) (t (Fin.last m)) p.1 : ℝ) : ℂ)) p.2)
      ∂P.prod (Measure.pi (fun _ : Fin n => gaussianReal 0 (t (Fin.last m))))) =
      ∫ ω : Ω,
        G (fun k i => x i + B (ℓ i) (t k.succ) ω - c * (t k.succ : ℝ)) *
          ((InterlacingDiffusions.vandermonde (fun i => x i + B (ℓ i) (t (Fin.last m)) ω) /
            InterlacingDiffusions.vandermonde x : ℝ) : ℂ) ∂P := by
  have : IsProbabilityMeasure P := ((hB.1 0).1.toIsPreBrownianReal.hasLaw_eval 0).isProbabilityMeasure
  let I : Ω → Fin m × Fin n → ℝ := fun ω a =>
    B (ℓ a.2) (t a.1.succ) ω - B (ℓ a.2) (t a.1.castSucc) ω
  have h := integral_finiteBrownianCylinder_complex_drift_of_increment_law P hx
    (fun k : Fin m => t k.succ - t k.castSucc) I
    (hB.measurePreserving_grid_increments ℓ hℓ t ht) c G hG C hC
  rw [finite_sum_grid_elapsed t ht hzero] at h
  have hr := hB.ae_grid_reconstruction ℓ x t hzero
  have hrprod := (Measure.quasiMeasurePreserving_fst
    (μ := P) (ν := Measure.pi (fun _ : Fin n => gaussianReal 0 (t (Fin.last m))))).ae hr
  have hleft :
      (∫ p : Ω × (Fin n → ℝ),
        G (fun k i => x i + B (ℓ i) (t k.succ) p.1) *
          (finiteComplexGaussianDriftWeight x c
            (fun i => x i + B (ℓ i) (t (Fin.last m)) p.1) p.2 *
            finiteComplexLagrangeDeterminant (fun i => (x i : ℂ))
              (fun j => ((x j + B (ℓ j) (t (Fin.last m)) p.1 : ℝ) : ℂ)) p.2)
        ∂P.prod (Measure.pi (fun _ : Fin n => gaussianReal 0 (t (Fin.last m))))) =
      ∫ p : Ω × (Fin n → ℝ),
        G (finiteBrownianCylinder x (I p.1)) *
          (finiteComplexGaussianDriftWeight x c (finiteBrownianTerminal x (I p.1)) p.2 *
            finiteComplexLagrangeDeterminant (fun i => (x i : ℂ))
              (fun j => (finiteBrownianTerminal x (I p.1) j : ℂ)) p.2)
        ∂P.prod (Measure.pi (fun _ : Fin n => gaussianReal 0 (t (Fin.last m)))) := by
    apply integral_congr_ae
    filter_upwards [hrprod] with p hp
    dsimp only [I]
    rw [hp.1, hp.2]
  refine hleft.trans (h.trans ?_)
  apply integral_congr_ae
  filter_upwards [hr] with ω hω
  dsimp only [I]
  rw [hω.1, hω.2]
  simp only [finite_sum_Iic_grid_elapsed t ht hzero]


/-- The actual terminal vector of any finite distinct Brownian subfamily has
its independent Gaussian product law. -/
theorem BrownianFamily.hasLaw_eval_vector
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration Time mΩ} {B : Particles Ω} (hB : BrownianFamily P F B)
    {n : ℕ} (ℓ : Fin n → ℤ) (hℓ : Function.Injective ℓ) (T : Time) :
    HasLaw (fun ω i => B (ℓ i) T ω)
      (Measure.pi (fun _ : Fin n => gaussianReal 0 T)) P := by
  apply iIndepFun.hasLaw_pi
  · intro i
    exact (hB.1 (ℓ i)).1.toIsPreBrownianReal.hasLaw_eval T
  · exact (hB.2.1.precomp hℓ).comp (fun _ f => f T) (by intro i; fun_prop)

theorem BrownianFamily.measurePreserving_eval_vector
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration Time mΩ} {B : Particles Ω} (hB : BrownianFamily P F B)
    {n : ℕ} (ℓ : Fin n → ℤ) (hℓ : Function.Injective ℓ) (T : Time) :
    MeasurePreserving (fun ω i => B (ℓ i) T ω) P
      (Measure.pi (fun _ : Fin n => gaussianReal 0 T)) := by
  apply (hB.hasLaw_eval_vector ℓ hℓ T).measurePreserving
  apply measurable_pi_iff.mpr
  intro i
  exact (hB.stronglyAdapted (ℓ i) T).measurable.mono (F.le _) le_rfl

/-- Full complex Brownian common-drift integrability on the actual product of
two supplied Brownian sample spaces. Product independence is the only relation
between the two families. -/
theorem BrownianFamily.integrable_grid_complex_drift_product_brownian
    {Ω Ψ : Type*} [mΩ : MeasurableSpace Ω] [mΨ : MeasurableSpace Ψ]
    {P : Measure Ω} {Q : Measure Ψ}
    {F : Filtration Time mΩ} {H : Filtration Time mΨ} {B : Particles Ω} {W : Particles Ψ}
    (hB : BrownianFamily P F B) (hW : BrownianFamily Q H W)
    {m n : ℕ} (ℓ ι : Fin n → ℤ) (hℓ : Function.Injective ℓ) (hι : Function.Injective ι)
    (x : Fin n → ℝ) (t : Fin (m + 1) → Time) (ht : Monotone t) (hzero : t 0 = 0)
    (c : ℝ) (G : (Fin m → Fin n → ℝ) → ℂ) (hG : Measurable G)
    (C : ℝ) (hC : ∀ q, ‖G q‖ ≤ C) :
    Integrable (fun p : Ω × Ψ =>
      G (fun k i => x i + B (ℓ i) (t k.succ) p.1) *
        (finiteComplexGaussianDriftWeight x c
          (fun i => x i + B (ℓ i) (t (Fin.last m)) p.1)
          (fun i => W (ι i) (t (Fin.last m)) p.2) *
          finiteComplexLagrangeDeterminant (fun i => (x i : ℂ))
            (fun j => ((x j + B (ℓ j) (t (Fin.last m)) p.1 : ℝ) : ℂ))
            (fun i => W (ι i) (t (Fin.last m)) p.2))) (P.prod Q) := by
  have : IsProbabilityMeasure P := ((hB.1 0).1.toIsPreBrownianReal.hasLaw_eval 0).isProbabilityMeasure
  have : IsProbabilityMeasure Q := ((hW.1 0).1.toIsPreBrownianReal.hasLaw_eval 0).isProbabilityMeasure
  have hpres := (MeasurePreserving.id P).prod
    (hW.measurePreserving_eval_vector ι hι (t (Fin.last m)))
  exact hpres.integrable_comp_of_integrable
    (hB.integrable_grid_complex_drift ℓ hℓ x t ht hzero c G hG C hC)

/-- Exact source common-drift identity with actual independent real and
imaginary Brownian families, on their product probability space. -/
theorem BrownianFamily.integral_grid_complex_drift_product_brownian
    {Ω Ψ : Type*} [mΩ : MeasurableSpace Ω] [mΨ : MeasurableSpace Ψ]
    {P : Measure Ω} {Q : Measure Ψ}
    {F : Filtration Time mΩ} {H : Filtration Time mΨ} {B : Particles Ω} {W : Particles Ψ}
    (hB : BrownianFamily P F B) (hW : BrownianFamily Q H W)
    {m n : ℕ} (ℓ ι : Fin n → ℤ) (hℓ : Function.Injective ℓ) (hι : Function.Injective ι)
    {x : Fin n → ℝ} (hx : Function.Injective x)
    (t : Fin (m + 1) → Time) (ht : Monotone t) (hzero : t 0 = 0)
    (c : ℝ) (G : (Fin m → Fin n → ℝ) → ℂ) (hG : Measurable G)
    (C : ℝ) (hC : ∀ q, ‖G q‖ ≤ C) :
    (∫ p : Ω × Ψ,
      G (fun k i => x i + B (ℓ i) (t k.succ) p.1) *
        (finiteComplexGaussianDriftWeight x c
          (fun i => x i + B (ℓ i) (t (Fin.last m)) p.1)
          (fun i => W (ι i) (t (Fin.last m)) p.2) *
          finiteComplexLagrangeDeterminant (fun i => (x i : ℂ))
            (fun j => ((x j + B (ℓ j) (t (Fin.last m)) p.1 : ℝ) : ℂ))
            (fun i => W (ι i) (t (Fin.last m)) p.2)) ∂P.prod Q) =
      ∫ ω : Ω,
        G (fun k i => x i + B (ℓ i) (t k.succ) ω - c * (t k.succ : ℝ)) *
          ((InterlacingDiffusions.vandermonde (fun i => x i + B (ℓ i) (t (Fin.last m)) ω) /
            InterlacingDiffusions.vandermonde x : ℝ) : ℂ) ∂P := by
  have : IsProbabilityMeasure P := ((hB.1 0).1.toIsPreBrownianReal.hasLaw_eval 0).isProbabilityMeasure
  have : IsProbabilityMeasure Q := ((hW.1 0).1.toIsPreBrownianReal.hasLaw_eval 0).isProbabilityMeasure
  have hpres := (MeasurePreserving.id P).prod
    (hW.measurePreserving_eval_vector ι hι (t (Fin.last m)))
  have hpull := hpres.hasLaw.integral_comp
    (hB.integrable_grid_complex_drift ℓ hℓ x t ht hzero c G hG C hC).aestronglyMeasurable
  have hsource := hB.integral_grid_complex_drift ℓ hℓ hx t ht hzero c G hG C hC
  simpa only [Function.comp_def, Prod.map_fst, Prod.map_snd, id_eq] using hpull.trans hsource

/-- Unshifted finite complex Brownian representation on the supplied real
Brownian grid, with the exact signed terminal Vandermonde ratio. -/
theorem BrownianFamily.integral_grid_complex_unshifted
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration Time mΩ} {B : Particles Ω} (hB : BrownianFamily P F B)
    {m n : ℕ} (ℓ : Fin n → ℤ) (hℓ : Function.Injective ℓ)
    {x : Fin n → ℝ} (hx : Function.Injective x)
    (t : Fin (m + 1) → Time) (ht : Monotone t) (hzero : t 0 = 0)
    (G : (Fin m → Fin n → ℝ) → ℂ) (hG : Measurable G)
    (C : ℝ) (hC : ∀ q, ‖G q‖ ≤ C) :
    (∫ p : Ω × (Fin n → ℝ),
      G (fun k i => x i + B (ℓ i) (t k.succ) p.1) *
        finiteComplexLagrangeDeterminant (fun i => (x i : ℂ))
          (fun j => ((x j + B (ℓ j) (t (Fin.last m)) p.1 : ℝ) : ℂ)) p.2
      ∂P.prod (Measure.pi (fun _ : Fin n => gaussianReal 0 (t (Fin.last m))))) =
      ∫ ω : Ω, G (fun k i => x i + B (ℓ i) (t k.succ) ω) *
        ((InterlacingDiffusions.vandermonde (fun i => x i + B (ℓ i) (t (Fin.last m)) ω) /
          InterlacingDiffusions.vandermonde x : ℝ) : ℂ) ∂P := by
  simpa only [finiteComplexGaussianDriftWeight, Complex.ofReal_zero, neg_zero, zero_mul,
    Complex.exp_zero, one_mul, sub_zero] using
    hB.integral_grid_complex_drift ℓ hℓ hx t ht hzero 0 G hG C hC


/-- The signed terminal Vandermonde ratio times an arbitrary bounded shifted
real-grid observable is integrable. No chamber restriction or positivity of
the Vandermonde weight is assumed. -/
theorem BrownianFamily.integrable_grid_shifted_vandermonde_ratio
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration Time mΩ} {B : Particles Ω} (hB : BrownianFamily P F B)
    {m n : ℕ} (ℓ : Fin n → ℤ) (hℓ : Function.Injective ℓ)
    (x : Fin n → ℝ) (t : Fin (m + 1) → Time) (c : ℝ)
    (G : (Fin m → Fin n → ℝ) → ℂ) (hG : Measurable G)
    (C : ℝ) (hC : ∀ q, ‖G q‖ ≤ C) :
    Integrable (fun ω : Ω =>
      G (fun k i => x i + B (ℓ i) (t k.succ) ω - c * (t k.succ : ℝ)) *
        ((InterlacingDiffusions.vandermonde (fun i => x i + B (ℓ i) (t (Fin.last m)) ω) /
          InterlacingDiffusions.vandermonde x : ℝ) : ℂ)) P := by
  have hTerm := hB.measurePreserving_eval_vector ℓ hℓ (t (Fin.last m))
  have hi := hTerm.integrable_comp_of_integrable
    (InterlacingDiffusions.integrable_vandermonde_gaussian x (t (Fin.last m)))
  have hobs : Measurable (fun ω : Ω =>
      G (fun k i => x i + B (ℓ i) (t k.succ) ω - c * (t k.succ : ℝ))) := by
    apply hG.comp
    apply measurable_pi_iff.mpr
    intro k
    apply measurable_pi_iff.mpr
    intro i
    exact (measurable_const.add
      ((hB.stronglyAdapted (ℓ i) (t k.succ)).measurable.mono (F.le _) le_rfl)).sub_const _
  have h := ((Complex.ofRealCLM.integrable_comp hi).div_const
    (InterlacingDiffusions.vandermonde x : ℂ)).bdd_mul hobs.aestronglyMeasurable
      (Eventually.of_forall fun ω => hC _)
  simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_div] using h

end
end InfiniteDyson
