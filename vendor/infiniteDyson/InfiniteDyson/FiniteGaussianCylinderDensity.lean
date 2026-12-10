module

public import InfiniteDyson.FiniteComplexBrownianDrift
public import InfiniteDyson.FiniteGaussianAntisymmetrization
public import Mathlib.MeasureTheory.Group.Prod

/-! The actual chronological Gaussian endpoint density is the affine image of
independent increments. The cumulative affine map preserves product Lebesgue
measure by successive triangular shears. -/

@[expose] public section
open Filter MeasureTheory ProbabilityTheory Set Function
open scoped NNReal ENNReal BigOperators Topology

namespace InfiniteDyson
noncomputable section

/-- Chronological positions obtained by successively adding increment rows. -/
def finiteGaussianCumulativeRows {n : ℕ} : {m : ℕ} → (Fin n → ℝ) →
    (Fin m → Fin n → ℝ) → (Fin m → Fin n → ℝ)
  | 0, _, _ => Fin.elim0
  | _m + 1, x, y => Fin.cons (x + y 0)
      (finiteGaussianCumulativeRows (x + y 0) (Fin.tail y))

/-- The inverse affine map takes successive row differences. -/
def finiteGaussianDifferenceRows {n : ℕ} : {m : ℕ} → (Fin n → ℝ) →
    (Fin m → Fin n → ℝ) → (Fin m → Fin n → ℝ)
  | 0, _, _ => Fin.elim0
  | _m + 1, x, y => Fin.cons (y 0 - x)
      (finiteGaussianDifferenceRows (y 0) (Fin.tail y))

theorem finiteGaussianDifferenceRows_cumulative {m n : ℕ}
    (x : Fin n → ℝ) (y : Fin m → Fin n → ℝ) :
    finiteGaussianDifferenceRows x (finiteGaussianCumulativeRows x y) = y := by
  induction m generalizing x with
  | zero => exact Subsingleton.elim _ _
  | succ m ih =>
    funext k
    refine Fin.cases ?_ (fun j => ?_) k
    · simp [finiteGaussianCumulativeRows, finiteGaussianDifferenceRows]
    · simpa only [finiteGaussianCumulativeRows, finiteGaussianDifferenceRows,
        Fin.cons_zero, Fin.tail_cons, Fin.cons_succ, Fin.tail] using congrFun (ih (x + y 0) (Fin.tail y)) j

theorem finiteGaussianCumulativeRows_difference {m n : ℕ}
    (x : Fin n → ℝ) (y : Fin m → Fin n → ℝ) :
    finiteGaussianCumulativeRows x (finiteGaussianDifferenceRows x y) = y := by
  induction m generalizing x with
  | zero => exact Subsingleton.elim _ _
  | succ m ih =>
    funext k
    refine Fin.cases ?_ (fun j => ?_) k
    · simp [finiteGaussianCumulativeRows, finiteGaussianDifferenceRows]
    · simpa only [finiteGaussianCumulativeRows, finiteGaussianDifferenceRows,
        Fin.cons_zero, Fin.tail_cons, Fin.cons_succ, add_sub_cancel, Fin.tail] using
        congrFun (ih (y 0) (Fin.tail y)) j

theorem continuous_finiteGaussianCumulativeRows {m n : ℕ} :
    Continuous (fun p : (Fin n → ℝ) × (Fin m → Fin n → ℝ) =>
      finiteGaussianCumulativeRows p.1 p.2) := by
  induction m with
  | zero => exact continuous_const
  | succ m ih =>
    have hh : Continuous (fun p : (Fin n → ℝ) × (Fin (m + 1) → Fin n → ℝ) =>
        p.1 + p.2 0) := by fun_prop
    have ht : Continuous (fun p : (Fin n → ℝ) × (Fin (m + 1) → Fin n → ℝ) =>
        Fin.tail p.2) := by fun_prop
    apply continuous_pi
    intro k
    refine Fin.cases ?_ (fun j => ?_) k
    · exact hh
    · exact (continuous_apply j).comp (ih.comp (hh.prodMk ht))

theorem continuous_finiteGaussianDifferenceRows {m n : ℕ} :
    Continuous (fun p : (Fin n → ℝ) × (Fin m → Fin n → ℝ) =>
      finiteGaussianDifferenceRows p.1 p.2) := by
  induction m with
  | zero => exact continuous_const
  | succ m ih =>
    have hh : Continuous (fun p : (Fin n → ℝ) × (Fin (m + 1) → Fin n → ℝ) =>
        p.2 0 - p.1) := by fun_prop
    have h0 : Continuous (fun p : (Fin n → ℝ) × (Fin (m + 1) → Fin n → ℝ) =>
        p.2 0) := by fun_prop
    have ht : Continuous (fun p : (Fin n → ℝ) × (Fin (m + 1) → Fin n → ℝ) =>
        Fin.tail p.2) := by fun_prop
    apply continuous_pi
    intro k
    refine Fin.cases ?_ (fun j => ?_) k
    · exact hh
    · exact (continuous_apply j).comp (ih.comp (h0.prodMk ht))

/-- The cumulative increment transformation is a measurable affine bijection. -/
def finiteGaussianCumulativeEquiv {m n : ℕ} (x : Fin n → ℝ) :
    (Fin m → Fin n → ℝ) ≃ᵐ (Fin m → Fin n → ℝ) where
  toFun := finiteGaussianCumulativeRows x
  invFun := finiteGaussianDifferenceRows x
  left_inv := finiteGaussianDifferenceRows_cumulative x
  right_inv := finiteGaussianCumulativeRows_difference x
  measurable_toFun := (continuous_finiteGaussianCumulativeRows.comp (continuous_const.prodMk continuous_id)).measurable
  measurable_invFun := (continuous_finiteGaussianDifferenceRows.comp (continuous_const.prodMk continuous_id)).measurable

/-- Triangular cumulative addition preserves the actual product Lebesgue
measure on all observation rows. -/
theorem measurePreserving_finiteGaussianCumulativeRows {m n : ℕ} (x : Fin n → ℝ) :
    MeasurePreserving (finiteGaussianCumulativeRows (m := m) x) volume volume := by
  induction m generalizing x with
  | zero =>
    have he : finiteGaussianCumulativeRows (m := 0) x = id := Subsingleton.elim _ _
    rw [he]
    exact MeasurePreserving.id volume
  | succ m ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => Fin n → ℝ) 0
    have he : MeasurePreserving e volume (volume.prod volume) :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => Fin n → ℝ) 0
    have htranslate : MeasurePreserving
        (fun p : (Fin n → ℝ) × (Fin m → Fin n → ℝ) => (x + p.1, p.2))
        (volume.prod volume) (volume.prod volume) :=
      (measurePreserving_add_left volume x).prod (MeasurePreserving.id volume)
    have hskew : MeasurePreserving
        (fun p : (Fin n → ℝ) × (Fin m → Fin n → ℝ) =>
          (p.1, finiteGaussianCumulativeRows p.1 p.2))
        (volume.prod volume) (volume.prod volume) :=
      (MeasurePreserving.id volume).skew_product continuous_finiteGaussianCumulativeRows.measurable
        (Eventually.of_forall fun a => (ih a).map_eq)
    have hp := (he.symm e).comp (hskew.comp (htranslate.comp he))
    convert hp using 1
    ext y k
    refine Fin.cases ?_ (fun j => ?_) k <;>
      simp [e, finiteGaussianCumulativeRows, MeasurableEquiv.piFinSuccAbove_symm_apply,
        MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv]


/-- Successive differences use precisely the previous-row convention of the
chronological chamber chain. -/
theorem finiteGaussianDifferenceRows_eq_previous {m n : ℕ}
    (x : Fin n → ℝ) (ys : Fin m → Fin n → ℝ) (k : Fin m) :
    finiteGaussianDifferenceRows x ys k = ys k - finiteChronologicalPreviousRow x ys k := by
  induction m generalizing x with
  | zero => exact Fin.elim0 k
  | succ m ih =>
    refine Fin.cases ?_ (fun j => ?_) k
    · simp [finiteGaussianDifferenceRows, finiteChronologicalPreviousRow]
    · simp only [finiteGaussianDifferenceRows, Fin.cons_succ]
      rw [ih]
      congr 1
      rw [finiteChronologicalPreviousRow_eq_cons, finiteChronologicalPreviousRow_eq_cons,
        Fin.cons_self_tail]
      rfl

/-- The chronological terminal row is the starting row plus all increments. -/
theorem finiteChronologicalTerminalRow_cumulative {m n : ℕ}
    (x : Fin n → ℝ) (ys : Fin m → Fin n → ℝ) :
    finiteChronologicalTerminalRow m x (finiteGaussianCumulativeRows x ys) =
      x + ∑ k, ys k := by
  induction m generalizing x with
  | zero => simp [finiteChronologicalTerminalRow]
  | succ m ih =>
    simp only [finiteChronologicalTerminalRow, finiteGaussianCumulativeRows,
      Fin.cons_zero, Fin.tail_cons]
    rw [ih, Fin.sum_univ_succ]
    simp only [Fin.tail]
    abel

/-- The actual independent Gaussian row law has its product Lebesgue density. -/
theorem finite_gaussian_rows_eq_withDensity {m n : ℕ}
    (v : Fin m → ℝ≥0) (hv : ∀ k, v k ≠ 0) :
    Measure.pi (fun k => Measure.pi (fun _ : Fin n => gaussianReal 0 (v k))) =
      (volume : Measure (Fin m → Fin n → ℝ)).withDensity
        (fun y => ENNReal.ofReal (∏ k, ∏ i, gaussianPDFReal 0 (v k) (y k i))) := by
  symm
  apply finite_pi_withDensity_ofReal
    (fun _ : Fin m => (volume : Measure (Fin n → ℝ)))
    (fun k => Measure.pi (fun _ : Fin n => gaussianReal 0 (v k)))
    (fun k row => ∏ i, gaussianPDFReal 0 (v k) (row i))
  · intro k
    exact Integrable.fintype_prod (fun _ : Fin n => integrable_gaussianPDFReal 0 (v k))
  · intro k y
    exact Finset.prod_nonneg fun i hi => gaussianPDFReal_nonneg _ _ _
  · intro k
    apply finite_pi_withDensity_ofReal
      (fun _ : Fin n => (volume : Measure ℝ))
      (fun _ : Fin n => gaussianReal 0 (v k)) (fun _ y => gaussianPDFReal 0 (v k) y)
    · intro i
      exact integrable_gaussianPDFReal 0 (v k)
    · intro i y
      exact gaussianPDFReal_nonneg _ _ _
    · intro i
      exact (gaussianReal_of_var_ne_zero 0 (hv k)).symm

/-- Literal product of chronological Brownian transition densities. -/
def finiteGaussianChronologicalDensity {m n : ℕ} (x : Fin n → ℝ)
    (v : Fin m → ℝ≥0) (ys : Fin m → Fin n → ℝ) : ℝ :=
  ∏ k, finiteScalarProductKernel
    (fun a b => gaussianPDFReal a (v k) b)
    (finiteChronologicalPreviousRow x ys k) (ys k)

theorem finiteGaussianChronologicalDensity_nonneg {m n : ℕ}
    (x : Fin n → ℝ) (v : Fin m → ℝ≥0) (ys : Fin m → Fin n → ℝ) :
    0 ≤ finiteGaussianChronologicalDensity x v ys := by
  unfold finiteGaussianChronologicalDensity finiteScalarProductKernel
  exact Finset.prod_nonneg fun k hk => Finset.prod_nonneg fun i hi => gaussianPDFReal_nonneg _ _ _

theorem measurable_finiteGaussianChronologicalDensity {m n : ℕ}
    (x : Fin n → ℝ) (v : Fin m → ℝ≥0) :
    Measurable (finiteGaussianChronologicalDensity x v) := by
  unfold finiteGaussianChronologicalDensity finiteScalarProductKernel
  apply Finset.measurable_fun_prod
  intro k hk
  apply Finset.measurable_fun_prod
  intro i hi
  have hm : Measurable (fun ys : Fin m → Fin n → ℝ => finiteChronologicalPreviousRow x ys k i) :=
    (measurable_pi_apply i).comp (measurable_finiteChronologicalPreviousRow x k)
  fun_prop

theorem finiteGaussian_increment_density_difference {m n : ℕ}
    (x : Fin n → ℝ) (v : Fin m → ℝ≥0) (ys : Fin m → Fin n → ℝ) :
    (∏ k, ∏ i, gaussianPDFReal 0 (v k) (finiteGaussianDifferenceRows x ys k i)) =
      finiteGaussianChronologicalDensity x v ys := by
  unfold finiteGaussianChronologicalDensity finiteScalarProductKernel
  apply Finset.prod_congr rfl
  intro k hk
  apply Finset.prod_congr rfl
  intro i hi
  rw [finiteGaussianDifferenceRows_eq_previous]
  simp only [Pi.sub_apply, gaussianPDFReal_def, sub_zero]

/-- Cumulative independent Gaussian increments have exactly the chronological
transition-density law on all observed rows. -/
theorem measurePreserving_finiteGaussianCumulativeRows_density {m n : ℕ}
    (x : Fin n → ℝ) (v : Fin m → ℝ≥0) (hv : ∀ k, v k ≠ 0) :
    MeasurePreserving (finiteGaussianCumulativeRows x)
      (Measure.pi (fun k => Measure.pi (fun _ : Fin n => gaussianReal 0 (v k))))
      ((volume : Measure (Fin m → Fin n → ℝ)).withDensity
        (fun ys => ENNReal.ofReal (finiteGaussianChronologicalDensity x v ys))) := by
  have he := measurePreserving_equiv_withDensity (finiteGaussianCumulativeEquiv (m := m) x)
    (measurePreserving_finiteGaussianCumulativeRows x)
    (fun y : Fin m → Fin n → ℝ => ENNReal.ofReal (∏ k, ∏ i, gaussianPDFReal 0 (v k) (y k i)))
  rw [← finite_gaussian_rows_eq_withDensity v hv] at he
  change MeasurePreserving (finiteGaussianCumulativeRows x)
    (Measure.pi (fun k => Measure.pi (fun _ : Fin n => gaussianReal 0 (v k))))
    ((volume : Measure (Fin m → Fin n → ℝ)).withDensity
      (fun ys => ENNReal.ofReal (∏ k, ∏ i, gaussianPDFReal 0 (v k) (finiteGaussianDifferenceRows x ys k i)))) at he
  simpa only [finiteGaussian_increment_density_difference] using he

/-- Flattened grid increments and nested chronological rows carry the same
canonical independent Gaussian law. -/
theorem measurePreserving_finiteGaussian_increment_rows {m n : ℕ} (v : Fin m → ℝ≥0) :
    MeasurePreserving (fun y : Fin m × Fin n → ℝ => fun k i => y (k, i))
      (Measure.pi (fun a => gaussianReal 0 (v a.1)))
      (Measure.pi (fun k => Measure.pi (fun _ : Fin n => gaussianReal 0 (v k)))) := by
  refine ⟨by fun_prop, ?_⟩
  rw [show (fun y : Fin m × Fin n → ℝ => fun k i => y (k, i)) =
    ⇑(MeasurableEquiv.curry (Fin m) (Fin n) ℝ) from rfl]
  simpa only [Measure.infinitePi_eq_pi] using
    Measure.infinitePi_map_curry (fun k (_ : Fin n) => gaussianReal 0 (v k))


/-- Cumulative successive differences telescope to the observed rows. -/
theorem finiteGaussianCumulativeRows_sub {m n : ℕ}
    (b : Fin (m + 1) → Fin n → ℝ) :
    finiteGaussianCumulativeRows (b 0) (fun k : Fin m => b k.succ - b k.castSucc) =
      fun k : Fin m => b k.succ := by
  induction m with
  | zero => exact Subsingleton.elim _ _
  | succ m ih =>
    have hh : b 0 + (b (0 : Fin (m + 1)).succ - b (0 : Fin (m + 1)).castSucc) = b 1 := by
      simp only [Fin.succ_zero_eq_one, Fin.castSucc_zero]
      abel
    simp only [finiteGaussianCumulativeRows]
    rw [hh]
    funext k
    refine Fin.cases ?_ (fun j => ?_) k
    · rfl
    · have htail : Fin.tail (fun k : Fin (m + 1) => b k.succ - b k.castSucc) =
          (fun k : Fin m => Fin.tail b k.succ - Fin.tail b k.castSucc) := by
        funext k
        rfl
      rw [Fin.cons_succ, htail]
      simpa only [Fin.tail, Fin.succ_zero_eq_one] using congrFun (ih (Fin.tail b)) j

theorem finiteGaussianCumulativeRows_centered_sub {m n : ℕ}
    (x : Fin n → ℝ) (b : Fin (m + 1) → Fin n → ℝ) :
    finiteGaussianCumulativeRows x (fun k : Fin m => b k.succ - b k.castSucc) =
      fun k : Fin m => x + b k.succ - b 0 := by
  let d : Fin (m + 1) → Fin n → ℝ := fun k => x + b k - b 0
  have hd : d 0 = x := by dsimp only [d]; abel
  have hi (k : Fin m) : d k.succ - d k.castSucc = b k.succ - b k.castSucc := by
    dsimp only [d]
    abel
  simpa only [hd, hi, d] using finiteGaussianCumulativeRows_sub d

/-- Actual finite Brownian observation rows have the exact chronological
Gaussian transition-density law. Initial-time centering is explicit. -/
theorem BrownianFamily.hasLaw_grid_centered_positions_density
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration Time mΩ} {B : Particles Ω} (hB : BrownianFamily P F B)
    {m n : ℕ} (ℓ : Fin n → ℤ) (hℓ : Function.Injective ℓ)
    (x : Fin n → ℝ) (t : Fin (m + 1) → Time) (ht : Monotone t)
    (hv : ∀ k : Fin m, t k.succ - t k.castSucc ≠ 0) :
    HasLaw (fun ω => fun k : Fin m => fun i : Fin n =>
      x i + B (ℓ i) (t k.succ) ω - B (ℓ i) (t 0) ω)
      ((volume : Measure (Fin m → Fin n → ℝ)).withDensity
        (fun ys => ENNReal.ofReal (finiteGaussianChronologicalDensity x
          (fun k : Fin m => t k.succ - t k.castSucc) ys))) P := by
  have hinc := hB.hasLaw_grid_increments ℓ hℓ t ht
  have hrows := (measurePreserving_finiteGaussian_increment_rows
    (fun k : Fin m => t k.succ - t k.castSucc)).hasLaw.comp hinc
  have hpos := (measurePreserving_finiteGaussianCumulativeRows_density x
    (fun k : Fin m => t k.succ - t k.castSucc) hv).hasLaw.comp hrows
  convert hpos using 1
  funext ω
  exact (finiteGaussianCumulativeRows_centered_sub x (fun k i => B (ℓ i) (t k) ω)).symm

/-- The uncentered finite Brownian row law when the time grid starts at zero.
No path regularity, completion, or right continuity of the filtration is added. -/
theorem BrownianFamily.hasLaw_grid_positions_density
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration Time mΩ} {B : Particles Ω} (hB : BrownianFamily P F B)
    {m n : ℕ} (ℓ : Fin n → ℤ) (hℓ : Function.Injective ℓ)
    (x : Fin n → ℝ) (t : Fin (m + 1) → Time) (ht : Monotone t) (hzero : t 0 = 0)
    (hv : ∀ k : Fin m, t k.succ - t k.castSucc ≠ 0) :
    HasLaw (fun ω => fun k : Fin m => fun i : Fin n => x i + B (ℓ i) (t k.succ) ω)
      ((volume : Measure (Fin m → Fin n → ℝ)).withDensity
        (fun ys => ENNReal.ofReal (finiteGaussianChronologicalDensity x
          (fun k : Fin m => t k.succ - t k.castSucc) ys))) P := by
  apply (hB.hasLaw_grid_centered_positions_density ℓ hℓ x t ht hv).congr
  filter_upwards [ae_all_iff.mpr (fun i : Fin n =>
    (hB.1 (ℓ i)).1.toIsPreBrownianReal.eval_zero_ae_eq_zero)] with ω hω
  funext k i
  simp only [hzero, hω i, sub_zero]

end
end InfiniteDyson
