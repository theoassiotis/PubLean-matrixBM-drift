module

public import MatrixBMDrift.Section3Conditioning
public import Mathlib.Probability.Kernel.Composition.WithDensity

/-!
# Appendix B: labelled ordered time slices from a deterministic interior start

This module treats one concrete initial law: a deterministic strict interior
configuration. It records actual observations at increasing positive times and
the exact telescoping of the source's Doob transition densities. It does not
assert a continuous-space Eynard--Mehta correlation theorem.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Topology ProbabilityTheory ENNReal
open Filter MeasureTheory ProbabilityTheory

namespace MatrixBMDrift.AppendixB

/-- The cumulative chronological observation times, given positive increments. -/
def observationTime (dt : ℕ → Time) : ℕ → Time
  | 0 => 0
  | m + 1 => observationTime dt m + dt m

theorem observationTime_mono (dt : ℕ → Time) : Monotone (observationTime dt) :=
  monotone_nat_of_le_succ fun m => le_add_of_nonneg_right (show 0 ≤ dt m from zero_le)

@[simp]
theorem observationTime_sub (dt : ℕ → Time) (m : ℕ) :
    observationTime dt (m+1) - observationTime dt m = dt m := by
  simp only [observationTime, add_tsub_cancel_left]

/-- Labelled time-slice rows; the empty schedule has a single empty configuration. -/
def SliceState (n : ℕ) : ℕ → Type
  | 0 => PUnit
  | m + 1 => SliceState n m × Row n

instance measurableSpace_sliceState (n : ℕ) : (m : ℕ) → MeasurableSpace (SliceState n m)
  | 0 => inferInstanceAs (MeasurableSpace PUnit)
  | m + 1 => @Prod.instMeasurableSpace (SliceState n m) (Row n)
      (measurableSpace_sliceState n m) inferInstance

/-- The last row, using the deterministic initial row for an empty schedule. -/
def lastRow {n : ℕ} (x : Row n) : (m : ℕ) → SliceState n m → Row n
  | 0, _ => x
  | _ + 1, z => z.2

theorem measurable_lastRow {n : ℕ} (x : Row n) (m : ℕ) : Measurable (lastRow x m) := by
  cases m with
  | zero => exact measurable_const
  | succ m => exact measurable_snd

 
def timeSliceObservation {n : ℕ} (dt : ℕ → Time) :
    (m : ℕ) → EnsemblePath n → SliceState n m
  | 0, _ => PUnit.unit
  | m + 1, w => (timeSliceObservation dt m w, observe (observationTime dt (m+1)) w)

theorem measurable_timeSliceObservation_past {n : ℕ} (dt : ℕ → Time) (m : ℕ) :
    Measurable[naturalPast (observe (n := n)) (observationTime dt m)]
      (timeSliceObservation dt m) := by
  induction m with
  | zero => exact measurable_const
  | succ m ih =>
    exact (ih.mono (naturalPast_observe_mono
      (observationTime_mono dt (Nat.le_succ m))) le_rfl).prodMk
        (measurable_observe_naturalPast le_rfl)

theorem measurable_timeSliceObservation {n : ℕ} (dt : ℕ → Time) (m : ℕ) :
    Measurable (timeSliceObservation (n := n) dt m) :=
  (measurable_timeSliceObservation_past dt m).mono (naturalPast_observe_le _) le_rfl

/-- The product of the actual source transition-density formulae along the labelled rows. -/
def conditionedTransitionProduct {n : ℕ} (ψ : ℝ → ℝ → ℝ)
    (p : Time → ℝ → ℝ → ℝ) (rate x : Row n) (dt : ℕ → Time) :
    (m : ℕ) → SliceState n m → ℝ
  | 0, _ => 1
  | m + 1, z => conditionedTransitionProduct ψ p rate x dt m z.1 *
      generalConditionedDensity ψ p rate (dt m) (lastRow x m z.1) z.2

/-- The labelled scalar transition determinants, without Doob factors. -/
def scalarDeterminantProduct {n : ℕ} (p : Time → ℝ → ℝ → ℝ)
    (x : Row n) (dt : ℕ → Time) : (m : ℕ) → SliceState n m → ℝ
  | 0, _ => 1
  | m + 1, z => scalarDeterminantProduct p x dt m z.1 *
      (Matrix.of fun i j => p (dt m) (lastRow x m z.1 i) (z.2 j)).det

/-- The labelled row at observation number `i+1`. -/
def rowAt {n : ℕ} : (m : ℕ) → SliceState n m → Fin m → Row n
  | 0, _, i => Fin.elim0 i
  | m + 1, z, i => Fin.snoc (α := fun _ : Fin (m+1) => Row n) (rowAt m z.1) z.2 i

/-- The labelled starting row of each scalar transition determinant. -/
def previousRow {n : ℕ} (x : Row n) : (m : ℕ) → SliceState n m → Fin m → Row n
  | 0, _, i => Fin.elim0 i
  | m + 1, z, i => Fin.snoc (α := fun _ : Fin (m+1) => Row n) (previousRow x m z.1) (lastRow x m z.1) i

/-- The chronological scalar determinant product in explicit finite-product notation. -/
theorem scalarDeterminantProduct_eq_prod {n : ℕ}
    (p : Time → ℝ → ℝ → ℝ) (x : Row n) (dt : ℕ → Time)
    (m : ℕ) (z : SliceState n m) :
    scalarDeterminantProduct p x dt m z =
      ∏ a : Fin m, (Matrix.of fun i j =>
        p (dt a.val) (previousRow x m z a i) (rowAt m z a j)).det := by
  induction m with
  | zero => simp [scalarDeterminantProduct]
  | succ m ih =>
    obtain ⟨z, y⟩ := z
    change scalarDeterminantProduct p x dt m z * _ = _
    rw [ih z, Fin.prod_univ_castSucc]
    simp only [rowAt, previousRow, Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]

/-- The labelled coordinates are exactly the actual scheduled path observations. -/
theorem rowAt_timeSliceObservation {n : ℕ} (dt : ℕ → Time) (m : ℕ)
    (w : EnsemblePath n) (a : Fin m) :
    rowAt m (timeSliceObservation dt m w) a = observe (observationTime dt (a.val+1)) w := by
  induction m with
  | zero => exact Fin.elim0 a
  | succ m ih =>
    induction a using Fin.lastCases with
    | last => simp only [rowAt, timeSliceObservation, Fin.snoc_last, Fin.val_last]
    | cast a => simpa only [rowAt, timeSliceObservation, Fin.snoc_castSucc, Fin.val_castSucc] using ih a

/-- Every labelled row, together with the deterministic start, lies in a specified set. -/
def RowsIn {n : ℕ} (C : Set (Row n)) (x : Row n) : (m : ℕ) → SliceState n m → Prop
  | 0, _ => x ∈ C
  | m + 1, z => RowsIn C x m z.1 ∧ z.2 ∈ C

theorem lastRow_mem_of_rowsIn {n : ℕ} {C : Set (Row n)} {x : Row n}
    {m : ℕ} {z : SliceState n m} (hz : RowsIn C x m z) : lastRow x m z ∈ C := by
  cases m with
  | zero => exact hz
  | succ m => exact hz.2

/-- Exact Appendix-B determinant-product form: all intermediate Doob factors cancel.
The normalization is the actual eigenfunction determinant at the fixed initial row. -/
theorem conditionedTransitionProduct_eq_labelled_determinants {n : ℕ}
    (ψ : ℝ → ℝ → ℝ) (p : Time → ℝ → ℝ → ℝ) (rate x : Row n)
    (dt : ℕ → Time) (C : Set (Row n))
    (hH : ∀ y ∈ C, determinantH ψ rate y ≠ 0) (hx : x ∈ C)
    (m : ℕ) (z : SliceState n m) (hz : RowsIn C x m z) :
    conditionedTransitionProduct ψ p rate x dt m z =
      Real.exp (-(∑ i : Fin n, rate i) * (observationTime dt m : ℝ)) *
        (determinantH ψ rate (lastRow x m z) / determinantH ψ rate x) *
        scalarDeterminantProduct p x dt m z := by
  induction m with
  | zero => simp [conditionedTransitionProduct, observationTime, lastRow,
      scalarDeterminantProduct, div_self (hH x hx)]
  | succ m ih =>
    obtain ⟨z, y⟩ := z
    have hz0 := hz.1
    have hy := hz.2
    change conditionedTransitionProduct ψ p rate x dt m z *
      generalConditionedDensity ψ p rate (dt m) (lastRow x m z) y = _
    rw [ih z hz0, generalConditionedDensity]
    dsimp only [scalarDeterminantProduct, observationTime, lastRow]
    rw [NNReal.coe_add]
    have he : Real.exp (-(∑ i : Fin n, rate i) * ((observationTime dt m : ℝ) + (dt m : ℝ))) =
        Real.exp (-(∑ i : Fin n, rate i) * (observationTime dt m : ℝ)) *
          Real.exp (-(∑ i : Fin n, rate i) * (dt m : ℝ)) := by
      rw [mul_add, Real.exp_add]
    rw [he]
    have hl := hH _ (lastRow_mem_of_rowsIn hz0)
    dsimp only [lastRow] at hl
    field_simp [hl, hH x hx]

/-- Retain an arbitrary finite past observation in the genuine natural-history Markov law. -/
theorem retained_joint_law {Ω E B : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [MeasurableSpace B] {P : Measure Ω} {X : Time → Ω → E} {Q : MarkovSemigroup E}
    (h : HasMarkovLaw P X Q) {s t : Time} (hst : s ≤ t)
    (V : Ω → B) (hV : Measurable[naturalPast X s] V)
    (read : B → E) (hread : Measurable read)
    (heval : ∀ᵐ ω ∂P, read (V ω) = X s ω) :
    P.map (fun ω => (V ω, X t ω)) =
      (P.map V) ⊗ₘ ((Q.kernel (t-s)).comap read hread) := by
  let _ := h.1
  let _ := Q.isMarkov (t-s)
  have hVm : Measurable V := hV.mono (naturalPast_le X h.2.1 s) le_rfl
  apply Measure.ext_prod
  intro U W hU hW
  have hj := congrArg (fun ν : Measure E => ν W)
    (h.restrict_map_eq_bind hst (V ⁻¹' U) (hV hU))
  rw [Measure.map_apply (h.2.1 t) hW, Measure.restrict_apply ((h.2.1 t) hW),
    Measure.bind_apply hW (Q.kernel (t-s)).aemeasurable,
    lintegral_map ((Q.kernel (t-s)).measurable_coe hW) (h.2.1 s)] at hj
  rw [Measure.map_apply (hVm.prodMk (h.2.1 t)) (hU.prod hW), Set.mk_preimage_prod,
    Measure.compProd_apply_prod hU hW]
  simp only [Kernel.comap_apply]
  have hmap := setLIntegral_map (μ := P) hU
    (((Q.kernel (t-s)).measurable_coe hW).comp hread) hVm
  simp only [Function.comp_def] at hmap
  rw [hmap]
  calc
    _ = ∫⁻ ω in V ⁻¹' U, Q.kernel (t-s) (X s ω) W ∂P := by
      simpa only [Set.inter_comm] using hj
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_of_ae heval] with ω hω
      rw [hω]

/-- The actual finite observation law satisfies the chronological composition-product recursion. -/
theorem timeSliceLaw_succ {n : ℕ} (P : Measure (EnsemblePath n))
    (Q : MarkovSemigroup (Row n)) (hP : HasMarkovLaw P observe Q)
    (x : Row n) (hinit : ∀ᵐ w ∂P, observe 0 w = x) (dt : ℕ → Time) (m : ℕ) :
    P.map (timeSliceObservation dt (m+1)) =
      (P.map (timeSliceObservation dt m)) ⊗ₘ
        ((Q.kernel (dt m)).comap (lastRow x m) (measurable_lastRow x m)) := by
  have hread : ∀ᵐ w ∂P,
      lastRow x m (timeSliceObservation dt m w) = observe (observationTime dt m) w := by
    cases m with
    | zero =>
      filter_upwards [hinit] with w hw
      exact hw.symm
    | succ m => exact Filter.Eventually.of_forall fun _ => rfl
  have h := retained_joint_law hP (observationTime_mono dt (Nat.le_succ m))
    (timeSliceObservation dt m) (measurable_timeSliceObservation_past dt m)
    (lastRow x m) (measurable_lastRow x m) hread
  simpa only [observationTime_sub, timeSliceObservation] using h

/-- The empty actual history is the deterministic empty configuration. -/
theorem timeSliceLaw_zero {n : ℕ} (P : Measure (EnsemblePath n)) [IsProbabilityMeasure P]
    (dt : ℕ → Time) :
    P.map (timeSliceObservation (n := n) dt 0) = Measure.dirac PUnit.unit := by
  have h := Measure.map_const P (PUnit.unit : SliceState n 0)
  rw [measure_univ, one_smul] at h
  exact h

end MatrixBMDrift.AppendixB
