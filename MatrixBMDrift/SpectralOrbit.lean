module

public import MatrixBMDrift.MatrixGaussian
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.LinearAlgebra.Matrix.Gershgorin
public import Mathlib.Data.List.Sort
public import Mathlib.Topology.Sequences










@[expose] public section

open Filter Finset MeasureTheory Set Matrix Unitary
open scoped BigOperators Topology ComplexOrder

namespace MatrixBMDrift
noncomputable section

/-- The monic polynomial of an increasing nonnegative row, with multiplicities. -/
def spectralRowPolynomial {n : ℕ} (x : ClosedChamber n) : Polynomial ℝ :=
  ∏ i, (Polynomial.X - Polynomial.C (x.val i))

private theorem spectralRowPolynomial_roots {n : ℕ} (x : ClosedChamber n) :
    (spectralRowPolynomial x).roots = (Finset.univ : Finset (Fin n)).val.map x.val := by
  let s := (Finset.univ : Finset (Fin n)).val.map x.val
  have hp : (s.map (fun r => Polynomial.X - Polynomial.C r)).prod = spectralRowPolynomial x := by
    simp only [s, Multiset.map_map, Function.comp_def, spectralRowPolynomial]
    rfl
  rw [← hp]
  exact Polynomial.roots_multiset_prod_X_sub_C s

/-- Ordered roots of a monic polynomial are unique, also at collisions and zero. -/
theorem spectralRowPolynomial_injective (n : ℕ) : Function.Injective (@spectralRowPolynomial n) := by
  intro x y he
  have hm := congrArg Polynomial.roots he
  rw [spectralRowPolynomial_roots, spectralRowPolynomial_roots,
    Fin.univ_val_map, Fin.univ_val_map] at hm
  have hp := Multiset.coe_eq_coe.mp hm
  have hl : List.ofFn x.val = List.ofFn y.val :=
    hp.eq_of_pairwise' (List.sortedLE_ofFn_iff.mpr x.property.2).pairwise
      (List.sortedLE_ofFn_iff.mpr y.property.2).pairwise
  exact Subtype.ext (List.ofFn_injective hl)

/-- Products do not depend on the library's spectral reindexing and reversal. -/
@[to_additive /-- Sums do not depend on the library's spectral reindexing and reversal. -/]
theorem prod_ascendingEigenvalues {n : ℕ} (X : PSDMatrix n)
    {R : Type*} [CommMonoid R] (f : ℝ → R) :
    (∏ i : Fin n, f (X.property.1.eigenvalues i)) =
      ∏ i : Fin n, f ((ascendingEigenvalues X).val i) := by
  let e : Fin n ≃ Fin (Fintype.card (Fin n)) :=
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))).symm
  calc
    _ = ∏ i : Fin (Fintype.card (Fin n)), f (X.property.1.eigenvalues₀ i) :=
      Equiv.prod_comp e _
    _ = ∏ i : Fin n, f (X.property.1.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i)) :=
      (Equiv.prod_comp (finCongr (Fintype.card_fin n).symm) _).symm
    _ = _ := (Equiv.prod_comp (Fin.revPerm (n := n))
      (fun i => f (X.property.1.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i)))).symm

/-- The actual ascending spectrum factors the characteristic polynomial. -/
theorem charpoly_eq_ascendingEigenvalues {n : ℕ} (X : PSDMatrix n) :
    X.val.charpoly = ∏ i : Fin n,
      (Polynomial.X - Polynomial.C (((ascendingEigenvalues X).val i : ℝ) : ℂ)) := by
  rw [X.property.1.charpoly_eq]
  exact prod_ascendingEigenvalues X (fun t : ℝ => Polynomial.X - Polynomial.C (t : ℂ))

theorem charpoly_eval_ascendingEigenvalues {n : ℕ} (X : PSDMatrix n) (t : ℝ) :
    X.val.charpoly.eval (t : ℂ) =
      (((spectralRowPolynomial (ascendingEigenvalues X)).eval t : ℝ) : ℂ) := by
  rw [charpoly_eq_ascendingEigenvalues]
  simp only [spectralRowPolynomial, Polynomial.eval_prod, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, Complex.ofReal_prod, Complex.ofReal_sub]

 
theorem ascendingEigenvalues_eq_of_charpoly_eq {n : ℕ} {X Y : PSDMatrix n}
    (h : X.val.charpoly = Y.val.charpoly) : ascendingEigenvalues X = ascendingEigenvalues Y := by
  apply spectralRowPolynomial_injective n
  apply Polynomial.funext
  intro t
  apply Complex.ofReal_injective
  rw [← charpoly_eval_ascendingEigenvalues X t, ← charpoly_eval_ascendingEigenvalues Y t, h]

/-- The diagonal PSD representative of an arbitrary closed nonnegative row. -/
def spectralDiagonal {n : ℕ} (x : ClosedChamber n) : PSDMatrix n :=
  ⟨Matrix.diagonal (fun i => (x.val i : ℂ)), Matrix.PosSemidef.diagonal
    (fun i => by
      change (0 : ℂ) ≤ (x.val i : ℂ)
      exact Complex.zero_le_real.mpr (x.property.1 i))⟩

@[simp] theorem ascendingEigenvalues_spectralDiagonal {n : ℕ} (x : ClosedChamber n) :
    ascendingEigenvalues (spectralDiagonal x) = x := by
  apply spectralRowPolynomial_injective n
  apply Polynomial.funext
  intro t
  apply Complex.ofReal_injective
  rw [← charpoly_eval_ascendingEigenvalues (spectralDiagonal x) t]
  simp only [spectralDiagonal, Matrix.charpoly_diagonal, spectralRowPolynomial,
    Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    Complex.ofReal_prod, Complex.ofReal_sub]

theorem ascendingEigenvalues_surjective (n : ℕ) : Function.Surjective (@ascendingEigenvalues n) :=
  fun x => ⟨spectralDiagonal x, ascendingEigenvalues_spectralDiagonal x⟩

theorem continuous_spectralDiagonal (n : ℕ) : Continuous (@spectralDiagonal n) := by
  apply Continuous.subtype_mk
  exact (continuous_pi fun i => Complex.continuous_ofReal.comp
    ((continuous_apply i).comp continuous_subtype_val)).matrix_diagonal

/-- Unitary conjugation on the actual PSD state space. -/
def spectralConjugate {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) (X : PSDMatrix n) : PSDMatrix n :=
  ⟨U.val * X.val * (U.val)ᴴ, X.property.mul_mul_conjTranspose_same U.val⟩

theorem continuous_spectralConjugate (n : ℕ) :
    Continuous (fun p : Matrix.unitaryGroup (Fin n) ℂ × PSDMatrix n => spectralConjugate p.1 p.2) := by
  apply Continuous.subtype_mk
  have hU : Continuous (fun p : Matrix.unitaryGroup (Fin n) ℂ × PSDMatrix n => p.1.val) :=
    continuous_subtype_val.comp continuous_fst
  have hX : Continuous (fun p : Matrix.unitaryGroup (Fin n) ℂ × PSDMatrix n => p.2.val) :=
    continuous_subtype_val.comp continuous_snd
  exact (hU.matrix_mul hX).matrix_mul hU.matrix_conjTranspose

@[simp] theorem charpoly_spectralConjugate {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ)
    (X : PSDMatrix n) : (spectralConjugate U X).val.charpoly = X.val.charpoly := by
  change (U.val * X.val * (U.val)ᴴ).charpoly = _
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc]
  have hU : (U.val)ᴴ * U.val = 1 := Matrix.mem_unitaryGroup_iff'.mp U.property
  rw [hU, Matrix.one_mul]

@[simp] theorem ascendingEigenvalues_spectralConjugate {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n) ℂ) (X : PSDMatrix n) :
    ascendingEigenvalues (spectralConjugate U X) = ascendingEigenvalues X :=
  ascendingEigenvalues_eq_of_charpoly_eq (charpoly_spectralConjugate U X)

/-- Two PSD matrices have the same ordered spectrum exactly when they lie on
one unitary conjugacy orbit. -/
theorem ascendingEigenvalues_eq_iff_unitary_conjugate {n : ℕ} (X Y : PSDMatrix n) :
    ascendingEigenvalues X = ascendingEigenvalues Y ↔
      ∃ U : Matrix.unitaryGroup (Fin n) ℂ, spectralConjugate U X = Y := by
  constructor
  · intro hs
    have hc : X.val.charpoly = Y.val.charpoly := by
      rw [charpoly_eq_ascendingEigenvalues X, charpoly_eq_ascendingEigenvalues Y, hs]
    have heig := (X.property.1.eigenvalues_eq_eigenvalues_iff Y.property.1).mpr hc
    let U := Y.property.1.eigenvectorUnitary * star X.property.1.eigenvectorUnitary
    refine ⟨U, ?_⟩
    apply Subtype.ext
    change conjStarAlgAut ℂ _ U X.val = Y.val
    rw [show U = Y.property.1.eigenvectorUnitary * star X.property.1.eigenvectorUnitary from rfl,
      conjStarAlgAut_mul_apply, X.property.1.conjStarAlgAut_star_eigenvectorUnitary, heig]
    exact Y.property.1.spectral_theorem.symm
  · rintro ⟨U, rfl⟩
    exact (ascendingEigenvalues_spectralConjugate U X).symm

/-- Direct matrix-entry form of the equality-of-spectra orbit statement. -/
theorem exists_unitary_conjugate_of_ascendingEigenvalues_eq {n : ℕ} {X Y : PSDMatrix n}
    (h : ascendingEigenvalues X = ascendingEigenvalues Y) :
    ∃ U : Matrix.unitaryGroup (Fin n) ℂ, U.val * X.val * (U.val)ᴴ = Y.val := by
  obtain ⟨U, hU⟩ := (ascendingEigenvalues_eq_iff_unitary_conjugate X Y).mp h
  exact ⟨U, congrArg Subtype.val hU⟩

/-- An entrywise continuous bound for every eigenvalue. -/
def spectralEntryNormSum {n : ℕ} (X : PSDMatrix n) : ℝ := ∑ i, ∑ j, ‖X.val i j‖

theorem continuous_spectralEntryNormSum (n : ℕ) : Continuous (@spectralEntryNormSum n) := by
  change Continuous (fun X : PSDMatrix n => ∑ i : Fin n, ∑ j : Fin n, ‖X.val i j‖)
  apply continuous_finsetSum
  intro i _
  apply continuous_finsetSum
  intro j _
  exact (continuous_subtype_val.matrix_elem i j).norm

private theorem library_eigenvalue_norm_le {n : ℕ} (X : PSDMatrix n) (i : Fin n) :
    |X.property.1.eigenvalues i| ≤ spectralEntryNormSum X := by
  have hm : (X.property.1.eigenvalues i : ℂ) ∈ spectrum ℂ X.val := by
    rw [X.property.1.spectrum_eq_image_range]
    exact ⟨_, ⟨i, rfl⟩, rfl⟩
  have hlin : (X.property.1.eigenvalues i : ℂ) ∈ spectrum ℂ (Matrix.toLin' X.val) := by
    change (X.property.1.eigenvalues i : ℂ) ∈
      spectrum ℂ ((Matrix.toLinAlgEquiv (Pi.basisFun ℂ (Fin n))) X.val)
    rwa [AlgEquiv.spectrum_eq]
  have heg := Module.End.HasEigenvalue.of_mem_spectrum hlin
  obtain ⟨k, hk⟩ := eigenvalue_mem_ball heg
  simp only [Metric.mem_closedBall, dist_eq_norm] at hk
  have hrow : ‖(X.property.1.eigenvalues i : ℂ)‖ ≤ ∑ j, ‖X.val k j‖ := by
    calc
      _ ≤ ‖(X.property.1.eigenvalues i : ℂ) - X.val k k‖ + ‖X.val k k‖ :=
        norm_le_norm_sub_add _ _
      _ ≤ (∑ j ∈ univ.erase k, ‖X.val k j‖) + ‖X.val k k‖ := by linarith [hk]
      _ = _ := Finset.sum_erase_add _ _ (mem_univ k)
  have htotal : (∑ j, ‖X.val k j‖) ≤ spectralEntryNormSum X :=
    Finset.single_le_sum (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (mem_univ k)
  simpa only [Complex.norm_real, Real.norm_eq_abs] using hrow.trans htotal

theorem exists_library_ascendingEigenvalue {n : ℕ} (X : PSDMatrix n) (i : Fin n) :
    ∃ j : Fin n, (ascendingEigenvalues X).val i = X.property.1.eigenvalues j := by
  let e : Fin (Fintype.card (Fin n)) ≃ Fin n :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  refine ⟨e (Fin.cast (Fintype.card_fin n).symm i.rev), ?_⟩
  simp only [ascendingEigenvalues, Matrix.IsHermitian.eigenvalues]
  change X.property.1.eigenvalues₀ _ = X.property.1.eigenvalues₀ (e.symm (e _))
  rw [e.symm_apply_apply]

theorem ascendingEigenvalue_norm_le {n : ℕ} (X : PSDMatrix n) (i : Fin n) :
    |(ascendingEigenvalues X).val i| ≤ spectralEntryNormSum X := by
  obtain ⟨j, hj⟩ := exists_library_ascendingEigenvalue X i
  rw [hj]
  exact library_eigenvalue_norm_le X j

theorem isClosed_closedChamber (n : ℕ) : IsClosed (closedChamber n) := by
  have hnonneg : IsClosed {x : Row n | ∀ i, 0 ≤ x i} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  exact hnonneg.inter isClosed_monotone

private theorem isCompact_closedChamberBox (n : ℕ) (L U : ℝ) :
    IsCompact {x : ClosedChamber n | ∀ i, x.val i ∈ Icc L U} := by
  have hc := (isClosed_closedChamber n).isClosedEmbedding_subtypeVal.isCompact_preimage
    (isCompact_univ_pi (fun _ : Fin n => isCompact_Icc (a := L) (b := U)))
  convert hc using 1
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi]

private theorem continuous_spectralRowPolynomial_eval (n : ℕ) (t : ℝ) :
    Continuous (fun x : ClosedChamber n => (spectralRowPolynomial x).eval t) := by
  simp only [spectralRowPolynomial, Polynomial.eval_prod, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C]
  apply continuous_finsetProd
  intro i _
  exact continuous_const.sub ((continuous_apply i).comp continuous_subtype_val)

private theorem continuous_psd_charpoly_eval (n : ℕ) (z : ℂ) :
    Continuous (fun X : PSDMatrix n => X.val.charpoly.eval z) := by
  simp only [Matrix.eval_charpoly]
  exact (continuous_const.sub continuous_subtype_val).matrix_det

/-- Ordered PSD spectra are continuous in the matrix entries, including
collisions and singular matrices. -/
theorem continuous_ascendingEigenvalues (n : ℕ) : Continuous (@ascendingEigenvalues n) := by
  have : FirstCountableTopology (CMatrix n n) :=
    inferInstanceAs (FirstCountableTopology (Fin n → Fin n → ℂ))
  apply continuous_iff_seqContinuous.mpr
  intro Xs X hX
  apply Filter.tendsto_of_subseq_tendsto
  intro ns hns
  let B := spectralEntryNormSum X + 1
  have hb : ∀ᶠ j in atTop, ascendingEigenvalues (Xs (ns j)) ∈
      {x : ClosedChamber n | ∀ i, x.val i ∈ Icc (-B) B} := by
    have ht := ((continuous_spectralEntryNormSum n).tendsto X).comp (hX.comp hns)
    filter_upwards [ht.eventually_le_const (lt_add_one _)] with j hj i
    exact abs_le.mp ((ascendingEigenvalue_norm_le (Xs (ns j)) i).trans hj)
  obtain ⟨x, _, ms, hms, hlim⟩ :=
    (isCompact_closedChamberBox n (-B) B).tendsto_subseq' hb.frequently
  have he : spectralRowPolynomial x = spectralRowPolynomial (ascendingEigenvalues X) := by
    apply Polynomial.funext
    intro t
    apply Complex.ofReal_injective
    have hl := ((continuous_spectralRowPolynomial_eval n t).tendsto x).comp hlim
    have hlC := (Complex.continuous_ofReal.tendsto _).comp hl
    have hr := ((continuous_psd_charpoly_eval n (t : ℂ)).tendsto X).comp
      (hX.comp (hns.comp hms.tendsto_atTop))
    rw [charpoly_eval_ascendingEigenvalues X t] at hr
    exact tendsto_nhds_unique hlC
      (hr.congr (fun j => charpoly_eval_ascendingEigenvalues (Xs (ns (ms j))) t))
  have hx := spectralRowPolynomial_injective n he
  exact ⟨ms, hx ▸ hlim⟩

@[fun_prop] theorem measurable_ascendingEigenvalues (n : ℕ) : Measurable (@ascendingEigenvalues n) :=
  (continuous_ascendingEigenvalues n).measurable

end
end MatrixBMDrift
