module

public import MatrixBMDrift.DeterminantDifferences
import MatrixBMDrift.DiffusionEigenfunction
public import MatrixBMDrift.ScaleSpeedFlux
public import MatrixBMDrift.TwoLevel
import CauchyMoments.InterlacingVandermonde
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace MatrixBMDrift

private theorem chamber_inter_box_ae_eq {n : ℕ} (a b : Row n)
    (ha : ∀ i, 0 ≤ a i) (hsep : ∀ i j, i < j → b i ≤ a j) :
    {x | x ∈ positiveChamber n ∧ ∀ i, x i ∈ Icc (a i) (b i)} =ᵐ[volume]
      univ.pi (fun i => Ioo (a i) (b i)) := by
  have hbox : univ.pi (fun i => Ioo (a i) (b i)) =ᵐ[volume]
      univ.pi (fun i => Icc (a i) (b i)) := by
    rw [volume_pi]
    exact Measure.pi_Ioo_ae_eq_pi_Icc
  filter_upwards [hbox] with x hx
  change (x ∈ univ.pi (fun i => Ioo (a i) (b i))) =
    (x ∈ univ.pi (fun i => Icc (a i) (b i))) at hx
  simp only [mem_univ_pi, eq_iff_iff] at hx
  change (x ∈ positiveChamber n ∧ ∀ i, x i ∈ Icc (a i) (b i)) =
    (x ∈ univ.pi (fun i => Ioo (a i) (b i)))
  simp only [mem_univ_pi, eq_iff_iff]
  refine ⟨fun h => hx.mpr h.2, fun h => ⟨?_, hx.mp h⟩⟩
  refine ⟨fun i => lt_of_le_of_lt (ha i) (h i).1, ?_⟩
  intro i j hij
  exact (h i).2.trans_le ((hsep i j hij).trans (h j).1.le)

/-- Away from Lebesgue-null walls, an unequal interlacing fibre is a box of open intervals. -/
theorem unequal_fibre_ae_eq {n : ℕ} {y : Row (n + 1)} (hy : weakPositiveRow y) :
    {x | x ∈ positiveChamber n ∧ unequalInterlaces x y} =ᵐ[volume]
      univ.pi (fun i => Ioo (y i.castSucc) (y i.succ)) := by
  apply chamber_inter_box_ae_eq _ _ (fun i => (hy.1 i.castSucc).le)
  intro i j hij
  apply hy.2
  change i.val + 1 ≤ j.val
  exact Nat.succ_le_of_lt hij

/-- Left endpoints for the equal-width fibre, starting at the physical endpoint zero. -/
def equalFibreLeft {n : ℕ} (y : Row n) (i : Fin n) : ℝ :=
  Fin.cons (α := fun _ => ℝ) 0 y i.castSucc

private theorem equalInterlaces_iff_mem_intervals {n : ℕ} {x y : Row n}
    (hx : x ∈ positiveChamber n) :
    equalInterlaces x y ↔ ∀ i, x i ∈ Icc (equalFibreLeft y i) (y i) := by
  cases n with
  | zero => simp [equalInterlaces]
  | succ n =>
    constructor
    · intro h i
      refine ⟨?_, h.1 i⟩
      refine Fin.cases ?_ (fun j => ?_) i
      · exact (hx.1 0).le
      · simpa [equalFibreLeft] using h.2 j.castSucc j.succ rfl
    · intro h
      refine ⟨fun i => (h i).2, fun i j hij => ?_⟩
      have hi : i.val < n := by omega
      have hj : j = (i.castLT hi).succ := Fin.ext hij
      have hi' : (i.castLT hi).castSucc = i := Fin.ext rfl
      rw [hj]
      simpa [equalFibreLeft, hi'] using (h (i.castLT hi).succ).1

/-- Away from Lebesgue-null walls, an equal interlacing fibre is a box of open intervals. -/
theorem equal_fibre_ae_eq {n : ℕ} {y : Row n} (hy : weakPositiveRow y) :
    {x | x ∈ positiveChamber n ∧ equalInterlaces x y} =ᵐ[volume]
      univ.pi (fun i => Ioo (equalFibreLeft y i) (y i)) := by
  have hset : {x | x ∈ positiveChamber n ∧ equalInterlaces x y} =
      {x | x ∈ positiveChamber n ∧ ∀ i, x i ∈ Icc (equalFibreLeft y i) (y i)} := by
    ext x
    exact and_congr_right_iff.mpr fun hx => equalInterlaces_iff_mem_intervals hx
  rw [hset]
  refine chamber_inter_box_ae_eq _ _ (fun i => ?_) (fun i j hij => ?_)
  · cases n with
    | zero => exact i.elim0
    | succ n =>
      refine Fin.cases (by simp [equalFibreLeft]) (fun k => ?_) i
      simpa [equalFibreLeft] using (hy.1 k.castSucc).le
  · cases n with
    | zero => exact i.elim0
    | succ n =>
      revert hij
      refine Fin.cases (fun h => (Fin.not_lt_zero i h).elim) (fun k h => ?_) j
      simpa [equalFibreLeft] using hy.2 (show i ≤ k.castSucc from Nat.le_of_lt_succ h)

/-- Fubini on a fibre that is almost everywhere a product of intervals. -/
theorem integral_det_columns_fibre {n : ℕ} {A : Set (Row n)}
    (a b : Row n) (hA : A =ᵐ[volume] univ.pi (fun i => Ioo (a i) (b i)))
    (f : Fin n → Fin n → ℝ → ℝ)
    (hf : ∀ i j, IntegrableOn (f i j) (Ioo (a j) (b j))) :
    IntegrableOn (fun x => (Matrix.of fun i j => f i j (x j)).det) A ∧
    (∫ x in A, (Matrix.of fun i j => f i j (x j)).det) =
      (Matrix.of fun i j => ∫ z in Ioo (a j) (b j), f i j z).det := by
  have hm : (volume : Measure (Row n)).restrict A =
      Measure.pi (fun j => volume.restrict (Ioo (a j) (b j))) := by
    rw [Measure.restrict_congr_set hA, volume_pi, Measure.restrict_pi_pi]
  rw [IntegrableOn, hm]
  constructor
  · convert CauchyMoments.integrable_determinant_independent_rows
      (fun j => volume.restrict (Ioo (a j) (b j))) (fun j i => f i j)
      (fun j i => hf i j) using 1
    funext x
    exact (Matrix.det_transpose (Matrix.of fun i j => f i j (x j))).symm
  · convert CauchyMoments.integral_determinant_independent_rows
      (fun j => volume.restrict (Ioo (a j) (b j))) (fun j i => f i j)
      (fun j i => hf i j) using 1
    · apply integral_congr_ae
      exact ae_of_all _ fun x =>
        (Matrix.det_transpose (Matrix.of fun i j => f i j (x j))).symm
    · exact (Matrix.det_transpose
        (Matrix.of fun i j => ∫ z in Ioo (a j) (b j), f i j z)).symm

private theorem relativeDeterminantH_eq_det_ratio {n : ℕ} (ψ : ℝ → ℝ → ℝ)
    (rate : Row n) (θ : ℝ) (x : Row n) :
    relativeDeterminantH ψ rate θ x =
      (Matrix.of fun i j => ψ (rate i) (x j) / ψ θ (x j)).det := by
  simpa only [relativeDeterminantH, determinantH, Matrix.of_apply, div_eq_mul_inv,
    mul_comm, Finset.prod_inv_distrib] using
    (Matrix.det_mul_row (fun j => (ψ θ (x j))⁻¹)
      (Matrix.of fun i j => ψ (rate i) (x j))).symm

private theorem unequalLinkWeight_eq_det_negDeriv {n : ℕ} (D : DiffusionFamily)
    (rate : Row n) (θ : ℝ) (x : Row n) :
    unequalLinkWeight D rate θ x =
      (Matrix.of fun i j => -deriv (fun z => D.eigenfunction (rate i) z /
        D.eigenfunction θ z) (x j)).det := by
  let s := scaleDensity D.a (wideDrift D.a D.b (D.eigenfunction θ))
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j =>
    deriv (fun z => D.eigenfunction (rate i) z / D.eigenfunction θ z) (x j)
  let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => M i j / s (x j)
  change (-1 : ℝ)^n * A.det * (∏ j, s (x j)) =
    (Matrix.of fun i j => -M i j).det
  have hM : (Matrix.of fun i j => s (x j) * A i j) = M := by
    ext i j
    change s (x j) * (M i j / s (x j)) = M i j
    have hs : s (x j) ≠ 0 := (Real.exp_pos _).ne'
    field_simp
  have h := Matrix.det_mul_row (fun j => s (x j)) A
  rw [hM] at h
  simp only [← neg_one_mul (M _ _), Matrix.det_mul_row, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  rw [h]
  ring

private theorem unequalLinkNormalizer_eq_border {n : ℕ} (D : DiffusionFamily)
    (rate : Row n) (θ : ℝ) {y : Row (n + 1)}
    (hθ : ∀ j, D.eigenfunction θ (y j) ≠ 0) :
    unequalLinkNormalizer D rate θ y =
      (withLastRowOnes fun i j => D.eigenfunction (rate i) (y j) /
        D.eigenfunction θ (y j)).det := by
  rw [unequalLinkNormalizer, relativeDeterminantH_eq_det_ratio]
  congr 1
  ext i j
  refine Fin.lastCases ?_ (fun k => ?_) i
  · simp [appendParameter, hθ j]
  · simp [appendParameter, k.isLt]

/-- The unequal-level fibre integral of Proposition 4.8, obtained by
integrating derivative columns and adjoining the final row of ones. -/
theorem unequal_fibre_normalizer {n : ℕ} (D : DiffusionFamily)
    (rate : Row n) (θ : ℝ) (hI : D.interval = Ioi 0)
    (hθ : 0 ≤ θ) (hrate : ∀ i, 0 ≤ rate i) (hθD : D.IsAdmissibleAt θ)
    (hrD : ∀ i, D.IsAdmissibleAt (rate i)) {y : Row (n + 1)} (hy : weakPositiveRow y) :
    let A := {x | x ∈ positiveChamber n ∧ unequalInterlaces x y}
    IntegrableOn (unequalLinkWeight D rate θ) A ∧
    (∫ x in A, unequalLinkWeight D rate θ x) = unequalLinkNormalizer D rate θ y := by
  dsimp only
  let F : Fin n → ℝ → ℝ := fun i z => D.eigenfunction (rate i) z / D.eigenfunction θ z
  have hweight : unequalLinkWeight D rate θ =
      fun x => (Matrix.of fun i j => -deriv (F i) (x j)).det :=
    funext (unequalLinkWeight_eq_det_negDeriv D rate θ)
  rw [hweight]
  have hθpos : ∀ z ∈ Ioi (0 : ℝ), D.eigenfunction θ z ≠ 0 := by
    intro z hz
    exact (hθD.2.2.1 z (hI ▸ hz)).ne'
  have hF (i : Fin n) : ContDiffOn ℝ 2 (F i) (Ioi 0) := by
    have hsub : Ioi (0 : ℝ) ⊆ D.interval := hI ▸ subset_rfl
    have hnum := ((hrD i).eigenfunction_smooth_generator_on (hrate i) isOpen_Ioi hsub).1
    have hden := (hθD.eigenfunction_smooth_generator_on hθ isOpen_Ioi hsub).1
    exact hnum.div hden hθpos
  have hderiv (i : Fin n) : ContinuousOn (deriv (F i)) (Ioi 0) :=
    ((hF i).deriv_of_isOpen isOpen_Ioi (show (1 : WithTop ℕ∞) + 1 ≤ 2 by norm_num)).continuousOn
  have hab (j : Fin n) : y j.castSucc ≤ y j.succ :=
    hy.2 (by change j.val ≤ j.val + 1; omega)
  have hsub (j : Fin n) : Icc (y j.castSucc) (y j.succ) ⊆ Ioi (0 : ℝ) :=
    fun _ hz => (hy.1 j.castSucc).trans_le hz.1
  have hint (i j : Fin n) : IntervalIntegrable (fun z => -deriv (F i) z)
      volume (y j.castSucc) (y j.succ) :=
    ((hderiv i).neg.mono (hsub j)).intervalIntegrable_of_Icc (hab j)
  obtain ⟨h_int, h_det⟩ := integral_det_columns_fibre
    (fun j => y j.castSucc) (fun j => y j.succ) (unequal_fibre_ae_eq hy)
    (fun i _ z => -deriv (F i) z)
    (fun i j => (intervalIntegrable_iff_integrableOn_Ioo_of_le (hab j)).mp (hint i j))
  refine ⟨h_int, h_det.trans ?_⟩
  rw [unequalLinkNormalizer_eq_border D rate θ (fun j => hθpos _ (hy.1 j)),
    ← det_adjacent_column_sub]
  congr 1
  ext i j
  have hFTC : (∫ z in y j.castSucc..y j.succ, -deriv (F i) z) =
      F i (y j.castSucc) - F i (y j.succ) := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun z => -F i z) (f' := fun z => -deriv (F i) z) (a := y j.castSucc)
      (b := y j.succ) (fun z hz => ?_) (hint i j)
    · simpa only [neg_sub_neg] using h
    · rw [uIcc_of_le (hab j)] at hz
      exact (((hF i).differentiableOn (by norm_num) z (hsub j hz)).differentiableAt
        (isOpen_Ioi.mem_nhds (hsub j hz))).hasDerivAt.neg
  simpa only [Matrix.of_apply, intervalIntegral.integral_of_le (hab j),
    MeasureTheory.restrict_Ioo_eq_restrict_Ioc, F] using hFTC

private theorem equalLinkWeight_eq_det_speed {n : ℕ} (D : DiffusionFamily)
    (rate : Row n) (θ : ℝ) (x : Row n) :
    equalLinkWeight D rate θ x =
      (Matrix.of fun i j => (D.eigenfunction (rate i) (x j) / D.eigenfunction θ (x j)) *
        speedDensity D.a (wideDrift D.a D.b (D.eigenfunction θ)) (x j)).det := by
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j =>
    D.eigenfunction (rate i) (x j) / D.eigenfunction θ (x j)
  simp only [equalLinkWeight, relativeDeterminantH_eq_det_ratio]
  simpa only [M, Matrix.of_apply, mul_comm] using
    (Matrix.det_mul_row (fun j =>
      speedDensity D.a (wideDrift D.a D.b (D.eigenfunction θ)) (x j)) M).symm

private theorem equalLinkNormalizer_eq_det_flux {n : ℕ} (D : DiffusionFamily)
    (rate : Row n) (θ : ℝ) (y : Row n) :
    equalLinkNormalizer D rate θ y =
      (Matrix.of fun i j => eigenfunctionRatioFlux D.a D.b
        (D.eigenfunction (rate i)) (D.eigenfunction θ) (y j) / (rate i - θ)).det := by
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j =>
    eigenfunctionRatioFlux D.a D.b (D.eigenfunction (rate i)) (D.eigenfunction θ) (y j)
  change (-1 : ℝ)^n * M.det / (∏ i, (θ - rate i)) =
    (Matrix.of fun i j => M i j / (rate i - θ)).det
  have h (i j : Fin n) : M i j / (rate i - θ) = (-(θ - rate i)⁻¹) * M i j := by
    rw [← neg_sub θ (rate i), div_eq_mul_inv, inv_neg]
    ring
  simp_rw [h, Matrix.det_mul_column, Finset.prod_neg, Finset.card_univ,
    Fintype.card_fin, Finset.prod_inv_distrib, div_eq_mul_inv]
  ring

/-- The equal-level fibre integral of Proposition 4.8, given the scalar
entrance identities of Lemma 4.6. The first interval begins at zero. -/
theorem equal_fibre_normalizer_of_flux {n : ℕ} (D : DiffusionFamily)
    (rate : Row n) (θ : ℝ) (hrate : ∀ i, rate i < θ)
    (hboundary : ∀ (i : Fin n) (z : ℝ), 0 < z →
      let g := fun x => (D.eigenfunction (rate i) x / D.eigenfunction θ x) *
        speedDensity D.a (wideDrift D.a D.b (D.eigenfunction θ)) x
      IntegrableOn g (Ioo 0 z) ∧
        (rate i - θ) * (∫ x in Ioo 0 z, g x) =
          eigenfunctionRatioFlux D.a D.b (D.eigenfunction (rate i)) (D.eigenfunction θ) z)
    {y : Row n} (hy : weakPositiveRow y) :
    let A := {x | x ∈ positiveChamber n ∧ equalInterlaces x y}
    IntegrableOn (equalLinkWeight D rate θ) A ∧
    (∫ x in A, equalLinkWeight D rate θ x) = equalLinkNormalizer D rate θ y := by
  dsimp only
  let g : Fin n → ℝ → ℝ := fun i x =>
    (D.eigenfunction (rate i) x / D.eigenfunction θ x) *
      speedDensity D.a (wideDrift D.a D.b (D.eigenfunction θ)) x
  let G : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j =>
    eigenfunctionRatioFlux D.a D.b (D.eigenfunction (rate i)) (D.eigenfunction θ)
      (y j) / (rate i - θ)
  have hweight : equalLinkWeight D rate θ =
      fun x => (Matrix.of fun i j => g i (x j)).det :=
    funext (equalLinkWeight_eq_det_speed D rate θ)
  rw [hweight]
  have hl (j : Fin n) : 0 ≤ equalFibreLeft y j := by
    cases n with
    | zero => exact j.elim0
    | succ n =>
      refine Fin.cases (by simp [equalFibreLeft]) (fun k => ?_) j
      simpa [equalFibreLeft] using (hy.1 k.castSucc).le
  have hlu (j : Fin n) : equalFibreLeft y j ≤ y j := by
    cases n with
    | zero => exact j.elim0
    | succ n =>
      refine Fin.cases (by simpa [equalFibreLeft] using (hy.1 0).le) (fun k => ?_) j
      simpa [equalFibreLeft] using hy.2 (show k.castSucc ≤ k.succ by
        change k.val ≤ k.val + 1
        omega)
  have hIcc (i j : Fin n) : IntervalIntegrable (g i) volume 0 (y j) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (hy.1 j).le).mpr
      (hboundary i (y j) (hy.1 j)).1
  have hFTC (i j : Fin n) : (∫ x in (0 : ℝ)..y j, g i x) = G i j := by
    have h := (hboundary i (y j) (hy.1 j)).2
    rw [MeasureTheory.restrict_Ioo_eq_restrict_Ioc,
      ← intervalIntegral.integral_of_le (hy.1 j).le] at h
    exact (eq_div_iff (sub_ne_zero.mpr (hrate i).ne)).2 (by
      rw [mul_comm]
      exact h)
  have hintervals (i j : Fin n) : IntegrableOn (g i) (Ioo (equalFibreLeft y j) (y j)) :=
    (hboundary i (y j) (hy.1 j)).1.mono_set <|
      fun _ h => ⟨(hl j).trans_lt h.1, h.2⟩
  obtain ⟨h_int, h_det⟩ := integral_det_columns_fibre
    (equalFibreLeft y) y (equal_fibre_ae_eq hy) (fun i _ => g i) hintervals
  refine ⟨h_int, h_det.trans ?_⟩
  rw [equalLinkNormalizer_eq_det_flux]
  change (Matrix.of fun i j => ∫ x in Ioo (equalFibreLeft y j) (y j), g i x).det = G.det
  refine (congrArg Matrix.det ?_).trans (det_adjacent_column_increment G)
  ext i j
  simp only [Matrix.of_apply, MeasureTheory.restrict_Ioo_eq_restrict_Ioc,
    ← intervalIntegral.integral_of_le (hlu j)]
  have hleft : (∫ x in (0 : ℝ)..equalFibreLeft y j, g i x) =
      Fin.cons (α := fun _ => ℝ) 0 (G i) j.castSucc := by
    cases n with
    | zero => exact j.elim0
    | succ n =>
      refine Fin.cases (by simp [equalFibreLeft]) (fun k => ?_) j
      simpa only [equalFibreLeft, Fin.castSucc_succ, Fin.cons_succ] using hFTC i k.castSucc
  have hmid : IntervalIntegrable (g i) volume (equalFibreLeft y j) (y j) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (hlu j)).mpr (hintervals i j)
  have hfirst : IntervalIntegrable (g i) volume 0 (equalFibreLeft y j) :=
    (hIcc i j).mono_set (uIcc_subset_uIcc (show (0 : ℝ) ∈ uIcc 0 (y j) from left_mem_uIcc)
      (by rw [uIcc_of_le (hy.1 j).le]; exact ⟨hl j, hlu j⟩))
  have hadd := intervalIntegral.integral_add_adjacent_intervals hfirst hmid
  rw [hleft, hFTC] at hadd
  linarith

 
theorem proposition48 (n : ℕ) : proposition48Statement n := by
  intro D rate θ hI hcoef _ hentrance hrate hrD hθD
  obtain ⟨hθ, _, hr⟩ := hrate
  refine ⟨fun y hy => equal_fibre_normalizer_of_flux D rate θ (fun i => (hr i).2)
    (fun i z hz => ?_) hy,
    fun y hy => unequal_fibre_normalizer D rate θ hI hθ (fun i => (hr i).1) hθD hrD hy⟩
  have ha : ContinuousOn D.a (Ioi 0) := hI ▸ hcoef.2.1.continuousOn
  have hb : ContinuousOn D.b (Ioi 0) := hI ▸ hcoef.2.2.1.continuousOn
  have hapos : ∀ x ∈ Ioi (0 : ℝ), 0 < D.a x := hI ▸ hcoef.2.2.2
  have hsub : Ioi (0 : ℝ) ⊆ D.interval := hI ▸ subset_rfl
  obtain ⟨hu, huL⟩ := (hrD i).eigenfunction_smooth_generator_on (hr i).1 isOpen_Ioi hsub
  obtain ⟨hv, hvL⟩ := hθD.eigenfunction_smooth_generator_on hθ isOpen_Ioi hsub
  have hupos : ∀ x ∈ Ioi (0 : ℝ), 0 < D.eigenfunction (rate i) x := hI ▸ (hrD i).2.2.1
  have hvpos : ∀ x ∈ Ioi (0 : ℝ), 0 < D.eigenfunction θ x := hI ▸ hθD.2.2.1
  have humono := hI ▸ (hrD i).eigenfunction_monotoneOn (hr i).1
  have hvmono := hI ▸ hθD.eigenfunction_monotoneOn hθ
  obtain ⟨hi, _, he⟩ := entrance_eigenfunctionRatio_integral ha hb hapos hu hv
    hupos hvpos humono hvmono (hr i).1 hθ huL hvL hentrance hz
  exact ⟨hi, he⟩

end MatrixBMDrift
