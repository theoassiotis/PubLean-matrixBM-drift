module

public import MatrixBMDrift.Section4
public import MatrixBMDrift.FibrePositivity
public import MatrixBMDrift.ScaleSpeedFlux
public import MatrixBMDrift.DiffusionEigenfunction
public import Mathlib.Probability.ProductMeasure

/-!
# Algebraic factorization of the alternating Gibbs links

These identities concern the deterministic Gibbs density of Proposition 4.16.
They do not assert existence or Markov properties of the reflected dynamics.
-/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators

namespace MatrixBMDrift
noncomputable section

/-- The two adjacent transformed speed/scale factors cancel their arbitrary
normalization at the reference point 1. -/
theorem product_speed_scale_cancel {n : ℕ}
    (a b v : ℝ → ℝ) (x y : Row n)
    (hv1 : v 1 ≠ 0) (hvx : ∀ i, v (x i) ≠ 0) (hvy : ∀ i, v (y i) ≠ 0)
    (hm : ∀ i, speedDensity a (wideDrift a b v) (x i) =
      (v (x i) / v 1) ^ 2 * speedDensity a b (x i))
    (hs : ∀ i, scaleDensity a (wideDrift a b v) (y i) =
      scaleDensity a b (y i) * (v 1 / v (y i)) ^ 2) :
    (∏ i, speedDensity a (wideDrift a b v) (x i)) *
        (∏ i, scaleDensity a (wideDrift a b v) (y i)) / (∏ i, v (x i)) =
      ∏ i, v (x i) * speedDensity a b (x i) * (v (y i))⁻¹ ^ 2 * scaleDensity a b (y i) := by
  calc
    _ = ∏ i, speedDensity a (wideDrift a b v) (x i) *
        scaleDensity a (wideDrift a b v) (y i) / v (x i) := by
      rw [Finset.prod_div_distrib, Finset.prod_mul_distrib]
    _ = _ := by
      apply Finset.prod_congr rfl
      intro i hi
      rw [hm i, hs i]
      field_simp [hv1, hvx i, hvy i]

/-- Exact cancellation of an equal link followed by an unequal link. The
complementary derivative determinant at the middle row disappears. -/
theorem normalizedLinkPair_factorization {n : ℕ}
    (D : DiffusionFamily) (rate : Row n) (θ : ℝ)
    (x y : Row n) (z : Row (n + 1))
    (hψ1 : D.eigenfunction θ 1 ≠ 0)
    (hψx : ∀ i, D.eigenfunction θ (x i) ≠ 0)
    (hψy : ∀ i, D.eigenfunction θ (y i) ≠ 0)
    (hψz : ∀ i, D.eigenfunction θ (z i) ≠ 0)
    (hr : ∀ i, θ - rate i ≠ 0)
    (hdual : dualWeight D.a D.b D.eigenfunction rate θ y ≠ 0)
    (hdet : determinantH D.eigenfunction (appendParameter rate θ) z ≠ 0)
    (hm : ∀ i, speedDensity D.a (wideDrift D.a D.b (D.eigenfunction θ)) (x i) =
      (D.eigenfunction θ (x i) / D.eigenfunction θ 1) ^ 2 * speedDensity D.a D.b (x i))
    (hs : ∀ i, scaleDensity D.a (wideDrift D.a D.b (D.eigenfunction θ)) (y i) =
      scaleDensity D.a D.b (y i) * (D.eigenfunction θ 1 / D.eigenfunction θ (y i)) ^ 2) :
    (equalLinkWeight D rate θ x / equalLinkNormalizer D rate θ y) *
      (unequalLinkWeight D rate θ y / unequalLinkNormalizer D rate θ z) =
      (∏ i : Fin n, (θ - rate i)) *
        (determinantH D.eigenfunction rate x /
          determinantH D.eigenfunction (appendParameter rate θ) z) *
        (∏ i, D.eigenfunction θ (z i)) *
        (∏ i, D.eigenfunction θ (x i) * speedDensity D.a D.b (x i) *
          (D.eigenfunction θ (y i))⁻¹ ^ 2 * scaleDensity D.a D.b (y i)) := by
  have hP : (∏ i, D.eigenfunction θ (x i)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i hi => hψx i)
  have hQ : (∏ i, D.eigenfunction θ (z i)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i hi => hψz i)
  have hR : (∏ i : Fin n, (θ - rate i)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i hi => hr i)
  have hp := product_speed_scale_cancel D.a D.b (D.eigenfunction θ) x y hψ1 hψx hψy hm hs
  rw [← hp]
  unfold equalLinkWeight equalLinkNormalizer unequalLinkWeight unequalLinkNormalizer relativeDeterminantH
  field_simp [hP, hQ, hR, hdual, hdet]



theorem normalizedLinkPair_factorization_of_admissible {n : ℕ}
    (D : DiffusionFamily) (hI : D.interval = Ioi 0)
    (hcoef : D.HasSmoothCoefficients)
    (rate : Row n) (θ : ℝ) (hθ : 0 ≤ θ) (hθD : D.IsAdmissibleAt θ)
    (x y : Row n) (z : Row (n + 1))
    (hx : x ∈ positiveChamber n) (hy : y ∈ positiveChamber n)
    (hz : z ∈ positiveChamber (n + 1))
    (hr : ∀ i, θ - rate i ≠ 0)
    (hdual : dualWeight D.a D.b D.eigenfunction rate θ y ≠ 0)
    (hdet : determinantH D.eigenfunction (appendParameter rate θ) z ≠ 0) :
    (equalLinkWeight D rate θ x / equalLinkNormalizer D rate θ y) *
      (unequalLinkWeight D rate θ y / unequalLinkNormalizer D rate θ z) =
      (∏ i : Fin n, (θ - rate i)) *
        (determinantH D.eigenfunction rate x /
          determinantH D.eigenfunction (appendParameter rate θ) z) *
        (∏ i, D.eigenfunction θ (z i)) *
        (∏ i, D.eigenfunction θ (x i) * speedDensity D.a D.b (x i) *
          (D.eigenfunction θ (y i))⁻¹ ^ 2 * scaleDensity D.a D.b (y i)) := by
  have hvpos : ∀ u ∈ Ioi (0 : ℝ), 0 < D.eigenfunction θ u :=
    fun u hu => hθD.2.2.1 u (hI ▸ hu)
  have ha : ContinuousOn D.a (Ioi 0) := hI ▸ hcoef.2.1.continuousOn
  have hb : ContinuousOn D.b (Ioi 0) := hI ▸ hcoef.2.2.1.continuousOn
  have ha0 : ∀ u ∈ Ioi (0 : ℝ), D.a u ≠ 0 :=
    fun u hu => (hcoef.2.2.2 u (hI ▸ hu)).ne'
  have hv : ContDiffOn ℝ 2 (D.eigenfunction θ) (Ioi 0) :=
    (hθD.eigenfunction_smooth_generator_on hθ isOpen_Ioi (hI ▸ subset_rfl)).1
  apply normalizedLinkPair_factorization D rate θ x y z
    (hvpos 1 (by norm_num)).ne'
    (fun i => (hvpos _ (hx.1 i)).ne') (fun i => (hvpos _ (hy.1 i)).ne')
    (fun i => (hvpos _ (hz.1 i)).ne') hr hdual hdet
  · intro i
    exact speedDensity_wideDrift isOpen_Ioi ordConnected_Ioi (by norm_num)
      ha hb ha0 hv hvpos (hx.1 i)
  · intro i
    exact scaleDensity_wideDrift isOpen_Ioi ordConnected_Ioi (by norm_num)
      ha hb ha0 hv hvpos (hy.1 i)



theorem gibbsDensity_one (a b : ℝ → ℝ) (ψ : ℝ → ℝ → ℝ)
    (rate : Row 1) (x : HalfArray 1)
    (hψ : ψ (rate 0) (topRow (by norm_num : 0 < 1) x 0) ≠ 0) :
    gibbsDensity (by norm_num : 0 < 1) a b ψ rate x = 1 := by
  simp [gibbsDensity, crossBlockVandermonde, determinantH, hψ]

/-- Remove the last two rows of a half-array. -/
def gibbsLowerArray {n : ℕ} (x : HalfArray (n + 1)) : HalfArray n :=
  fun k i => x ⟨k.val, by have := k.isLt; omega⟩ i

/-- The even row immediately below the top row. -/
def gibbsMiddleRow {n : ℕ} (hn : 0 < n) (x : HalfArray (n + 1)) : Row n :=
  fun i => x ⟨2 * n - 1, by omega⟩ ⟨i.val, by dsimp [rowWidth]; have := i.isLt; omega⟩

theorem arrayAt_gibbsLowerArray {n : ℕ} (x : HalfArray (n + 1))
    (k i : ℕ) (hk : k < 2 * n - 1) :
    arrayAt (gibbsLowerArray x) k i = arrayAt x k i := by
  have hk' : k < 2 * (n + 1) - 1 := by omega
  simp only [arrayAt, hk, hk', dite_true, gibbsLowerArray]
  rfl

theorem arrayAt_gibbsLower_top {n : ℕ} (hn : 0 < n)
    (x : HalfArray (n + 1)) (i : Fin n) :
    arrayAt x (2 * (n - 1)) i.val = topRow hn (gibbsLowerArray x) i := by
  have hk : 2 * (n - 1) < 2 * (n + 1) - 1 := by omega
  have hw : rowWidth (⟨2 * (n - 1), hk⟩ : Level (n + 1)) = n := by
    dsimp [rowWidth]
    omega
  have hi : i.val < rowWidth (⟨2 * (n - 1), hk⟩ : Level (n + 1)) := by rw [hw]; exact i.isLt
  simp only [arrayAt, hk, hi, dite_true, topRow, gibbsLowerArray, topLevel]
  congr 1
  · apply Fin.ext
    change 2 * (n - 1) = 2 * n - 2
    omega
  · apply (Fin.heq_ext_iff (by dsimp [rowWidth]; omega)).mpr
    rfl

theorem arrayAt_gibbsMiddle {n : ℕ} (hn : 0 < n)
    (x : HalfArray (n + 1)) (i : Fin n) :
    arrayAt x (2 * (n - 1) + 1) i.val = gibbsMiddleRow hn x i := by
  have hk : 2 * (n - 1) + 1 < 2 * (n + 1) - 1 := by omega
  have hw : rowWidth (⟨2 * (n - 1) + 1, hk⟩ : Level (n + 1)) = n := by
    dsimp [rowWidth]
    omega
  have hi : i.val < rowWidth (⟨2 * (n - 1) + 1, hk⟩ : Level (n + 1)) := by rw [hw]; exact i.isLt
  simp only [arrayAt, hk, hi, dite_true, gibbsMiddleRow]
  congr 1
  · apply Fin.ext
    change 2 * (n - 1) + 1 = 2 * n - 1
    omega
  · apply (Fin.heq_ext_iff (by dsimp [rowWidth]; omega)).mpr
    rfl

/-- Appending a larger parameter contributes exactly its new Vandermonde
differences, including the empty lower row. -/
theorem crossBlockVandermonde_appendParameter {n : ℕ}
    (rate : Row n) (θ : ℝ) (hθ : ∀ i, rate i < θ) :
    crossBlockVandermonde (appendParameter rate θ) =
      crossBlockVandermonde rate * ∏ i, (θ - rate i) := by
  classical
  have hnot (i : Fin n) : ¬Fin.last n < i.castSucc := not_lt_of_ge (Fin.le_last _)
  have hne (i : Fin n) : rate i ≠ θ := ne_of_lt (hθ i)
  simp [crossBlockVandermonde, Fin.prod_univ_castSucc, appendParameter,
    hnot, hne, Finset.prod_mul_distrib]




def gibbsParameter {n : ℕ} (rate : Row n) (j : ℕ) : ℝ :=
  if hj : j < n then rate ⟨j, hj⟩ else 0

/-- The contribution of one odd/even pair of rows. -/
def gibbsLayerFactor {n : ℕ} (a b : ℝ → ℝ) (ψ : ℝ → ℝ → ℝ)
    (parameter : ℕ → ℝ) (x : HalfArray n) (j : ℕ) : ℝ :=
  ∏ i ∈ Finset.range (j + 1),
    ψ (parameter (j + 1)) (arrayAt x (2 * j) i) *
      ψ (parameter j) (arrayAt x (2 * j) i) * speedDensity a b (arrayAt x (2 * j) i) *
      (ψ (parameter (j + 1)) (arrayAt x (2 * j + 1) i))⁻¹ ^ 2 *
      scaleDensity a b (arrayAt x (2 * j + 1) i)

def gibbsInteractionProduct {n : ℕ} (a b : ℝ → ℝ) (ψ : ℝ → ℝ → ℝ)
    (rate : Row n) (x : HalfArray n) : ℝ :=
  ∏ j ∈ Finset.range (n - 1), gibbsLayerFactor a b ψ (gibbsParameter rate) x j

theorem gibbsDensity_eq_product {n : ℕ} (hn : 0 < n)
    (a b : ℝ → ℝ) (ψ : ℝ → ℝ → ℝ) (rate : Row n) (x : HalfArray n) :
    gibbsDensity hn a b ψ rate x =
      crossBlockVandermonde rate / determinantH ψ rate (topRow hn x) *
        (∏ i, ψ (rate ⟨n - 1, by omega⟩) (topRow hn x i)) *
        gibbsInteractionProduct a b ψ rate x := rfl

theorem gibbsParameter_append_of_lt {n : ℕ} (rate : Row n) (θ : ℝ)
    {j : ℕ} (hj : j < n) :
    gibbsParameter (appendParameter rate θ) j = gibbsParameter rate j := by
  simp [gibbsParameter, appendParameter, hj, show j < n + 1 by omega]

theorem gibbsInteractionProduct_step {n : ℕ} (hn : 0 < n)
    (a b : ℝ → ℝ) (ψ : ℝ → ℝ → ℝ)
    (rate : Row n) (θ : ℝ) (x : HalfArray (n + 1)) :
    gibbsInteractionProduct a b ψ (appendParameter rate θ) x =
      gibbsInteractionProduct a b ψ rate (gibbsLowerArray x) *
        gibbsLayerFactor a b ψ (gibbsParameter (appendParameter rate θ)) x (n - 1) := by
  unfold gibbsInteractionProduct
  rw [Nat.add_sub_cancel, show Finset.range n = Finset.range ((n - 1) + 1) by congr; omega,
    Finset.prod_range_succ]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  have hjn : j < n - 1 := Finset.mem_range.mp hj
  have hparam : gibbsParameter (appendParameter rate θ) (j + 1) = gibbsParameter rate (j + 1) :=
    gibbsParameter_append_of_lt rate θ (by omega)
  have hparam' : gibbsParameter (appendParameter rate θ) j = gibbsParameter rate j :=
    gibbsParameter_append_of_lt rate θ (by omega)
  unfold gibbsLayerFactor
  apply Finset.prod_congr rfl
  intro i hi
  rw [hparam, hparam',
    arrayAt_gibbsLowerArray x (2 * j) i (by omega),
    arrayAt_gibbsLowerArray x (2 * j + 1) i (by omega)]

theorem gibbsLayerFactor_last {n : ℕ} (hn : 0 < n)
    (a b : ℝ → ℝ) (ψ : ℝ → ℝ → ℝ)
    (rate : Row n) (θ : ℝ) (x : HalfArray (n + 1)) :
    gibbsLayerFactor a b ψ (gibbsParameter (appendParameter rate θ)) x (n - 1) =
      ∏ i : Fin n,
        ψ θ (topRow hn (gibbsLowerArray x) i) *
          ψ (rate ⟨n - 1, by omega⟩) (topRow hn (gibbsLowerArray x) i) *
          speedDensity a b (topRow hn (gibbsLowerArray x) i) *
          (ψ θ (gibbsMiddleRow hn x i))⁻¹ ^ 2 * scaleDensity a b (gibbsMiddleRow hn x i) := by
  have hθ : gibbsParameter (appendParameter rate θ) ((n - 1) + 1) = θ := by
    have he : n - 1 + 1 = n := by omega
    simp [gibbsParameter, appendParameter, he]
  have hr : gibbsParameter (appendParameter rate θ) (n - 1) = rate ⟨n - 1, by omega⟩ := by
    simp [gibbsParameter, appendParameter, show n - 1 < n by omega,
      show n - 1 < n + 1 by omega]
  unfold gibbsLayerFactor
  rw [hθ, hr, show (n - 1) + 1 = n by omega, Finset.prod_range]
  apply Finset.prod_congr rfl
  intro i hi
  rw [arrayAt_gibbsLower_top hn x i, arrayAt_gibbsMiddle hn x i]





theorem gibbsDensity_step {n : ℕ} (hn : 0 < n)
    (D : DiffusionFamily) (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    (rate : Row n) (θ : ℝ) (hθ : 0 ≤ θ) (hθD : D.IsAdmissibleAt θ)
    (hbelow : ∀ i, rate i < θ) (x : HalfArray (n + 1))
    (hx : topRow hn (gibbsLowerArray x) ∈ positiveChamber n)
    (hy : gibbsMiddleRow hn x ∈ positiveChamber n)
    (hz : topRow (by omega : 0 < n + 1) x ∈ positiveChamber (n + 1))
    (hlo : determinantH D.eigenfunction rate (topRow hn (gibbsLowerArray x)) ≠ 0)
    (hdual : dualWeight D.a D.b D.eigenfunction rate θ (gibbsMiddleRow hn x) ≠ 0)
    (hhi : determinantH D.eigenfunction (appendParameter rate θ)
      (topRow (by omega : 0 < n + 1) x) ≠ 0) :
    gibbsDensity (by omega : 0 < n + 1) D.a D.b D.eigenfunction (appendParameter rate θ) x =
      gibbsDensity hn D.a D.b D.eigenfunction rate (gibbsLowerArray x) *
        ((equalLinkWeight D rate θ (topRow hn (gibbsLowerArray x)) /
          equalLinkNormalizer D rate θ (gibbsMiddleRow hn x)) *
         (unequalLinkWeight D rate θ (gibbsMiddleRow hn x) /
          unequalLinkNormalizer D rate θ (topRow (by omega : 0 < n + 1) x))) := by
  rw [normalizedLinkPair_factorization_of_admissible D hI hcoef rate θ hθ hθD
    _ _ _ hx hy hz (fun i => (sub_pos.mpr (hbelow i)).ne') hdual hhi]
  rw [gibbsDensity_eq_product, gibbsDensity_eq_product,
    crossBlockVandermonde_appendParameter rate θ hbelow,
    gibbsInteractionProduct_step hn, gibbsLayerFactor_last hn]
  have hlast : (appendParameter rate θ) ⟨n + 1 - 1, by omega⟩ = θ := by
    simp [appendParameter]
  simp only [hlast]
  have hprod :
      (∏ i : Fin n,
        D.eigenfunction θ (topRow hn (gibbsLowerArray x) i) *
          D.eigenfunction (rate ⟨n - 1, by omega⟩) (topRow hn (gibbsLowerArray x) i) *
          speedDensity D.a D.b (topRow hn (gibbsLowerArray x) i) *
          (D.eigenfunction θ (gibbsMiddleRow hn x i))⁻¹ ^ 2 *
          scaleDensity D.a D.b (gibbsMiddleRow hn x i)) =
      (∏ i, D.eigenfunction (rate ⟨n - 1, by omega⟩) (topRow hn (gibbsLowerArray x) i)) *
        (∏ i, D.eigenfunction θ (topRow hn (gibbsLowerArray x) i) *
          speedDensity D.a D.b (topRow hn (gibbsLowerArray x) i) *
          (D.eigenfunction θ (gibbsMiddleRow hn x i))⁻¹ ^ 2 *
          scaleDensity D.a D.b (gibbsMiddleRow hn x i)) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i hi
    ring
  rw [hprod]
  field_simp [hlo, hhi]

/-- The hypotheses already used to normalize the strict links discharge
all nonvanishing conditions in the Gibbs density recursion. -/
theorem gibbsDensity_step_of_admissible {n : ℕ} (hn : 0 < n)
    (D : DiffusionFamily) (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    (hzero : D.IsAdmissibleAt 0) (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    (rate : Row n) (θ : ℝ) (hrate : orderedParametersBelow rate θ)
    (hrD : ∀ i, D.IsAdmissibleAt (rate i)) (hθD : D.IsAdmissibleAt θ)
    (x : HalfArray (n + 1))
    (hx : topRow hn (gibbsLowerArray x) ∈ positiveChamber n)
    (hy : gibbsMiddleRow hn x ∈ positiveChamber n)
    (hz : topRow (by omega : 0 < n + 1) x ∈ positiveChamber (n + 1)) :
    gibbsDensity (by omega : 0 < n + 1) D.a D.b D.eigenfunction (appendParameter rate θ) x =
      gibbsDensity hn D.a D.b D.eigenfunction rate (gibbsLowerArray x) *
        ((equalLinkWeight D rate θ (topRow hn (gibbsLowerArray x)) /
          equalLinkNormalizer D rate θ (gibbsMiddleRow hn x)) *
         (unequalLinkWeight D rate θ (gibbsMiddleRow hn x) /
          unequalLinkNormalizer D rate θ (topRow (by omega : 0 < n + 1) x))) := by
  have hlo := (determinantH_pos hI hcoef hzero hentrance hrate.2.1
    (fun i => (hrate.2.2 i).1) hrD hx).ne'
  have hdual := (dualWeight_pos hI hcoef hzero hentrance hrate hrD hθD hy).ne'
  have hnormal := (unequalLinkNormalizer_pos hI hcoef hzero hentrance hrate hrD hθD hz).ne'
  have hhi : determinantH D.eigenfunction (appendParameter rate θ)
      (topRow (by omega : 0 < n + 1) x) ≠ 0 := by
    intro h
    apply hnormal
    simp only [unequalLinkNormalizer, relativeDeterminantH, h, zero_div]
  exact gibbsDensity_step hn D hI hcoef rate θ hrate.1 hθD
    (fun i => (hrate.2.2 i).2) x hx hy hz hlo hdual hhi


/-- The one-row half-array with a prescribed top row. -/
def singletonHalfArray (x : Row 1) : HalfArray 1 := fun _ _ => x 0

@[fun_prop]
theorem measurable_singletonHalfArray : Measurable singletonHalfArray :=
  Measurable.of_eval fun _ => Measurable.of_eval fun _ => measurable_pi_apply 0

theorem topRow_singletonHalfArray (x : Row 1) :
    topRow (by norm_num : 0 < 1) (singletonHalfArray x) = x := by
  funext i
  change x 0 = x i
  exact congrArg x (Subsingleton.elim _ _)

theorem singletonHalfArray_mem {x : Row 1} (hx : x ∈ positiveChamber 1) :
    InHalfArray (singletonHalfArray x) := by
  constructor
  · intro k
    constructor
    · intro i
      exact hx.1 0
    · intro i j hij
      have hk : k.val = 0 := by have := k.isLt; omega
      have hw : rowWidth k = 1 := by simp only [rowWidth, hk]
      have hi : i.val < 1 := i.isLt.trans_eq hw
      have hj : j.val < 1 := j.isLt.trans_eq hw
      change i.val < j.val at hij
      omega
  · intro j
    simp [lowerNeighbor, upperNeighbor]

theorem gibbsReference_one (x : Row 1) :
    gibbsReference (by norm_num : 0 < 1) x = Measure.dirac (singletonHalfArray x) := by
  have hr (k : Level 1) :
      (if hk : k = topLevel (by norm_num : 0 < 1) then
        Measure.dirac (fun i => x (Fin.cast
          ((congrArg rowWidth hk).trans (rowWidth_top (by norm_num : 0 < 1))) i))
      else volume) = Measure.dirac (singletonHalfArray x k) := by
    have hk' : k = topLevel (by norm_num : 0 < 1) := by
      apply Fin.ext
      change k.val = 0
      have := k.isLt
      omega
    simp only [hk', dite_true]
    apply congrArg Measure.dirac
    funext i
    change x _ = x 0
    exact congrArg x (Subsingleton.elim _ _)
  unfold gibbsReference
  rw [show (fun k : Level 1 => if hk : k = topLevel (by norm_num : 0 < 1) then
      Measure.dirac (fun i => x (Fin.cast
        ((congrArg rowWidth hk).trans (rowWidth_top (by norm_num : 0 < 1))) i))
      else volume) = (fun k => Measure.dirac (singletonHalfArray x k)) from funext hr,
    ← Measure.infinitePi_eq_pi, Measure.infinitePi_dirac]

/-- The deterministic-top one-row Gibbs measure is exactly its Dirac law,
which gives the normalization and top marginal needed for the induction base. -/
theorem deterministicGibbs_one (a b : ℝ → ℝ) (ψ : ℝ → ℝ → ℝ)
    (rate : Row 1) {x : Row 1} (hx : x ∈ positiveChamber 1)
    (hψ : ψ (rate 0) (x 0) ≠ 0) :
    densityOn (gibbsReference (by norm_num : 0 < 1) x)
      {z | InHalfArray z} (gibbsDensity (by norm_num : 0 < 1) a b ψ rate) =
      Measure.dirac (singletonHalfArray x) := by
  classical
  have hden : gibbsDensity (by norm_num : 0 < 1) a b ψ rate (singletonHalfArray x) = 1 :=
    gibbsDensity_one a b ψ rate _ (by simpa only [topRow_singletonHalfArray] using hψ)
  rw [densityOn, gibbsReference_one, restrict_dirac]
  simp only [singletonHalfArray_mem hx, Set.mem_ofPred_eq, ite_true, dirac_withDensity, hden,
    ENNReal.ofReal_one, one_smul]

theorem gibbsLaw_one_eq_map (a b : ℝ → ℝ) (ψ : ℝ → ℝ → ℝ) (rate : Row 1)
    (M : Measure (Row 1)) (hM : M (positiveChamber 1)ᶜ = 0)
    (hψ : ∀ x ∈ positiveChamber 1, ψ (rate 0) (x 0) ≠ 0) :
    gibbsLaw (by norm_num : 0 < 1) a b ψ rate M = M.map singletonHalfArray := by
  have hpos : ∀ᵐ x ∂M, x ∈ positiveChamber 1 := by
    rw [ae_iff]
    exact hM
  unfold gibbsLaw
  calc
    _ = M.bind (fun x => Measure.dirac (singletonHalfArray x)) := by
      apply Measure.bind_congr_right
      filter_upwards [hpos] with x hx
      exact deterministicGibbs_one a b ψ rate hx (hψ x hx)
    _ = _ := Measure.bind_dirac_eq_map M measurable_singletonHalfArray

theorem gibbsLaw_one_isProbabilityMeasure (a b : ℝ → ℝ) (ψ : ℝ → ℝ → ℝ) (rate : Row 1)
    (M : Measure (Row 1)) [IsProbabilityMeasure M] (hM : M (positiveChamber 1)ᶜ = 0)
    (hψ : ∀ x ∈ positiveChamber 1, ψ (rate 0) (x 0) ≠ 0) :
    IsProbabilityMeasure (gibbsLaw (by norm_num : 0 < 1) a b ψ rate M) := by
  rw [gibbsLaw_one_eq_map a b ψ rate M hM hψ]
  infer_instance

theorem gibbsLaw_one_top_marginal (a b : ℝ → ℝ) (ψ : ℝ → ℝ → ℝ) (rate : Row 1)
    (M : Measure (Row 1)) (hM : M (positiveChamber 1)ᶜ = 0)
    (hψ : ∀ x ∈ positiveChamber 1, ψ (rate 0) (x 0) ≠ 0) :
    (gibbsLaw (by norm_num : 0 < 1) a b ψ rate M).map (topRow (by norm_num : 0 < 1)) = M := by
  have htop : Measurable (topRow (by norm_num : 0 < 1)) := by
    unfold topRow
    fun_prop
  rw [gibbsLaw_one_eq_map a b ψ rate M hM hψ,
    Measure.map_map htop measurable_singletonHalfArray]
  simp only [Function.comp_def, topRow_singletonHalfArray, Measure.map_id']


theorem topRow_mem_positiveChamber {n : ℕ} (hn : 0 < n) {x : HalfArray n}
    (hrows : ∀ k, x k ∈ positiveChamber (rowWidth k)) :
    topRow hn x ∈ positiveChamber n := by
  constructor
  · intro i
    exact (hrows (topLevel hn)).1 _
  · intro i j hij
    apply (hrows (topLevel hn)).2
    simpa only [Fin.lt_def, Fin.val_cast] using hij

theorem gibbsLowerArray_rows {n : ℕ} {x : HalfArray (n + 1)}
    (hrows : ∀ k, x k ∈ positiveChamber (rowWidth k)) :
    ∀ k, gibbsLowerArray x k ∈ positiveChamber (rowWidth k) := by
  intro k
  exact hrows ⟨k.val, by have := k.isLt; omega⟩

theorem gibbsMiddleRow_mem_positiveChamber {n : ℕ} (hn : 0 < n) {x : HalfArray (n + 1)}
    (hrows : ∀ k, x k ∈ positiveChamber (rowWidth k)) :
    gibbsMiddleRow hn x ∈ positiveChamber n := by
  constructor
  · intro i
    exact (hrows ⟨2 * n - 1, by omega⟩).1 _
  · intro i j hij
    apply (hrows ⟨2 * n - 1, by omega⟩).2
    exact hij



theorem gibbsDensity_step_of_halfArray {n : ℕ} (hn : 0 < n)
    (D : DiffusionFamily) (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    (hzero : D.IsAdmissibleAt 0) (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    (rate : Row n) (θ : ℝ) (hrate : orderedParametersBelow rate θ)
    (hrD : ∀ i, D.IsAdmissibleAt (rate i)) (hθD : D.IsAdmissibleAt θ)
    {x : HalfArray (n + 1)} (hx : InHalfArray x) :
    gibbsDensity (by omega : 0 < n + 1) D.a D.b D.eigenfunction (appendParameter rate θ) x =
      gibbsDensity hn D.a D.b D.eigenfunction rate (gibbsLowerArray x) *
        ((equalLinkWeight D rate θ (topRow hn (gibbsLowerArray x)) /
          equalLinkNormalizer D rate θ (gibbsMiddleRow hn x)) *
         (unequalLinkWeight D rate θ (gibbsMiddleRow hn x) /
          unequalLinkNormalizer D rate θ (topRow (by omega : 0 < n + 1) x))) :=
  gibbsDensity_step_of_admissible hn D hI hcoef hzero hentrance rate θ hrate hrD hθD x
    (topRow_mem_positiveChamber hn (gibbsLowerArray_rows hx.1))
    (gibbsMiddleRow_mem_positiveChamber hn hx.1)
    (topRow_mem_positiveChamber (by omega) hx.1)

theorem InHalfArray.arrayAt_pos {n : ℕ} {x : HalfArray n} (hx : InHalfArray x)
    {k i : ℕ} (hk : k < 2 * n - 1) (hi : i < rowWidth (⟨k, hk⟩ : Level n)) :
    0 < arrayAt x k i := by
  simp only [arrayAt, hk, hi, dite_true]
  exact (hx.1 ⟨k, hk⟩).1 ⟨i, hi⟩



theorem gibbsDensity_pos {n : ℕ} (hn : 0 < n)
    (D : DiffusionFamily) (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    (hzero : D.IsAdmissibleAt 0) (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    (rate : Row n) (hrate : StrictMono rate) (hr0 : ∀ i, 0 ≤ rate i)
    (hrD : ∀ i, D.IsAdmissibleAt (rate i)) {x : HalfArray n} (hx : InHalfArray x) :
    0 < gibbsDensity hn D.a D.b D.eigenfunction rate x := by
  have htop := topRow_mem_positiveChamber hn hx.1
  rw [gibbsDensity_eq_product]
  apply mul_pos
  · apply mul_pos
    · exact div_pos (crossBlockVandermonde_pos hrate)
        (determinantH_pos hI hcoef hzero hentrance hrate hr0 hrD htop)
    · apply Finset.prod_pos
      intro i hi
      exact (hrD _).2.2.1 _ (hI ▸ htop.1 i)
  · unfold gibbsInteractionProduct
    apply Finset.prod_pos
    intro j hj
    have hjn : j < n - 1 := Finset.mem_range.mp hj
    unfold gibbsLayerFactor
    apply Finset.prod_pos
    intro i hi
    have hin : i < j + 1 := Finset.mem_range.mp hi
    have hodd : 0 < arrayAt x (2 * j) i := hx.arrayAt_pos (by omega) (by dsimp [rowWidth]; omega)
    have heven : 0 < arrayAt x (2 * j + 1) i := hx.arrayAt_pos (by omega) (by dsimp [rowWidth]; omega)
    have hp (r : ℕ) (hr : r < n) {u : ℝ} (hu : 0 < u) :
        0 < D.eigenfunction (gibbsParameter rate r) u := by
      simp only [gibbsParameter, hr, dite_true]
      exact (hrD _).2.2.1 _ (hI ▸ hu)
    apply mul_pos
    · apply mul_pos
      · apply mul_pos
        · exact mul_pos (hp (j + 1) (by omega) hodd) (hp j (by omega) hodd)
        · exact inv_pos.mpr (mul_pos (hcoef.2.2.2 _ (hI ▸ hodd)) (scaleDensity_pos _ _ _))
      · exact pow_pos (inv_pos.mpr (hp (j + 1) (by omega) heven)) 2
    · exact scaleDensity_pos _ _ _


end
end MatrixBMDrift
