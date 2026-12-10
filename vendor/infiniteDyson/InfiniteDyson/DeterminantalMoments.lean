module

public import InfiniteDyson.DeterminantalTightness
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Combinatorics.Enumerative.Stirling





@[expose] public section

open MeasureTheory MeasurableSpace Set Filter Topology TopologicalSpace
open scoped Classical ENNReal BigOperators CompactlySupported InnerProductSpace

namespace InfiniteDyson

noncomputable section

/-- Complex Hadamard inequality, proved by an orthonormal change of basis and
the triangular Gram–Schmidt determinant formula. -/
theorem norm_det_le_prod_column_norm (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    ‖A.det‖ ≤ ∏ j, ‖(WithLp.toLp 2 (fun i => A i j) : EuclideanSpace ℂ (Fin n))‖ := by
  let v : Fin n → EuclideanSpace ℂ (Fin n) := fun j => WithLp.toLp 2 (fun i => A i j)
  let e := EuclideanSpace.basisFun (Fin n) ℂ
  have hdim : Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) = Fintype.card (Fin n) := by simp
  let b := InnerProductSpace.gramSchmidtOrthonormalBasis hdim v
  have hstandard : e.toBasis.det v = A.det := by
    rw [Module.Basis.det_apply]
    congr 1
  have hchange : e.toBasis.det v = e.toBasis.det b * b.toBasis.det v := by
    have h := congrArg (fun F => F v) (e.toBasis.det.eq_smul_basis_det b.toBasis)
    simpa only [smul_apply, smul_eq_mul, OrthonormalBasis.coe_toBasis] using h
  have hnorm : ‖A.det‖ = ‖b.toBasis.det v‖ := by
    rw [← hstandard, hchange, norm_mul, e.det_to_matrix_orthonormalBasis b, one_mul]
  rw [hnorm, InnerProductSpace.gramSchmidtOrthonormalBasis_det hdim v, norm_prod]
  apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
  intro j _
  simpa only [b.orthonormal.1 j, one_mul] using norm_inner_le_norm (b j) (v j)

/-- An entrywise bound gives the exact Hadamard factor `n^(n/2) C^n`. -/
theorem norm_det_le_hadamard (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ)
    (C : ℝ) (hC : 0 ≤ C) (hA : ∀ i j, ‖A i j‖ ≤ C) :
    ‖A.det‖ ≤ (n : ℝ) ^ ((n : ℝ) / 2) * C ^ n := by
  have hcolumn (j : Fin n) :
      ‖(WithLp.toLp 2 (fun i => A i j) : EuclideanSpace ℂ (Fin n))‖ ≤ Real.sqrt n * C := by
    rw [PiLp.norm_eq_of_L2]
    calc
      Real.sqrt (∑ i, ‖A i j‖ ^ 2) ≤ Real.sqrt (∑ _i : Fin n, C ^ 2) :=
        Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hA i j) 2)
      _ = Real.sqrt n * C := by simp [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq hC]
  have hpower : (Real.sqrt (n : ℝ)) ^ n = (n : ℝ) ^ ((n : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
    congr 1
    ring
  calc
    ‖A.det‖ ≤ ∏ j, ‖(WithLp.toLp 2 (fun i => A i j) : EuclideanSpace ℂ (Fin n))‖ :=
      norm_det_le_prod_column_norm n A
    _ ≤ ∏ _j : Fin n, Real.sqrt n * C :=
      Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => hcolumn j)
    _ = (n : ℝ) ^ ((n : ℝ) / 2) * C ^ n := by simp [mul_pow, hpower]

/-- The Hadamard estimate for the actual mixed-time correlation determinant. -/
theorem correlationDet_norm_le_hadamard (K : CorrelationKernel) (J : Finset ℝ)
    (n : ℕ) (u : Fin n → J × ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hK : ∀ i j, ‖K (u i).1 (u i).2 (u j).1 (u j).2‖ ≤ C) :
    ‖correlationDet K J n u‖ ≤ (n : ℝ) ^ ((n : ℝ) / 2) * C ^ n :=
  norm_det_le_hadamard n _ C hC hK

/-- A spatial window at each of finitely many observation times. -/
def pointWindow {J : Finset ℝ} (W : J → Set ℝ) : Set (J × ℝ) := {p | p.2 ∈ W p.1}

def windowTuples {J : Finset ℝ} (W : J → Set ℝ) (n : ℕ) : Set (Fin n → J × ℝ) :=
  {u | ∀ i, (u i).2 ∈ W (u i).1}

theorem measurableSet_pointWindow {J : Finset ℝ} (W : J → Set ℝ)
    (hW : ∀ t, MeasurableSet (W t)) : MeasurableSet (pointWindow W) := by
  have he : pointWindow W = ⋃ t : J, ({t} : Set J) ×ˢ W t := by
    ext p
    simp [pointWindow]
  rw [he]
  exact MeasurableSet.iUnion fun t => (measurableSet_singleton t).prod (hW t)

theorem measurableSet_windowTuples {J : Finset ℝ} (W : J → Set ℝ)
    (hW : ∀ t, MeasurableSet (W t)) (n : ℕ) : MeasurableSet (windowTuples W n) := by
  have he : windowTuples W n = ⋂ i : Fin n, (fun u : Fin n → J × ℝ => u i) ⁻¹' pointWindow W := by
    ext u
    simp [windowTuples, pointWindow]
  rw [he]
  exact MeasurableSet.iInter fun i => (measurableSet_pointWindow W hW).preimage (measurable_pi_apply i)

theorem measure_pointWindow {J : Finset ℝ} (W : J → Set ℝ)
    (hW : ∀ t, MeasurableSet (W t)) :
    ((Measure.count : Measure J).prod volume) (pointWindow W) = ∑ t : J, volume (W t) := by
  rw [Measure.prod_apply (measurableSet_pointWindow W hW)]
  change (∫⁻ t : J, volume (W t) ∂Measure.count) = _
  simp [lintegral_fintype]

theorem spaceTimeReference_windowTuples {J : Finset ℝ} (W : J → Set ℝ)
    (hW : ∀ t, MeasurableSet (W t)) (n : ℕ) :
    spaceTimeReference J n (windowTuples W n) = (∑ t : J, volume (W t)) ^ n := by
  have he : windowTuples W n = univ.pi (fun _ : Fin n => pointWindow W) := by
    ext u
    simp [windowTuples, pointWindow]
  rw [spaceTimeReference, he, Measure.pi_pi]
  simp_rw [measure_pointWindow W hW]
  simp

/-- The exact higher mixed-time factorial mean, with the original factorial-count carrier. -/
theorem Determinantal.expected_window_factorialCount {S : Set ℝ} {P : ConfigurationLaw}
    {K : CorrelationKernel} (h : Determinantal S P K) (J : Finset ℝ) (hJ : ↑J ⊆ S)
    (W : J → Set ℝ) (hW : ∀ t, MeasurableSet (W t)) (n : ℕ) :
    (∫⁻ x, factorialCount J x n (windowTuples W n) ∂P) =
      ∫⁻ u in windowTuples W n, ENNReal.ofReal (correlationDet K J n u).re ∂spaceTimeReference J n :=
  ((h.2.2 J hJ n).2 _ (measurableSet_windowTuples W hW n)).2

/-- Hadamard bounds every higher mixed-time window factorial mean. The reference
volume is the sum of the spatial window volumes over all observation times. -/
theorem Determinantal.expected_window_factorialCount_le_hadamard {S : Set ℝ}
    {P : ConfigurationLaw} {K : CorrelationKernel} (h : Determinantal S P K)
    (J : Finset ℝ) (hJ : ↑J ⊆ S) (W : J → Set ℝ) (hW : ∀ t, MeasurableSet (W t))
    (C : ℝ) (hC : 0 ≤ C)
    (hK : ∀ s t : J, ∀ y ∈ W s, ∀ z ∈ W t, ‖K s y t z‖ ≤ C) (n : ℕ) :
    (∫⁻ x, factorialCount J x n (windowTuples W n) ∂P) ≤
      ENNReal.ofReal ((n : ℝ) ^ ((n : ℝ) / 2) * C ^ n) * (∑ t : J, volume (W t)) ^ n := by
  rw [h.expected_window_factorialCount J hJ W hW n]
  calc
    _ ≤ ∫⁻ _u in windowTuples W n,
        ENNReal.ofReal ((n : ℝ) ^ ((n : ℝ) / 2) * C ^ n) ∂spaceTimeReference J n := by
      apply setLIntegral_mono' (measurableSet_windowTuples W hW n)
      intro u hu
      apply ENNReal.ofReal_le_ofReal
      exact (Complex.re_le_norm _).trans (correlationDet_norm_le_hadamard K J n u C hC
        (fun i j => hK (u i).1 (u j).1 (u i).2 (hu i) (u j).2 (hu j)))
    _ = _ := by simp only [lintegral_const, Measure.restrict_apply MeasurableSet.univ,
      univ_inter, spaceTimeReference_windowTuples W hW n]

private theorem tsum_multiplicity_eq_mass (ξ : Configuration) (y : ℝ) :
    (∑' k : ℕ, if (k : ℝ≥0∞) < ξ.mass {y} then (1 : ℝ≥0∞) else 0) = ξ.mass {y} := by
  classical
  obtain ⟨m, hm⟩ := ξ.naturalMass {y} (measurableSet_singleton y) Bornology.isBounded_singleton
  rw [hm]
  calc
    (∑' k : ℕ, if (k : ℝ≥0∞) < (m : ℝ≥0∞) then (1 : ℝ≥0∞) else 0) =
        ∑ k ∈ Finset.range m, if (k : ℝ≥0∞) < (m : ℝ≥0∞) then 1 else 0 := by
      exact tsum_eq_sum fun k hk => ite_eq_right
        (by exact_mod_cast (show ¬ k < m from by simpa only [Finset.mem_range] using hk))
    _ = ∑ k ∈ Finset.range m, (1 : ℝ≥0∞) := by
      apply Finset.sum_congr rfl
      intro k hk
      exact ite_eq_left (by exact_mod_cast (Finset.mem_range.mp hk))
    _ = m := by simp

private theorem tsum_singleton_restrict_eq_mass (ξ : Configuration) {A : Set ℝ}
    (hA : MeasurableSet A) (hAb : Bornology.IsBounded A) :
    (∑' y : ℝ, if y ∈ A then ξ.mass {y} else 0) = ξ.mass A := by
  classical
  let ζ := ξ.restrict A hA
  obtain ⟨n, hn⟩ := ξ.naturalMass A hA hAb
  have hζ : ζ ∈ Configuration.fibre A n := by
    refine ⟨ξ.restrict_inside hA, ?_⟩
    change ξ.mass.restrict A A = _
    rw [Measure.restrict_apply_self, hn]
  obtain ⟨X, _, _, hRep⟩ := ζ.exists_finset_sum_smul_dirac_of_inside hA hζ.1 hζ.2
  have hzero (y : ℝ) (hy : y ∉ X) : ζ.mass {y} = 0 := by
    rw [hRep, Measure.finsetSum_apply]
    apply Finset.sum_eq_zero
    intro z hz
    have hne : z ≠ y := fun h => hy (h ▸ hz)
    simp [Measure.smul_apply, hne]
  have hterm (y : ℝ) : ζ.mass {y} = if y ∈ A then ξ.mass {y} else 0 := by
    simp only [ζ, Configuration.restrict, Measure.restrict_apply (measurableSet_singleton y)]
    by_cases hy : y ∈ A <;> simp [hy]
  have htotal : (∑ y ∈ X, ζ.mass {y}) = ξ.mass A := by
    have h := congrArg (fun μ : Measure ℝ => μ univ) hRep
    simpa only [ζ, Configuration.restrict, Measure.restrict_apply MeasurableSet.univ,
      univ_inter, Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul,
      Measure.dirac_apply_of_mem (mem_univ _), mul_one] using h.symm
  simp_rw [← hterm]
  exact (tsum_eq_sum hzero).trans htotal


private theorem tsum_spaceTimeAtoms (J : Finset ℝ) (x : ℝ → Configuration)
    (f : (J × ℝ) × ℕ → ℝ≥0∞) :
    (∑' a : SpaceTimeAtoms J x, f a.val) =
      ∑' a : (J × ℝ) × ℕ, if (a.2 : ℝ≥0∞) < (x a.1.1).mass {a.1.2} then f a else 0 := by
  let U : Set ((J × ℝ) × ℕ) := {a | (a.2 : ℝ≥0∞) < (x a.1.1).mass {a.1.2}}
  let e : SpaceTimeAtoms J x ≃ U :=
    ⟨fun a => ⟨a.val, a.property⟩, fun a => ⟨a.val, a.property⟩,
      fun _ => rfl, fun _ => rfl⟩
  calc
    _ = ∑' a : U, f a.val := e.tsum_eq (fun a => f a.val)
    _ = ∑' a, U.indicator f a := tsum_subtype U f
    _ = _ := tsum_congr fun a => by
      by_cases ha : (a.2 : ℝ≥0∞) < (x a.1.1).mass {a.1.2} <;> simp [U, ha]


/-- Total labelled particle count across the observation-time windows. -/
def spaceTimeWindowCount {J : Finset ℝ} (W : J → Set ℝ) (x : ℝ → Configuration) : ℕ :=
  ∑ t : J, (x t).count (W t)

private def windowAtomSet {J : Finset ℝ} (W : J → Set ℝ) (x : ℝ → Configuration) :
    Set (SpaceTimeAtoms J x) := {a | a.val.1.2 ∈ W a.val.1.1}

private abbrev WindowAtoms {J : Finset ℝ} (W : J → Set ℝ) (x : ℝ → Configuration) :=
  ↥(windowAtomSet W x)

private theorem tsum_windowAtoms_one {J : Finset ℝ} (W : J → Set ℝ)
    (hW : ∀ t, MeasurableSet (W t)) (hWb : ∀ t, Bornology.IsBounded (W t))
    (x : ℝ → Configuration) :
    (∑' _a : WindowAtoms W x, (1 : ℝ≥0∞)) = (spaceTimeWindowCount W x : ℝ≥0∞) := by
  calc
    _ = ∑' a : SpaceTimeAtoms J x, (windowAtomSet W x).indicator (fun _ => (1 : ℝ≥0∞)) a :=
      tsum_subtype (windowAtomSet W x) (fun _ => 1)
    _ = ∑' a : SpaceTimeAtoms J x, if a.val.1.2 ∈ W a.val.1.1 then (1 : ℝ≥0∞) else 0 := by
      apply tsum_congr
      intro a
      by_cases ha : a.val.1.2 ∈ W a.val.1.1 <;> simp [windowAtomSet, ha]
    _ = ∑' a : (J × ℝ) × ℕ, if (a.2 : ℝ≥0∞) < (x a.1.1).mass {a.1.2} then
        (if a.1.2 ∈ W a.1.1 then (1 : ℝ≥0∞) else 0) else 0 :=
      tsum_spaceTimeAtoms J x (fun a => if a.1.2 ∈ W a.1.1 then (1 : ℝ≥0∞) else 0)
    _ = ∑' t : J, ∑' y : ℝ, if y ∈ W t then (x t).mass {y} else 0 := by
      simp_rw [ENNReal.tsum_prod']
      apply tsum_congr
      intro t
      apply tsum_congr
      intro y
      by_cases hy : y ∈ W t
      · simpa only [hy, ite_true] using tsum_multiplicity_eq_mass (x t) y
      · simp [hy]
    _ = ∑ t : J, (x t).mass (W t) := by
      simp_rw [tsum_singleton_restrict_eq_mass _ (hW _) (hWb _)]
      exact tsum_fintype _
    _ = (spaceTimeWindowCount W x : ℝ≥0∞) := by
      simp only [spaceTimeWindowCount, Nat.cast_sum]
      exact Finset.sum_congr rfl fun t _ => (x t).measure_eq_count (hW t) (hWb t)

private theorem finite_windowAtoms {J : Finset ℝ} (W : J → Set ℝ)
    (hW : ∀ t, MeasurableSet (W t)) (hWb : ∀ t, Bornology.IsBounded (W t))
    (x : ℝ → Configuration) : Finite (WindowAtoms W x) := by
  rcases finite_or_infinite (WindowAtoms W x) with h | h
  · exact h
  · let := h
    have hinf : (∑' _a : WindowAtoms W x, (1 : ℝ≥0∞)) = ⊤ := by simp [ENNReal.tsum_one]
    exact False.elim ((ENNReal.natCast_ne_top (spaceTimeWindowCount W x))
      ((tsum_windowAtoms_one W hW hWb x).symm.trans hinf))

private def windowEmbeddingEquiv {J : Finset ℝ} (W : J → Set ℝ)
    (x : ℝ → Configuration) (n : ℕ) :
    {e : Fin n ↪ SpaceTimeAtoms J x // ∀ i, (e i).val.1.2 ∈ W (e i).val.1.1} ≃
      (Fin n ↪ WindowAtoms W x) where
  toFun e := ⟨fun i => ⟨e.val i, e.property i⟩,
    fun i j hij => e.val.injective (congrArg Subtype.val hij)⟩
  invFun e := ⟨⟨fun i => (e i).val, fun i j hij => e.injective (Subtype.ext hij)⟩,
    fun i => (e i).property⟩
  left_inv e := by apply Subtype.ext; ext i; rfl
  right_inv e := by ext i; rfl

/-- Exact higher factorial window count. Labels retain repeated copies of spatial
atoms and distinguish identical spatial locations at different observation times. -/
theorem factorialCount_windowTuples_eq_descFactorial {J : Finset ℝ} (W : J → Set ℝ)
    (hW : ∀ t, MeasurableSet (W t)) (hWb : ∀ t, Bornology.IsBounded (W t))
    (x : ℝ → Configuration) (n : ℕ) :
    factorialCount J x n (windowTuples W n) =
      ((spaceTimeWindowCount W x).descFactorial n : ℝ≥0∞) := by
  let : Finite (WindowAtoms W x) := finite_windowAtoms W hW hWb x
  let : Fintype (WindowAtoms W x) := Fintype.ofFinite _
  have hcard : Fintype.card (WindowAtoms W x) = spaceTimeWindowCount W x := by
    have h := tsum_windowAtoms_one W hW hWb x
    simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
    exact_mod_cast h
  let U : Set (Fin n ↪ SpaceTimeAtoms J x) :=
    {e | ∀ i, (e i).val.1.2 ∈ W (e i).val.1.1}
  have he : (∑' _e : U, (1 : ℝ≥0∞)) = factorialCount J x n (windowTuples W n) := by
    calc
      _ = ∑' e, U.indicator (fun _ => (1 : ℝ≥0∞)) e := tsum_subtype U (fun _ => 1)
      _ = _ := by
        unfold factorialCount
        apply tsum_congr
        intro e
        by_cases he : ∀ i, (e i).val.1.2 ∈ W (e i).val.1.1 <;> simp [U, windowTuples, he]
  rw [← he]
  calc
    _ = ∑' _e : Fin n ↪ WindowAtoms W x, (1 : ℝ≥0∞) := (windowEmbeddingEquiv W x n).tsum_eq _
    _ = ((spaceTimeWindowCount W x).descFactorial n : ℝ≥0∞) := by
      simp [tsum_fintype, Fintype.card_embedding_eq, hcard]

theorem measurable_spaceTimeWindowCount {J : Finset ℝ} (W : J → Set ℝ)
    (hW : ∀ t, MeasurableSet (W t)) : Measurable (spaceTimeWindowCount W) :=
  Finset.measurable_sum _ fun t _ =>
    (Configuration.measurable_count (hW t)).comp (measurable_pi_apply (t : ℝ))

/-- Exact descending-factorial moments of the total mixed-time window count. -/
theorem Determinantal.expected_window_descFactorial {S : Set ℝ} {P : ConfigurationLaw}
    {K : CorrelationKernel} (h : Determinantal S P K) (J : Finset ℝ) (hJ : ↑J ⊆ S)
    (W : J → Set ℝ) (hW : ∀ t, MeasurableSet (W t))
    (hWb : ∀ t, Bornology.IsBounded (W t)) (n : ℕ) :
    (∫⁻ x, ((spaceTimeWindowCount W x).descFactorial n : ℝ≥0∞) ∂P) =
      ∫⁻ u in windowTuples W n, ENNReal.ofReal (correlationDet K J n u).re ∂spaceTimeReference J n := by
  simp_rw [← factorialCount_windowTuples_eq_descFactorial W hW hWb _ n]
  exact h.expected_window_factorialCount J hJ W hW n

/-- The source Hadamard growth bound for every mixed-time count factorial moment. -/
theorem Determinantal.expected_window_descFactorial_le {S : Set ℝ} {P : ConfigurationLaw}
    {K : CorrelationKernel} (h : Determinantal S P K) (J : Finset ℝ) (hJ : ↑J ⊆ S)
    (W : J → Set ℝ) (hW : ∀ t, MeasurableSet (W t)) (hWb : ∀ t, Bornology.IsBounded (W t))
    (C : ℝ) (hC : 0 ≤ C)
    (hK : ∀ s t : J, ∀ y ∈ W s, ∀ z ∈ W t, ‖K s y t z‖ ≤ C) (n : ℕ) :
    (∫⁻ x, ((spaceTimeWindowCount W x).descFactorial n : ℝ≥0∞) ∂P) ≤
      ENNReal.ofReal ((n : ℝ) ^ ((n : ℝ) / 2)) *
        (ENNReal.ofReal C * ∑ t : J, volume (W t)) ^ n := by
  have hb := h.expected_window_factorialCount_le_hadamard J hJ W hW C hC hK n
  simp_rw [factorialCount_windowTuples_eq_descFactorial W hW hWb _ n] at hb
  simpa only [ENNReal.ofReal_mul (Real.rpow_nonneg (Nat.cast_nonneg n) _),
    ENNReal.ofReal_pow hC, mul_pow, mul_assoc] using hb

/-- All ordinary local count moments are controlled by a finite Stirling sum
of the explicit Hadamard factorial-moment bounds. -/
theorem Determinantal.expected_windowCount_pow_le {S : Set ℝ} {P : ConfigurationLaw}
    {K : CorrelationKernel} (h : Determinantal S P K) (J : Finset ℝ) (hJ : ↑J ⊆ S)
    (W : J → Set ℝ) (hW : ∀ t, MeasurableSet (W t)) (hWb : ∀ t, Bornology.IsBounded (W t))
    (C : ℝ) (hC : 0 ≤ C)
    (hK : ∀ s t : J, ∀ y ∈ W s, ∀ z ∈ W t, ‖K s y t z‖ ≤ C) (m : ℕ) :
    (∫⁻ x, (spaceTimeWindowCount W x : ℝ≥0∞) ^ m ∂P) ≤
      ∑ j ∈ Finset.range (m + 1), (Nat.stirlingSecond m j : ℝ≥0∞) *
        (ENNReal.ofReal ((j : ℝ) ^ ((j : ℝ) / 2)) *
          (ENNReal.ofReal C * ∑ t : J, volume (W t)) ^ j) := by
  have hmeas (j : ℕ) : Measurable (fun x : ℝ → Configuration =>
      ((spaceTimeWindowCount W x).descFactorial j : ℝ≥0∞)) :=
    (measurable_of_countable (fun k : ℕ => (k.descFactorial j : ℝ≥0∞))).comp
      (measurable_spaceTimeWindowCount W hW)
  have hid (x : ℝ → Configuration) : (spaceTimeWindowCount W x : ℝ≥0∞) ^ m =
      ∑ j ∈ Finset.range (m + 1), (Nat.stirlingSecond m j : ℝ≥0∞) *
        ((spaceTimeWindowCount W x).descFactorial j : ℝ≥0∞) := by
    exact_mod_cast Nat.pow_eq_sum_stirlingSecond_mul_descFactorial (spaceTimeWindowCount W x) m
  simp_rw [hid]
  rw [lintegral_finsetSum (Finset.range (m + 1))
    (f := fun j (x : ℝ → Configuration) => (Nat.stirlingSecond m j : ℝ≥0∞) *
      ((spaceTimeWindowCount W x).descFactorial j : ℝ≥0∞))
    (fun j _ => measurable_const.mul (hmeas j))]
  apply Finset.sum_le_sum
  intro j _
  rw [lintegral_const_mul _ (hmeas j)]
  exact mul_le_mul' le_rfl (h.expected_window_descFactorial_le J hJ W hW hWb C hC hK j)

/-- Every ordinary bounded-window count moment is finite. -/
theorem Determinantal.expected_windowCount_pow_lt_top {S : Set ℝ} {P : ConfigurationLaw}
    {K : CorrelationKernel} (h : Determinantal S P K) (J : Finset ℝ) (hJ : ↑J ⊆ S)
    (W : J → Set ℝ) (hW : ∀ t, MeasurableSet (W t)) (hWb : ∀ t, Bornology.IsBounded (W t))
    (C : ℝ) (hC : 0 ≤ C)
    (hK : ∀ s t : J, ∀ y ∈ W s, ∀ z ∈ W t, ‖K s y t z‖ ≤ C) (m : ℕ) :
    (∫⁻ x, (spaceTimeWindowCount W x : ℝ≥0∞) ^ m ∂P) < ⊤ := by
  apply (h.expected_windowCount_pow_le J hJ W hW hWb C hC hK m).trans_lt
  apply ENNReal.sum_lt_top.mpr
  intro j _
  apply ENNReal.mul_lt_top (ENNReal.natCast_lt_top _)
  apply ENNReal.mul_lt_top ENNReal.ofReal_lt_top
  apply ENNReal.pow_lt_top
  apply ENNReal.mul_lt_top ENNReal.ofReal_lt_top
  exact ENNReal.sum_lt_top.mpr fun t _ => (hWb t).measure_lt_top



theorem Determinantal.exists_window_kernel_bound {S : Set ℝ} {P : ConfigurationLaw}
    {K : CorrelationKernel} (h : Determinantal S P K) (J : Finset ℝ) (hJ : ↑J ⊆ S)
    (W : J → Set ℝ) (hWb : ∀ t, Bornology.IsBounded (W t)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s t : J, ∀ y ∈ W s, ∀ z ∈ W t, ‖K s y t z‖ ≤ C := by
  have hb (s t : J) : ∃ C : ℝ, ∀ y ∈ W s, ∀ z ∈ W t, ‖K s y t z‖ ≤ C := by
    obtain ⟨C, hC⟩ := (h.2.1 s (hJ s.property) t (hJ t.property)).2
      (closure (W s) ×ˢ closure (W t))
      ((Metric.isCompact_of_isClosed_isBounded isClosed_closure (hWb s).closure).prod
        (Metric.isCompact_of_isClosed_isBounded isClosed_closure (hWb t).closure))
    exact ⟨C, fun y hy z hz => hC (y, z) ⟨subset_closure hy, subset_closure hz⟩⟩
  choose D hD using hb
  let C : ℝ := ∑ s : J, ∑ t : J, max 0 (D s t)
  refine ⟨C, Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => le_max_left _ _)), ?_⟩
  intro s t y hy z hz
  have hinner : max 0 (D s t) ≤ ∑ t' : J, max 0 (D s t') :=
    Finset.single_le_sum (fun _ _ => le_max_left _ _) (Finset.mem_univ t)
  have houter : (∑ t' : J, max 0 (D s t')) ≤ C :=
    Finset.single_le_sum (fun _ _ => Finset.sum_nonneg (fun _ _ => le_max_left _ _))
      (Finset.mem_univ s)
  exact (hD s t y hy z hz).trans ((le_max_right _ _).trans (hinner.trans houter))



theorem Determinantal.all_windowCount_moments_finite {S : Set ℝ} {P : ConfigurationLaw}
    {K : CorrelationKernel} (h : Determinantal S P K) (J : Finset ℝ) (hJ : ↑J ⊆ S)
    (W : J → Set ℝ) (hW : ∀ t, MeasurableSet (W t))
    (hWb : ∀ t, Bornology.IsBounded (W t)) :
    ∀ m : ℕ, (∫⁻ x, (spaceTimeWindowCount W x : ℝ≥0∞) ^ m ∂P) < ⊤ := by
  obtain ⟨C, hC, hK⟩ := h.exists_window_kernel_bound J hJ W hWb
  exact fun m => h.expected_windowCount_pow_lt_top J hJ W hW hWb C hC hK m

private theorem uniform_bound_of_locally_uniform_limit {E : Type*} [TopologicalSpace E]
    (F : ℕ → E → ℂ) (f : E → ℂ)
    (hf : Continuous f) (hconv : TendstoLocallyUniformly F f atTop)
    {A : Set E} (hAc : IsCompact A)
    (hF : ∀ N, ∃ C : ℝ, ∀ y ∈ A, ‖F N y‖ ≤ C) :
    ∃ C : ℝ, ∀ N y, y ∈ A → ‖F N y‖ ≤ C := by
  have hU := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hAc).mp
    hconv.tendstoLocallyUniformlyOn
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((Metric.tendstoUniformlyOn_iff.mp hU) 1 zero_lt_one)
  obtain ⟨C₀, hC₀⟩ := isBounded_iff_forall_norm_le.mp (hAc.image hf).isBounded
  choose D hD using hF
  let Q : ℝ := ∑ N ∈ Finset.range N₀, max 0 (D N)
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun _ _ => le_max_left _ _
  refine ⟨|C₀| + 1 + Q, fun N y hy => ?_⟩
  by_cases hN : N < N₀
  · have hterm : max 0 (D N) ≤ Q :=
      Finset.single_le_sum (fun k _ => le_max_left 0 (D k)) (Finset.mem_range.mpr hN)
    exact (hD N y hy).trans
      ((le_max_right _ _).trans (hterm.trans (by linarith [abs_nonneg C₀])))
  · have hdist := (hN₀ N (Nat.le_of_not_gt hN) y hy).le
    have hclose : ‖F N y - f y‖ ≤ 1 := by simpa only [dist_eq_norm, norm_sub_rev] using hdist
    have hbound : ‖F N y‖ ≤ C₀ + 1 := by
      calc
        ‖F N y‖ = ‖f y + (F N y - f y)‖ := by congr 1; abel
        _ ≤ ‖f y‖ + ‖F N y - f y‖ := norm_add_le _ _
        _ ≤ C₀ + 1 := add_le_add (hC₀ _ ⟨y, hy, rfl⟩) hclose
    exact hbound.trans (by linarith [le_abs_self C₀])

/-- Local uniform convergence controls all mixed-time kernel entries uniformly
over every fixed finite collection of bounded windows. -/
theorem exists_uniform_window_kernel_bound (J : Finset ℝ) (P : ℕ → ConfigurationLaw)
    (KN : ℕ → CorrelationKernel) (K : CorrelationKernel)
    (hD : ∀ N, Determinantal (↑J : Set ℝ) (P N) (KN N))
    (W : J → Set ℝ) (hWb : ∀ t, Bornology.IsBounded (W t))
    (hK : ∀ s t : J, Continuous (fun p : ℝ × ℝ => K s p.1 t p.2))
    (hconv : ∀ s t : J, TendstoLocallyUniformly
      (fun N (p : ℝ × ℝ) => KN N s p.1 t p.2)
      (fun p : ℝ × ℝ => K s p.1 t p.2) atTop) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N (s t : J), ∀ y ∈ W s, ∀ z ∈ W t, ‖KN N s y t z‖ ≤ C := by
  have hb (s t : J) : ∃ D : ℝ,
      ∀ N y, y ∈ W s → ∀ z ∈ W t, ‖KN N s y t z‖ ≤ D := by
    let A := closure (W s) ×ˢ closure (W t)
    have hAc : IsCompact A :=
      (Metric.isCompact_of_isClosed_isBounded isClosed_closure (hWb s).closure).prod
        (Metric.isCompact_of_isClosed_isBounded isClosed_closure (hWb t).closure)
    obtain ⟨D, hD'⟩ := uniform_bound_of_locally_uniform_limit
      (fun N (p : ℝ × ℝ) => KN N s p.1 t p.2) (fun p => K s p.1 t p.2)
      (hK s t) (hconv s t) hAc
      (fun N => ((hD N).2.1 s s.property t t.property).2 A hAc)
    exact ⟨D, fun N y hy z hz => hD' N (y, z) ⟨subset_closure hy, subset_closure hz⟩⟩
  choose D hD' using hb
  let C : ℝ := ∑ s : J, ∑ t : J, max 0 (D s t)
  refine ⟨C, Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => le_max_left _ _)), ?_⟩
  intro N s t y hy z hz
  have hinner : max 0 (D s t) ≤ ∑ t' : J, max 0 (D s t') :=
    Finset.single_le_sum (fun _ _ => le_max_left _ _) (Finset.mem_univ t)
  have houter : (∑ t' : J, max 0 (D s t')) ≤ C :=
    Finset.single_le_sum (fun _ _ => Finset.sum_nonneg (fun _ _ => le_max_left _ _))
      (Finset.mem_univ s)
  exact (hD' s t N y hy z hz).trans ((le_max_right _ _).trans (hinner.trans houter))

def windowMomentBound {J : Finset ℝ} (W : J → Set ℝ) (C : ℝ) (m : ℕ) : ℝ≥0∞ :=
  ∑ j ∈ Finset.range (m + 1), (Nat.stirlingSecond m j : ℝ≥0∞) *
    (ENNReal.ofReal ((j : ℝ) ^ ((j : ℝ) / 2)) *
      (ENNReal.ofReal C * ∑ t : J, volume (W t)) ^ j)

theorem windowMomentBound_lt_top {J : Finset ℝ} (W : J → Set ℝ)
    (hWb : ∀ t, Bornology.IsBounded (W t)) (C : ℝ) (m : ℕ) : windowMomentBound W C m < ⊤ := by
  apply ENNReal.sum_lt_top.mpr
  intro j _
  apply ENNReal.mul_lt_top (ENNReal.natCast_lt_top _)
  apply ENNReal.mul_lt_top ENNReal.ofReal_lt_top
  apply ENNReal.pow_lt_top
  apply ENNReal.mul_lt_top ENNReal.ofReal_lt_top
  exact ENNReal.sum_lt_top.mpr fun t _ => (hWb t).measure_lt_top

def finiteWindowCount {J : Finset ℝ} (W : J → Set ℝ) (x : J → Configuration) : ℕ :=
  ∑ t : J, (x t).count (W t)

theorem measurable_finiteWindowCount {J : Finset ℝ} (W : J → Set ℝ)
    (hW : ∀ t, MeasurableSet (W t)) : Measurable (finiteWindowCount W) :=
  Finset.measurable_sum _ fun t _ =>
    (Configuration.measurable_count (hW t)).comp (measurable_pi_apply t)

theorem lintegral_windowCount_pow_marginals (J : Finset ℝ) (P : ConfigurationLaw)
    (W : J → Set ℝ) (hW : ∀ t, MeasurableSet (W t)) (m : ℕ) :
    (∫⁻ x, (finiteWindowCount W x : ℝ≥0∞) ^ m ∂marginals J P) =
      ∫⁻ x, (spaceTimeWindowCount W x : ℝ≥0∞) ^ m ∂P := by
  exact lintegral_map
    ((measurable_of_countable (fun k : ℕ => (k : ℝ≥0∞) ^ m)).comp
      (measurable_finiteWindowCount W hW))
    (measurable_pi_iff.mpr fun t : J => measurable_pi_apply (t : ℝ))

/-- Uniform bounds on every mixed-time count moment under the actual finite
marginals. No count-moment premise is added to the kernel-convergence assumptions. -/
theorem exists_uniform_marginal_windowCount_moment_bounds
    (J : Finset ℝ) (P : ℕ → ConfigurationLaw) (KN : ℕ → CorrelationKernel) (K : CorrelationKernel)
    (hD : ∀ N, Determinantal (↑J : Set ℝ) (P N) (KN N))
    (W : J → Set ℝ) (hW : ∀ t, MeasurableSet (W t)) (hWb : ∀ t, Bornology.IsBounded (W t))
    (hK : ∀ s t : J, Continuous (fun p : ℝ × ℝ => K s p.1 t p.2))
    (hconv : ∀ s t : J, TendstoLocallyUniformly
      (fun N (p : ℝ × ℝ) => KN N s p.1 t p.2)
      (fun p : ℝ × ℝ => K s p.1 t p.2) atTop) :
    ∃ B : ℕ → ℝ≥0∞, (∀ m, B m < ⊤) ∧ ∀ N m,
      (∫⁻ x, (finiteWindowCount W x : ℝ≥0∞) ^ m ∂marginals J (P N)) ≤ B m := by
  obtain ⟨C, hC, hKN⟩ := exists_uniform_window_kernel_bound J P KN K hD W hWb hK hconv
  refine ⟨windowMomentBound W C, windowMomentBound_lt_top W hWb C, ?_⟩
  intro N m
  rw [lintegral_windowCount_pow_marginals J (P N) W hW m]
  exact (hD N).expected_windowCount_pow_le J (fun _ h => h) W hW hWb C hC (hKN N) m


end
end InfiniteDyson
