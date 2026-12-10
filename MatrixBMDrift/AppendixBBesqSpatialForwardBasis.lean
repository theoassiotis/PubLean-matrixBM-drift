module

public import MatrixBMDrift.AppendixBBesqSpatialForward

/-! The active virtual sources of the alternating BESQ array have an
upper triangular expansion in Bessel ratios at every primal level. -/

@[expose] public section
noncomputable section

open Set MeasureTheory Matrix
open scoped BigOperators

namespace MatrixBMDrift.AppendixB

/-- The two successive forward transfers act linearly on any finite
combination of the active ratio columns, with actual scalar integrability. -/
theorem besqArrayForward_finset_ratios {ι : Type*} (s : Finset ι)
    {ν ρ θ y : ℝ} (hν : 0 ≤ ν) (hρ : 0 ≤ ρ) (hθ : 0 ≤ θ) (hy : 0 < y)
    (r c : ι → ℝ) (hr : ∀ i ∈ s, 0 ≤ r i) (hrθ : ∀ i ∈ s, r i < θ)
    (f : ℝ → ℝ) (hf : ∀ x > 0, f x = ∑ i ∈ s, c i * besqArrayRatio ν (r i) ρ x) :
    IntegrableOn (fun x => besqArrayEqualForward ν ρ θ f x *
      -besqArrayUnequalWeight ν θ x) (Ioo 0 y) ∧
    besqArrayUnequalForward ν θ (besqArrayEqualForward ν ρ θ f) y =
      ∑ i ∈ s, c i / (θ-r i) * (besqArrayRatio ν (r i) θ y - 1) := by
  let E (i : ι) := besqArrayEqualForward ν ρ θ (besqArrayRatio ν (r i) ρ)
  have hE (v : ℝ) (hv : 0 < v) :
      besqArrayEqualForward ν ρ θ f v = ∑ i ∈ s, c i * E i v := by
    have hi (i : ι) (his : i ∈ s) :
        Integrable (fun x => c i * (besqArrayRatio ν (r i) ρ x *
          besqArrayEqualWeight ν ρ θ x)) (volume.restrict (Ioo 0 v)) :=
      (besqArrayEqualForward_ratio_flux hν (hr i his) hρ hθ hv).1.const_mul _
    unfold besqArrayEqualForward
    calc
      _ = ∫ x in Ioo (0:ℝ) v, ∑ i ∈ s,
          c i * (besqArrayRatio ν (r i) ρ x * besqArrayEqualWeight ν ρ θ x) := by
        apply setIntegral_congr_fun measurableSet_Ioo
        intro x hx
        dsimp only
        rw [hf x hx.1, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        exact mul_assoc _ _ _
      _ = _ := by
        rw [integral_finsetSum _ hi]
        simp_rw [integral_const_mul]
        rfl
  have he (x : ℝ) (hx : x ∈ Ioo (0:ℝ) y) :
      besqArrayEqualForward ν ρ θ f x * -besqArrayUnequalWeight ν θ x =
        ∑ i ∈ s, c i * (E i x * -besqArrayUnequalWeight ν θ x) := by
    rw [hE x hx.1, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun i _ => mul_assoc _ _ _)
  have hi (i : ι) (his : i ∈ s) :
      Integrable (fun x => c i * (E i x * -besqArrayUnequalWeight ν θ x))
        (volume.restrict (Ioo 0 y)) :=
    (besqArrayForward_ratio hν (hr i his) hρ hθ (hrθ i his) hy).1.const_mul _
  constructor
  · apply (integrable_finsetSum s hi).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact (he x hx).symm
  · unfold besqArrayUnequalForward
    rw [setIntegral_congr_fun measurableSet_Ioo he, integral_finsetSum _ hi]
    apply Finset.sum_congr rfl
    intro i his
    rw [integral_const_mul]
    change c i * besqArrayUnequalForward ν θ (E i) y = _
    rw [(besqArrayForward_ratio hν (hr i his) hρ hθ (hrθ i his) hy).2]
    ring

/-- Physical forward columns at odd paper levels. A single virtual source
is born at each odd level, with initial function one. Older columns pass
through the actual equal link and then the signed unequal link. -/
def besqArrayOddForward (ν : ℝ) (rate : ℕ → ℝ) : ℕ → ℕ → ℝ → ℝ
  | 0, i, _ => if i = 0 then 1 else 0
  | j+1, i, y =>
    if i = j+1 then 1
    else if i ≤ j then
      besqArrayUnequalForward ν (rate (j+1))
        (besqArrayEqualForward ν (rate j) (rate (j+1))
          (besqArrayOddForward ν rate j i)) y
    else 0

/-- The real forward column at the even paper level between consecutive
births. -/
def besqArrayEvenForward (ν : ℝ) (rate : ℕ → ℝ) (j i : ℕ) (y : ℝ) : ℝ :=
  besqArrayEqualForward ν (rate j) (rate (j+1)) (besqArrayOddForward ν rate j i) y

/-- Terminal change of basis from the actual forward virtual columns to
the ratio columns, with a positive diagonal and literal finite indexing. -/
theorem exists_besqArrayOddForward_basis {ν : ℝ} (hν : 0 ≤ ν) (rate : ℕ → ℝ)
    (j : ℕ) (hRate : ∀ i ≤ j, 0 ≤ rate i)
    (hStrict : ∀ i k, i < k → k ≤ j → rate i < rate k) :
    ∃ C : Matrix (Fin (j+1)) (Fin (j+1)) ℝ,
      C.IsUpperTriangular ∧ (∀ i, 0 < C i i) ∧
      ∀ (i : Fin (j+1)) y, 0 < y →
        besqArrayOddForward ν rate j i.val y =
          ∑ p : Fin (j+1), C i p * besqArrayRatio ν (rate p.val) (rate j) y := by
  induction j with
  | zero =>
    refine ⟨fun _ _ => 1, ?_, (fun _ => zero_lt_one), ?_⟩
    · intro i k hik
      rcases i with ⟨i,hi⟩
      rcases k with ⟨k,hk⟩
      change k < i at hik
      omega
    · intro i y hy
      simp [besqArrayOddForward, besqArrayRatio,
        div_self (besselPhi_pos hν (hRate 0 le_rfl) hy.le).ne']
  | succ j ih =>
    obtain ⟨C, hTri, hDiag, hC⟩ :=
      ih (fun i hi => hRate i (by omega)) (fun i k hik hk => hStrict i k hik (by omega))
    let θ := rate (j+1)
    let A (i p : Fin (j+1)) := C i p / (θ-rate p.val)
    let D : Matrix (Fin (j+2)) (Fin (j+2)) ℝ := fun i p =>
      Fin.lastCases (Fin.lastCases 1 (fun _ => 0) p)
        (fun i₀ => Fin.lastCases (-∑ q, A i₀ q) (A i₀) p) i
    refine ⟨D, ?_, ?_, ?_⟩
    · intro i k hki
      induction i using Fin.lastCases with
      | last =>
        induction k using Fin.lastCases with
        | last => exact (lt_irrefl _ hki).elim
        | cast k => simp [D]
      | cast i =>
        induction k using Fin.lastCases with
        | last => exact (not_lt_of_ge (Fin.le_last _) hki).elim
        | cast k =>
          have hk : k < i := Fin.castSucc_lt_castSucc_iff.mp hki
          have hz : C i k = 0 := hTri hk
          simp [D, A, hz]
    · intro i
      induction i using Fin.lastCases with
      | last => simp [D]
      | cast i =>
        simpa only [D, Fin.lastCases_castSucc, A] using
          div_pos (hDiag i) (sub_pos.mpr (hStrict i.val (j+1) (by omega) le_rfl))
    · intro i y hy
      rw [Fin.sum_univ_castSucc]
      induction i using Fin.lastCases with
      | last =>
        have hθy := besselPhi_pos hν (hRate (j+1) le_rfl) hy.le
        simp [D, besqArrayOddForward, Fin.val_last, besqArrayRatio, div_self hθy.ne']
      | cast i =>
        have hi : i.val ≤ j := by omega
        have hi' : i.val ≠ j+1 := by omega
        have h := (besqArrayForward_finset_ratios Finset.univ hν (hRate j (by omega))
          (hRate (j+1) le_rfl) hy (fun p : Fin (j+1) => rate p.val) (C i)
          (fun p _ => hRate p.val (by omega))
          (fun p _ => hStrict p.val (j+1) (by omega) le_rfl) _ (hC i)).2
        have hself : besqArrayRatio ν (rate (j+1)) (rate (j+1)) y = 1 :=
          div_self (besselPhi_pos hν (hRate (j+1) le_rfl) hy.le).ne'
        simp only [besqArrayOddForward, Fin.val_castSucc, hi', ite_false, hi, ite_true,
          D, Fin.lastCases_castSucc, Fin.lastCases_last, Fin.val_last, hself, mul_one]
        change _ = (∑ p, A i p * besqArrayRatio ν (rate p.val) (rate (j+1)) y) - ∑ p, A i p
        rw [h]
        simp only [A, θ, mul_sub, mul_one, Finset.sum_sub_distrib]

end MatrixBMDrift.AppendixB
