module

public import InfiniteDyson.RestartSymmetricDensityDenseAssembly
public import InfiniteDyson.DenseSaddleClosedCutoff

/-! Canonical rank and finite edge of each actual closed symmetric
truncation, including rows containing no positive root. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal
namespace InfiniteDyson
noncomputable section

def RestartClosedFamily.denseRank {ξ : Configuration} {b : ℝ} {v : ExtendedInitial b}
    (F : RestartClosedFamily ξ v) {a : ℕ → ℝ} (ha : PositiveRootSequence a)
    (origin : Bool) (n : ℕ) : ℕ :=
  Classical.choose (exists_denseRootsWithOrigin_eq_closed_cutoff ha origin
    (L := ((n+F.offset:ℕ):ℝ)) (by positivity))

def RestartClosedFamily.denseSize {ξ : Configuration} {b : ℝ} {v : ExtendedInitial b}
    (F : RestartClosedFamily ξ v) {a : ℕ → ℝ} (ha : PositiveRootSequence a)
    (origin : Bool) (n : ℕ) : ℕ :=
  2 * F.denseRank ha origin n + (if origin then 1 else 0)

def RestartClosedFamily.denseEdge {ξ : Configuration} {b : ℝ} {v : ExtendedInitial b}
    (F : RestartClosedFamily ξ v) {a : ℕ → ℝ} (ha : PositiveRootSequence a)
    (origin : Bool) (n : ℕ) : ℝ :=
  if F.denseRank ha origin n = 0 then 0 else a (F.denseRank ha origin n)

/-- The selected rank is identified with the literal closed restriction,
not supplied as an additional equality premise. -/
theorem RestartClosedFamily.mass_eq_denseRootsWithOrigin
    {ξ : Configuration} {b : ℝ} {v : ExtendedInitial b} (F : RestartClosedFamily ξ v)
    {a : ℕ → ℝ} (ha : PositiveRootSequence a) (origin : Bool)
    (hξ : ξ.mass = symmetricRootMeasure origin a) (n : ℕ) :
    (F.initial n).mass = denseRootsWithOrigin a origin (F.denseRank ha origin n) := by
  have hs := (Classical.choose_spec (exists_denseRootsWithOrigin_eq_closed_cutoff ha origin
    (L := ((n+F.offset:ℕ):ℝ)) (by positivity))).1
  change ξ.mass.restrict _ = _
  rw [hξ]
  exact hs

/-- The particle number used in the Gaussian-perturbation bound is exactly
the total mass of the actual finite initial configuration. -/
theorem RestartClosedFamily.mass_univ_eq_denseSize
    {ξ : Configuration} {b : ℝ} {v : ExtendedInitial b} (F : RestartClosedFamily ξ v)
    {a : ℕ → ℝ} (ha : PositiveRootSequence a) (origin : Bool)
    (hξ : ξ.mass = symmetricRootMeasure origin a) (n : ℕ) :
    (F.initial n).mass univ = (F.denseSize ha origin n : ℝ≥0∞) := by
  rw [F.mass_eq_denseRootsWithOrigin ha origin hξ n, denseRootsWithOrigin_apply_univ]
  cases origin <;> simp [RestartClosedFamily.denseSize, Nat.cast_add, Nat.cast_mul]

theorem RestartClosedFamily.denseEdge_nonneg
    {ξ : Configuration} {b : ℝ} {v : ExtendedInitial b} (F : RestartClosedFamily ξ v)
    {a : ℕ → ℝ} (ha : PositiveRootSequence a) (origin : Bool) (n : ℕ) :
    0 ≤ F.denseEdge ha origin n := by
  unfold denseEdge
  split_ifs with h
  · exact le_rfl
  · exact (ha.1 _ (Nat.one_le_iff_ne_zero.mpr h)).le

/-- Literal UC supplies the finite rank bound for every actual closed row;
the possible origin-only rows are handled by enlarging the constant. -/
theorem RestartClosedFamily.exists_denseSize_bound_of_upper_count
    {ξ : Configuration} {b : ℝ} {v : ExtendedInitial b} (F : RestartClosedFamily ξ v)
    {a : ℕ → ℝ} (ha : PositiveRootSequence a) (origin : Bool)
    (hξ : ξ.mass = symmetricRootMeasure origin a) {q C : ℝ}
    (hq : 1 ≤ q) (hC : 0 < C)
    (hUpper : ∀ u s : ℝ, 0 ≤ u → 0 < s → (ξ.mass (Icc (u-s) (u+s))).toReal ≤
      C*(1+s*(1+u)^(q-1)+s^q)) :
    ∃ A : ℝ, 0 < A ∧ ∀ n, (F.denseSize ha origin n : ℝ) ≤
      A*(1+F.denseEdge ha origin n+(F.denseEdge ha origin n)^q) := by
  refine ⟨C+1, by linarith, ?_⟩
  intro n
  by_cases hN : F.denseRank ha origin n = 0
  · have hq0 : q ≠ 0 := by linarith
    cases origin <;> simp [denseSize, denseEdge, hN, Real.zero_rpow hq0] <;> linarith
  · have h := denseRootRank_le_of_upper_count ha hξ hUpper (Nat.one_le_iff_ne_zero.mpr hN)
    have hp := ha.1 _ (Nat.one_le_iff_ne_zero.mpr hN)
    have hh : 0 ≤ 1+a (F.denseRank ha origin n)+a (F.denseRank ha origin n)^q := by positivity
    have hs : (F.denseSize ha origin n : ℝ) =
        2*(F.denseRank ha origin n:ℝ)+(if origin then 1 else 0) := by
      cases origin <;> simp [denseSize, Nat.cast_add, Nat.cast_mul]
    rw [hs, denseEdge, if_neg hN]
    exact h.trans (by nlinarith)


/-- Exact global bound for literal closed truncations of a symmetric root
sequence. The finite rank and edge, and their UC estimate, are all derived. -/
theorem RestartClosedFamily.exists_dense_global_density_bound
    {ξ : Configuration} {b : ℝ} {v : ExtendedInitial b} (hv : NaturalData ξ v)
    (F : RestartClosedFamily ξ v) {a : ℕ → ℝ} (ha : PositiveRootSequence a)
    (origin : Bool) (hξ : ξ.mass = symmetricRootMeasure origin a)
    {t q U C D R : ℝ} (ht : 0 < t) (hq : 1 ≤ q) (hq2 : q < 2)
    (hU : 0 < U) (hC : 0 < C) (hD : 0 < D) (hR : 1 ≤ R)
    (hUpper : ∀ u s : ℝ, 0 ≤ u → 0 < s → (ξ.mass (Icc (u-s) (u+s))).toReal ≤
      U*(1+s*(1+u)^(q-1)+s^q))
    (hwegner : ∀ n l r, l < r → (∫⁻ z, (z t).mass (Ioc l r) ∂F.law n) ≤
      ENNReal.ofReal ((C*Real.sqrt (F.denseSize ha origin n))*(r-l)))
    (hinterior : ∀ n x, R ≤ |x| → 16*|x| ≤ F.denseEdge ha origin n →
      restartLawDensity F.kernels t (some n) x ≤ D*(1+|x|^(q-1))) :
    ∃ B : ℝ, 0 < B ∧ ∀ j x,
      restartLawDensity F.kernels t j x ≤ B*(1+|x|^(q/2)) := by
  obtain ⟨A,hA,hrank⟩ := F.exists_denseSize_bound_of_upper_count ha origin hξ hq hU hUpper
  exact F.exists_global_density_bound_of_interior_expected_counts hv ht hq hq2 hA hC hD hR
    (F.denseSize ha origin) (F.denseEdge ha origin) (F.denseEdge_nonneg ha origin)
    hrank hwegner hinterior

/-- Symmetric dense original data require only literal UC, the two explicit
density estimates, and original-law concentration events. Simplicity,
finite rank selection, mean cancellation, and density regularity are derived. -/
theorem RestartClosedFamily.densityCountControl_of_dense_original_inputs
    {Xi : DysonFamily} (hXi : TheoremAConstruction Xi)
    {ξ : Configuration} {b : ℝ} {v : ExtendedInitial b} (hv : NaturalData ξ v)
    (F : RestartClosedFamily ξ v) {a : ℕ → ℝ} (ha : PositiveRootSequence a)
    (origin : Bool) (hξ : ξ.mass = symmetricRootMeasure origin a)
    {t q U C D R δ : ℝ} (ht : 0 < t) (hq : 1 ≤ q) (hq2 : q < 2)
    (hU : 0 < U) (hC : 0 < C) (hD : 0 < D) (hR : 1 ≤ R)
    (hqδ : q/2 < δ) (hδ : δ < 1)
    (hUpper : ∀ u s : ℝ, 0 ≤ u → 0 < s → (ξ.mass (Icc (u-s) (u+s))).toReal ≤
      U*(1+s*(1+u)^(q-1)+s^q))
    (hwegner : ∀ n l r, l < r → (∫⁻ z, (z t).mass (Ioc l r) ∂F.law n) ≤
      ENNReal.ofReal ((C*Real.sqrt (F.denseSize ha origin n))*(r-l)))
    (hinterior : ∀ n x, R ≤ |x| → 16*|x| ≤ F.denseEdge ha origin n →
      restartLawDensity F.kernels t (some n) x ≤ D*(1+|x|^(q-1)))
    (hcount : ∀ η : ℝ, 0 < η → ∃ H : ℝ, 0 ≤ H ∧ ∀ᶠ L : ℝ in atTop,
      ∀ j, ∃ E : Set Configuration, MeasurableSet E ∧
        (∀ ζ ∈ E, RestartCountDiscrepancies ζ (restartLawDensity F.kernels t j) δ H L) ∧
        (((F.laws (Xi.withInitial b v)) j).map (fun x => x t)).real Eᶜ ≤ η) :
    RestartDensityCountControl (F.laws (Xi.withInitial b v)) F.kernels t := by
  obtain ⟨B,hB,hbound⟩ := F.exists_dense_global_density_bound hv ha origin hξ ht hq hq2
    hU hC hD hR hUpper hwegner hinterior
  have hs := Configuration.simple_of_symmetric_positive_roots ha hξ
  have hSym : ξ.mass.map (fun x : ℝ => -x) = ξ.mass := by
    rw [hξ, symmetricRootMeasure_map_neg]
  exact F.densityCountControl_of_symmetric hXi hv hs hSym ht
    (by linarith : 0 ≤ q/2) hqδ hδ hB hbound hcount

end
end InfiniteDyson
