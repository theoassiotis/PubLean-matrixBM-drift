module
public import MatrixBMDrift.AppendixAGlobalChamber

/-! # Convex compact exhaustion of the strict positive chamber -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology
namespace MatrixBMDrift

/-- A bounded chamber chart, separated from zero and every collision face. -/
def appendixCompactChart (n k : ℕ) : Set (Row n) :=
  {x | (∀ i, 1/((k:ℝ)+1) ≤ x i ∧ x i ≤ (k:ℝ)+1) ∧
    ∀ i j, i < j → 1/((k:ℝ)+1) ≤ x j-x i}

lemma isClosed_appendixCompactChart (n k : ℕ) : IsClosed (appendixCompactChart n k) := by
  have hcoord := isClosed_iInter (fun i : Fin n =>
    (isClosed_le (continuous_const (y := 1/((k:ℝ)+1))) (continuous_apply i : Continuous (fun x : Row n => x i))).inter
      (isClosed_le (continuous_apply i : Continuous (fun x : Row n => x i)) (continuous_const (y := (k:ℝ)+1))))
  have hgap := isClosed_iInter (fun i : Fin n => isClosed_iInter (fun j : Fin n =>
    isClosed_iInter (fun _h : i < j => isClosed_le (continuous_const (y := 1/((k:ℝ)+1)))
      ((continuous_apply j : Continuous (fun x : Row n => x j)).sub (continuous_apply i : Continuous (fun x : Row n => x i))))))
  convert hcoord.inter hgap using 1
  ext x
  simp [appendixCompactChart]

lemma isCompact_appendixCompactChart (n k : ℕ) : IsCompact (appendixCompactChart n k) := by
  apply isCompact_Icc.of_isClosed_subset (isClosed_appendixCompactChart n k)
  intro x hx
  exact ⟨fun i => (hx.1 i).1, fun i => (hx.1 i).2⟩

lemma convex_appendixCompactChart (n k : ℕ) : Convex ℝ (appendixCompactChart n k) := by
  intro x hx y hy a b ha hb hab
  have he : a*(1/((k:ℝ)+1))+b*(1/((k:ℝ)+1)) = 1/((k:ℝ)+1) := by
    rw [← add_mul, hab, one_mul]
  have hu : a*((k:ℝ)+1)+b*((k:ℝ)+1) = (k:ℝ)+1 := by
    rw [← add_mul, hab, one_mul]
  constructor
  · intro i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    constructor
    · nlinarith [mul_nonneg ha (sub_nonneg.mpr (hx.1 i).1),
        mul_nonneg hb (sub_nonneg.mpr (hy.1 i).1)]
    · nlinarith [mul_nonneg ha (sub_nonneg.mpr (hx.1 i).2),
        mul_nonneg hb (sub_nonneg.mpr (hy.1 i).2)]
  · intro i j hij
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [mul_nonneg ha (sub_nonneg.mpr (hx.2 i j hij)),
      mul_nonneg hb (sub_nonneg.mpr (hy.2 i j hij))]

lemma appendixCompactChart_subset_positiveChamber (n k : ℕ) :
    appendixCompactChart n k ⊆ positiveChamber n := by
  intro x hx
  have he : 0 < 1/((k:ℝ)+1) := by positivity
  exact ⟨fun i => he.trans_le (hx.1 i).1, fun i j hij => sub_pos.mp (he.trans_le (hx.2 i j hij))⟩

lemma monotone_appendixCompactChart (n : ℕ) : Monotone (appendixCompactChart n) := by
  intro k l hkl x hx
  have he : 1/((l:ℝ)+1) ≤ 1/((k:ℝ)+1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hkl 1)
  have hu : (k:ℝ)+1 ≤ (l:ℝ)+1 := by exact_mod_cast Nat.add_le_add_right hkl 1
  exact ⟨fun i => ⟨he.trans (hx.1 i).1, (hx.1 i).2.trans hu⟩,
    fun i j hij => he.trans (hx.2 i j hij)⟩

/-- Every prescribed strict positive initial row belongs to all sufficiently
large compact charts of the explicit exhaustion. -/
theorem eventually_mem_appendixCompactChart {n : ℕ} (x : Row n)
    (hx : x ∈ positiveChamber n) : ∀ᶠ k : ℕ in atTop, x ∈ appendixCompactChart n k := by
  have hlo (i : Fin n) : ∀ᶠ k : ℕ in atTop, 1/((k:ℝ)+1) ≤ x i :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const (hx.1 i)).mono (fun _ h => h.le)
  have hhi (i : Fin n) : ∀ᶠ k : ℕ in atTop, x i ≤ (k:ℝ)+1 := by
    apply eventually_atTop.mpr
    refine ⟨⌈x i⌉₊, fun k hk => ?_⟩
    have h : (⌈x i⌉₊ : ℝ) ≤ k := by exact_mod_cast hk
    exact (Nat.le_ceil (x i)).trans (h.trans (by linarith))
  have hgap (i j : Fin n) : ∀ᶠ k : ℕ in atTop,
      i < j → 1/((k:ℝ)+1) ≤ x j-x i := by
    by_cases hij : i < j
    · exact (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const
        (sub_pos.mpr (hx.2 hij))).mono (fun _ h _ => h.le)
    · exact Eventually.of_forall (fun _ => fun h => (hij h).elim)
  filter_upwards [eventually_all.mpr hlo, eventually_all.mpr hhi,
    eventually_all.mpr (fun i => eventually_all.mpr (hgap i))] with k hL hU hG
  exact ⟨fun i => ⟨hL i, hU i⟩, hG⟩

/-- The compact charts exhaust exactly the paper's strict positive chamber. -/
theorem iUnion_appendixCompactChart (n : ℕ) :
    (⋃ k, appendixCompactChart n k) = positiveChamber n := by
  apply Subset.antisymm
  · exact iUnion_subset (fun k => appendixCompactChart_subset_positiveChamber n k)
  · intro x hx
    obtain ⟨k, hk⟩ := (eventually_mem_appendixCompactChart x hx).exists
    exact mem_iUnion.mpr ⟨k, hk⟩

/-- Actual same-basis strong solutions for every sufficiently large member of
the explicit compact exhaustion, from any prescribed strict positive start.
The conclusion is about the globally bounded chart extensions; consistency
across exit times and global nonexplosion are not assumed or asserted. -/
theorem DiffusionFamily.IsAdmissible.exists_appendix_exhaustion_strongSolutions
    {D : DiffusionFamily} (hD : D.IsAdmissible) (hI : D.interval = Ioi 0)
    (hentrance : EntranceZeroNaturalInfinity D.a D.b) {n : ℕ} (rate : Row n)
    (horder : StrictMono rate) (hr : ∀ i, 0 ≤ rate i) (x : Row n) (hx : x ∈ positiveChamber n)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [MeasureTheory.IsProbabilityMeasure P]
    (B : Fin n → Time → Ω → ℝ) (hB : ∀ i, ProbabilityTheory.IsBrownianReal (B i) P)
    (ℱ : MeasureTheory.Filtration Time mΩ) (hBa : ∀ i, MeasureTheory.StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t → ProbabilityTheory.Indep
      (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P) :
    ∀ᶠ k : ℕ in atTop, ∃ b σ : Row n → Row n, ∃ Y : Time → Ω → Row n,
      EqOn b (appendixSingularDrift D rate) (appendixCompactChart n k) ∧
      EqOn σ (@appendixDiffusionCoefficient D n) (appendixCompactChart n k) ∧
      IsAppendixDiagonalStrongSolution B hB ℱ hBa hind b σ (fun _ => x) Y ∧
      ∀ Z : Time → Ω → Row n,
        IsAppendixDiagonalStrongSolution B hB ℱ hBa hind b σ (fun _ => x) Z →
          ∀ᵐ ω ∂P, ∀ t, Y t ω = Z t ω := by
  filter_upwards [eventually_mem_appendixCompactChart x hx] with k hk
  exact hD.exists_appendix_compact_strongSolution rate hr (appendixCompactChart n k)
    (isCompact_appendixCompactChart n k) (convex_appendixCompactChart n k)
    ((appendixCompactChart_subset_positiveChamber n k).trans
      (hD.positiveChamber_subset_appendixRegularDomain hI hentrance rate horder hr))
    P B hB ℱ hBa hind (fun _ => x) stronglyMeasurable_const (MeasureTheory.ae_of_all _ (fun _ => hk))

end MatrixBMDrift
