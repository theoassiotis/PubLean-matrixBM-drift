module

public import InfiniteDyson.TsaiGapDisplacementCleanup

/-! Measurable increasing compact-horizon constants for the final paragraph
of Assiotis–Li, arXiv:2609.26386v1, Lemma 8.17. Countable measurable
versions are used only for the constants; every bound is for the actual
continuous supplied paths on one common probability-one event. -/

@[expose] public section
open Set Filter MeasureTheory
open scoped BigOperators NNReal ENNReal Topology
namespace InfiniteDyson
noncomputable section

/-- Countably many measurable, almost-surely continuous processes with
an almost-sure common bound on each integer horizon admit measurable,
nonnegative increasing bounds for every real nonnegative horizon on a
single probability-one event. No completeness of a filtration or measure
space is used. -/
theorem exists_measurable_increasing_compact_bounds
    {Ω ι : Type*} [m : MeasurableSpace Ω] [Countable ι] {P : Measure Ω}
    (f : ι → Time → Ω → ℝ) (hm : ∀ i t, Measurable (f i t))
    (hc : ∀ᵐ ω ∂P, ∀ i, Continuous (fun t => f i t ω))
    (hb : ∀ n : ℕ, ∀ᵐ ω ∂P, ∃ C : ℝ, 0 ≤ C ∧ ∀ i t, t ≤ (n : Time) → |f i t ω| ≤ C) :
    ∃ C : Time → Ω → ℝ,
      (∀ T, Measurable (C T)) ∧
      (∀ ω, Monotone (fun T => C T ω)) ∧
      (∀ T ω, 0 ≤ C T ω) ∧
      ∀ᵐ ω ∂P, ∀ T i t, t ≤ T → |f i t ω| ≤ C T ω := by
  classical
  have hAM (n : ℕ) (i : ι) := aestronglyMeasurable_compactPrefixAbs (f i) (hm i)
    (hc.mono (fun ω hω => hω i)) (n : Time)
  let p : ℕ → ι → Ω → ℝ := fun n i => (hAM n i).mk (fun ω => compactPrefixAbs (fun t => f i t ω) (n : Time))
  have hpm (n : ℕ) (i : ι) : Measurable (p n i) := (hAM n i).measurable_mk
  have hpeq : ∀ᵐ ω ∂P, ∀ (n : ℕ) (i : ι), compactPrefixAbs (fun t => f i t ω) (n : Time) = p n i ω :=
    ae_all_iff.mpr (fun n => ae_all_iff.mpr (fun i => (hAM n i).ae_eq_mk))
  let E : ℕ → Ω → ℝ≥0∞ := fun n ω => ⨆ r : ℕ, ⨆ (_ : r ≤ n), ⨆ i : ι, ENNReal.ofReal (p r i ω)
  have hEm (n : ℕ) : Measurable (E n) := by
    apply Measurable.iSup
    intro r
    apply Measurable.iSup
    intro hr
    apply Measurable.iSup
    intro i
    exact ENNReal.measurable_ofReal.comp (hpm r i)
  have hmono (ω : Ω) : Monotone (fun n => E n ω) := by
    intro n m hnm
    refine iSup_le fun r => iSup_le fun hr => iSup_le fun i => ?_
    exact le_iSup_of_le r (le_iSup_of_le (hr.trans hnm) (le_iSup (fun i => ENNReal.ofReal (p r i ω)) i))
  let G : Set Ω := {ω | ∀ n, E n ω ≠ ⊤}
  have hGm : MeasurableSet G := by
    have heG : G = ⋂ n : ℕ, {ω | E n ω ≠ ⊤} := by ext ω; simp only [G, mem_ofPred_eq, mem_iInter]
    rw [heG]
    apply MeasurableSet.iInter
    intro n
    exact (measurableSet_eq_fun (hEm n) measurable_const).compl
  have hGae : ∀ᵐ ω ∂P, ω ∈ G := by
    filter_upwards [hpeq, ae_all_iff.mpr hb] with ω he hbω
    intro n
    obtain ⟨C, hC, hcap⟩ := hbω n
    have hEn : E n ω ≤ ENNReal.ofReal C := by
      refine iSup_le fun r => iSup_le fun hr => iSup_le fun i => ?_
      apply ENNReal.ofReal_le_ofReal
      rw [← he r i]
      apply csSup_le ((nonempty_Icc.mpr (show (0 : Time) ≤ r from zero_le)).image _)
      rintro y ⟨t, ht, rfl⟩
      exact hcap i t (ht.2.trans (by exact_mod_cast hr))
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hEn
  let C : Time → Ω → ℝ := fun T ω => if ω ∈ G then 1+(E (Nat.ceil (T : ℝ)) ω).toReal else 1
  have hCm (T : Time) : Measurable (C T) :=
    Measurable.ite hGm ((ENNReal.measurable_toReal.comp (hEm _)).const_add 1) measurable_const
  have hCmono (ω : Ω) : Monotone (fun T => C T ω) := by
    intro S T hST
    dsimp only [C]
    by_cases hω : ω ∈ G
    · rw [ite_eq_left hω, ite_eq_left hω]
      have hceil := Nat.ceil_mono (show (S : ℝ) ≤ T from hST)
      exact add_le_add_right (ENNReal.toReal_mono (hω _) (hmono ω hceil)) 1
    · simp only [ite_eq_right hω, le_refl]
  refine ⟨C, hCm, hCmono, ?_, ?_⟩
  · intro T ω
    dsimp only [C]
    split_ifs <;> positivity
  · filter_upwards [hGae, hpeq, hc] with ω hG he hcont
    intro T i t ht
    have hTceil : T ≤ (Nat.ceil (T : ℝ) : Time) := by exact_mod_cast Nat.le_ceil (T : ℝ)
    have hpref := le_compactPrefixAbs (hcont i) (ht.trans hTceil)
    rw [he (Nat.ceil (T : ℝ)) i] at hpref
    have hle : ENNReal.ofReal |f i t ω| ≤ E (Nat.ceil (T : ℝ)) ω :=
      (ENNReal.ofReal_le_ofReal hpref).trans
        (le_iSup_of_le (Nat.ceil (T : ℝ)) (le_iSup_of_le le_rfl (le_iSup (fun j => ENNReal.ofReal (p (Nat.ceil (T : ℝ)) j ω)) i)))
    have hh := (ENNReal.ofReal_le_iff_le_toReal (hG _)).mp hle
    dsimp only [C]
    rw [ite_eq_left hG]
    linarith

/-- The normalized actual finite cumulative discrepancy as a signed scalar
process. Taking its absolute value gives the source quantity in (8.22). -/
def normalizedFiniteGapDisplacement {Ω : Type*} (a : FiniteRow) (X : Particles Ω)
    (κ : ℝ) (target : ℤ) (t : Time) (ω : Ω) : ℝ :=
  |(target : ℝ)|^(κ-1)*finiteGapDisplacement a.left a.right
    (fun i => realGaps (fun j => X j t ω) i-realGaps a.positions i) target

/-- The final measurable increasing constants in Lemma 8.17 are obtained
from the actual finite SDEs and the established integer-horizon estimates.
Every finite label, every finite system and every real time is covered on
one common probability-one event. -/
theorem exists_measurable_increasing_finite_gap_displacement_bounds
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration Time mΩ}
    {B : Particles Ω} {XN : ℕ → Particles Ω} {a : ℕ → FiniteRow} {β κ : ℝ}
    (hXN : ∀ N, FiniteDysonSolution P F B β (a N).labels (a N).positions (XN N))
    (hb : ∀ r : ℕ, ∀ᵐ ω ∂P, ∃ A : ℝ, 0 ≤ A ∧ ∀ N t, t ≤ (r : Time) → ∀ target : ℤ, target ≠ 0 →
      |(target : ℝ)|^(κ-1)*|finiteGapDisplacement (a N).left (a N).right
        (fun i => realGaps (fun j => XN N j t ω) i-realGaps (a N).positions i) target| ≤ A) :
    ∃ C : Time → Ω → ℝ,
      (∀ T, Measurable (C T)) ∧ (∀ ω, Monotone (fun T => C T ω)) ∧
      (∀ T ω, 0 ≤ C T ω) ∧
      ∀ᵐ ω ∂P, ∀ T N t, t ≤ T → ∀ target : ℤ, target ≠ 0 →
      |(target : ℝ)|^(κ-1)*|finiteGapDisplacement (a N).left (a N).right
        (fun i => realGaps (fun j => XN N j t ω) i-realGaps (a N).positions i) target| ≤ C T ω := by
  let f : ℕ × ℤ → Time → Ω → ℝ := fun p => normalizedFiniteGapDisplacement (a p.1) (XN p.1) κ p.2
  have hm (p : ℕ × ℤ) (t : Time) : Measurable (f p t) := by
    rcases p with ⟨N, target⟩
    dsimp only [f, normalizedFiniteGapDisplacement, finiteGapDisplacement, Prod.fst, Prod.snd]
    apply Measurable.const_mul
    apply Finset.measurable_sum
    intro i hi
    have hia := Finset.mem_Ico.mp (Finset.mem_inter.mp hi).2
    have hi0 : i ∈ (a N).labels := Finset.mem_Icc.mpr ⟨hia.1, hia.2.le⟩
    have hi1 : i+1 ∈ (a N).labels := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    exact ((((hXN N).1 (i+1) hi1 t).mono (F.le t) le_rfl).sub
      (((hXN N).1 i hi0 t).mono (F.le t) le_rfl)).sub_const _
  have hc : ∀ᵐ ω ∂P, ∀ p : ℕ × ℤ, Continuous (fun t => f p t ω) := by
    filter_upwards [ae_all_iff.mpr (fun N => (hXN N).2)] with ω hω
    intro p
    rcases p with ⟨N, target⟩
    dsimp only [f, normalizedFiniteGapDisplacement, finiteGapDisplacement, Prod.fst, Prod.snd]
    apply Continuous.const_mul
    apply continuous_finsetSum
    intro i hi
    have hia := Finset.mem_Ico.mp (Finset.mem_inter.mp hi).2
    have hi0 : i ∈ (a N).labels := Finset.mem_Icc.mpr ⟨hia.1, hia.2.le⟩
    have hi1 : i+1 ∈ (a N).labels := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    exact (((hω N).1 (i+1) hi1).sub ((hω N).1 i hi0)).sub continuous_const
  have hfabs (N : ℕ) (target : ℤ) (t : Time) (ω : Ω) : |f (N,target) t ω| =
      |(target : ℝ)|^(κ-1)*|finiteGapDisplacement (a N).left (a N).right
        (fun i => realGaps (fun j => XN N j t ω) i-realGaps (a N).positions i) target| := by
    dsimp only [f, normalizedFiniteGapDisplacement]
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  have hbound (r : ℕ) : ∀ᵐ ω ∂P, ∃ A : ℝ, 0 ≤ A ∧ ∀ p t, t ≤ (r : Time) → |f p t ω| ≤ A := by
    filter_upwards [hb r] with ω hω
    obtain ⟨A, hA, hcap⟩ := hω
    refine ⟨A, hA, ?_⟩
    rintro ⟨N, target⟩ t ht
    by_cases htarget : target = 0
    · simp only [htarget, f, normalizedFiniteGapDisplacement, finiteGapDisplacement, gapBlock,
        min_self, max_self, Finset.Ico_self, Finset.empty_inter, Finset.sum_empty, mul_zero, abs_zero]
      exact hA
    · rw [hfabs]
      exact hcap N t ht target htarget
  obtain ⟨C, hCm, hmono, hC0, hcap⟩ := exists_measurable_increasing_compact_bounds f hm hc hbound
  refine ⟨C, hCm, hmono, hC0, ?_⟩
  filter_upwards [hcap] with ω hω
  intro T N t ht target htarget
  simpa only [hfabs] using hω T (N,target) t ht

end
end InfiniteDyson
