module
public import MatrixBMDrift.AppendixAGlobalGluedEquation

/-! # Strictly nested charts and positive local lifetimes -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators
open LaguerreGeneral.Internal
namespace MatrixBMDrift

def appendixOpenChart (n k : ℕ) : Set (Row n) :=
  {x | (∀ i, 1/((k:ℝ)+1) < x i ∧ x i < (k:ℝ)+1) ∧
    ∀ i j, i < j → 1/((k:ℝ)+1) < x j-x i}

lemma isOpen_appendixOpenChart (n k : ℕ) : IsOpen (appendixOpenChart n k) := by
  have hcoord := isOpen_iInter_of_finite (fun i : Fin n =>
    (isOpen_lt (continuous_const (y := 1/((k:ℝ)+1))) (continuous_apply i : Continuous (fun x : Row n => x i))).inter
      (isOpen_lt (continuous_apply i : Continuous (fun x : Row n => x i)) (continuous_const (y := (k:ℝ)+1))))
  have hgap := isOpen_iInter_of_finite (fun i : Fin n => isOpen_iInter_of_finite (fun j : Fin n =>
    isOpen_iInter_of_finite (fun _h : i < j => isOpen_lt (continuous_const (y := 1/((k:ℝ)+1)))
      ((continuous_apply j : Continuous (fun x : Row n => x j)).sub (continuous_apply i : Continuous (fun x : Row n => x i))))))
  convert hcoord.inter hgap using 1
  ext x
  simp [appendixOpenChart]

lemma appendixOpenChart_subset_compactChart (n k : ℕ) :
    appendixOpenChart n k ⊆ appendixCompactChart n k :=
  fun _ h => ⟨fun i => ⟨(h.1 i).1.le,(h.1 i).2.le⟩,fun i j hij => (h.2 i j hij).le⟩

lemma appendixCompactChart_subset_interior {n k l : ℕ} (hkl : k < l) :
    appendixCompactChart n k ⊆ interior (appendixCompactChart n l) := by
  have he : 1/((l:ℝ)+1) < 1/((k:ℝ)+1) :=
    one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast Nat.add_lt_add_right hkl 1)
  have hu : (k:ℝ)+1 < (l:ℝ)+1 := by exact_mod_cast Nat.add_lt_add_right hkl 1
  have hsub : appendixCompactChart n k ⊆ appendixOpenChart n l :=
    fun _ hx => ⟨fun i => ⟨he.trans_le (hx.1 i).1,(hx.1 i).2.trans_lt hu⟩,
      fun i j hij => he.trans_le (hx.2 i j hij)⟩
  exact hsub.trans (interior_maximal (appendixOpenChart_subset_compactChart n l) (isOpen_appendixOpenChart n l))

lemma appendix_boundedExit_pos {Ω : Type*} (f : Time → Ω → ℝ) (T : Time) (ω : Ω)
    (hf : Continuous (fun t => f t ω)) (hT : 0 < T) (hzero : 0 < f 0 ω) :
    0 < boundedClosedExitTime f T ω := by
  by_contra! hn
  have hq : boundedClosedExitTime f T ω = 0 := le_antisymm hn bot_le
  have ht := boundedClosedExitTime_touch f T ω hf (hq ▸ hT)
  rw [hq] at ht
  exact (not_lt_of_ge ht) hzero

lemma appendixCompactExit_pos {Ω : Type*} {n : ℕ} (K : Set (Row n)) (hKc : Kᶜ.Nonempty)
    (Y : Time → Ω → Row n) (T : Time) (ω : Ω) (hY : Continuous (fun t => Y t ω))
    (hT : 0 < T) (hzero : Y 0 ω ∈ interior K) : 0 < appendixCompactExit K Y T ω := by
  apply appendix_boundedExit_pos _ T ω ((Metric.continuous_infDist_pt _).comp hY) hT
  apply (Metric.infDist_pos_iff_notMem_closure hKc).mp
  simpa only [interior_eq_compl_closure_compl,mem_compl_iff] using hzero

/-- A continuous chart path cannot reach its exit at a point still in the
interior, unless the deterministic cap itself has been reached. -/
lemma appendixCompactExit_lt_of_interior {Ω : Type*} {n : ℕ} (K : Set (Row n))
    (hKc : Kᶜ.Nonempty) (Y : Time → Ω → Row n) (T s : Time) (ω : Ω)
    (hY : Continuous (fun t => Y t ω)) (hs : s ≤ appendixCompactExit K Y T ω)
    (hsT : s < T) (hmem : Y s ω ∈ interior K) : s < appendixCompactExit K Y T ω := by
  by_contra! hn
  have he : appendixCompactExit K Y T ω = s := le_antisymm hn hs
  have ht := boundedClosedExitTime_touch (fun t ω => Metric.infDist (Y t ω) Kᶜ) T ω
    ((Metric.continuous_infDist_pt _).comp hY) (he.trans_lt hsT)
  change Metric.infDist (Y (appendixCompactExit K Y T ω) ω) Kᶜ ≤ 0 at ht
  rw [he] at ht
  have hp : 0 < Metric.infDist (Y s ω) Kᶜ :=
    (Metric.infDist_pos_iff_notMem_closure hKc).mp
      (by simpa only [interior_eq_compl_closure_compl,mem_compl_iff] using hmem)
  exact (not_lt_of_ge ht) hp

lemma appendixCompactExit_notMem_interior {Ω : Type*} {n : ℕ} (K : Set (Row n))
    (hKc : Kᶜ.Nonempty) (Y : Time → Ω → Row n) (T : Time) (ω : Ω)
    (hY : Continuous (fun t => Y t ω)) (hcap : appendixCompactExit K Y T ω < T) :
    Y (appendixCompactExit K Y T ω) ω ∉ interior K := by
  intro hm
  exact (lt_irrefl _) (appendixCompactExit_lt_of_interior K hKc Y T
    (appendixCompactExit K Y T ω) ω hY le_rfl hcap hm)

end MatrixBMDrift
