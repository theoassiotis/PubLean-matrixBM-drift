module

public import InfiniteDyson.DeterminantalMoments
public import InfiniteDyson.ConfigurationAffineLaw
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Tactic.Ring




@[expose] public section
open Filter Set MeasureTheory MeasurableSpace
open scoped BigOperators ENNReal CompactlySupported Topology Classical
namespace InfiniteDyson
noncomputable section

theorem Configuration.tsum_multiplicity_eq_mass (ξ : Configuration) (y : ℝ) :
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

theorem Configuration.tsum_singleton_restrict_eq_mass (ξ : Configuration) {A : Set ℝ}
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

/-- Every copy of a spatial atom has its own natural multiplicity label. -/
abbrev Configuration.LabelledAtoms (ξ : Configuration) :=
  {a : ℝ × ℕ // (a.2 : ℝ≥0∞) < ξ.mass {a.1}}

theorem Configuration.tsum_labelledAtoms (ξ : Configuration) (f : ℝ × ℕ → ℝ≥0∞) :
    (∑' a : ξ.LabelledAtoms, f a.val) =
      ∑' a : ℝ × ℕ, if (a.2 : ℝ≥0∞) < ξ.mass {a.1} then f a else 0 := by
  let U : Set (ℝ × ℕ) := {a | (a.2 : ℝ≥0∞) < ξ.mass {a.1}}
  have he : ξ.LabelledAtoms = U := rfl
  change (∑' a : U, f a.val) = _
  rw [tsum_subtype]
  apply tsum_congr
  intro a
  by_cases ha : (a.2 : ℝ≥0∞) < ξ.mass {a.1} <;> simp [U, ha]

 
theorem Configuration.mass_eq_sum_labelledAtoms (ξ : Configuration) :
    ξ.mass = Measure.sum (fun a : ξ.LabelledAtoms => Measure.dirac a.val.1) := by
  classical
  let : IsLocallyFiniteMeasure ξ.mass := ξ.locallyFinite
  apply Measure.ext_of_Icc
  intro l u hlu
  rw [Measure.sum_apply _ measurableSet_Icc]
  simp only [Measure.dirac_apply' _ measurableSet_Icc, indicator_apply, Pi.one_apply]
  rw [ξ.tsum_labelledAtoms (fun a => if a.1 ∈ Icc l u then 1 else 0), ENNReal.tsum_prod']
  calc
    ξ.mass (Icc l u) = ∑' y : ℝ, if y ∈ Icc l u then ξ.mass {y} else 0 :=
      by
        refine (ξ.tsum_singleton_restrict_eq_mass measurableSet_Icc
          (Metric.isBounded_Icc l u)).symm.trans ?_
        apply tsum_congr
        intro y
        split_ifs <;> rfl
    _ = _ := by
      apply tsum_congr
      intro y
      by_cases hy : y ∈ Icc l u
      · simpa only [hy, ite_true] using (ξ.tsum_multiplicity_eq_mass y).symm
      · simp [hy]

/-- Compact continuous tests integrate by summing over the actual labelled atoms. -/
theorem Configuration.integral_eq_tsum_labelledAtoms (ξ : Configuration) (f : C_c(ℝ, ℝ)) :
    vagueTest f ξ = ∑' a : ξ.LabelledAtoms, f a.val.1 := by
  let : IsLocallyFiniteMeasure ξ.mass := ξ.locallyFinite
  have hf := f.continuous.integrable_of_hasCompactSupport (μ := ξ.mass) f.hasCompactSupport
  unfold vagueTest
  rw [ξ.mass_eq_sum_labelledAtoms] at hf
  conv_lhs => rw [ξ.mass_eq_sum_labelledAtoms]
  calc
    _ = ∑' a : ξ.LabelledAtoms, ∫ x, f x ∂Measure.dirac a.val.1 := integral_sum_measure hf
    _ = _ := tsum_congr fun a => integral_dirac _ _

/-- Only finitely many multiplicity-labelled atoms lie in a bounded Borel window. -/
theorem Configuration.finite_labelledAtoms_in (ξ : Configuration) {A : Set ℝ}
    (hA : MeasurableSet A) (hAb : Bornology.IsBounded A) :
    {a : ξ.LabelledAtoms | a.val.1 ∈ A}.Finite := by
  classical
  let U : Set ξ.LabelledAtoms := {a | a.val.1 ∈ A}
  have hcount : (∑' _a : U, (1 : ℝ≥0∞)) = ξ.mass A := by
    apply (tsum_subtype U (fun _ => (1 : ℝ≥0∞))).trans
    have hm := congrArg (fun μ : Measure ℝ => μ A) ξ.mass_eq_sum_labelledAtoms
    rw [Measure.sum_apply _ hA] at hm
    apply Eq.trans _ hm.symm
    apply tsum_congr
    intro a
    by_cases ha : a.val.1 ∈ A <;> simp [U, ha, Measure.dirac_apply' _ hA]
  apply Set.finite_coe_iff.mp
  rcases finite_or_infinite U with h | h
  · exact h
  · let := h
    have hinf : (∑' _a : U, (1 : ℝ≥0∞)) = ⊤ := by simp [ENNReal.tsum_one]
    obtain ⟨n, hn⟩ := ξ.naturalMass A hA hAb
    exact False.elim ((ENNReal.natCast_ne_top n) (hn.symm.trans (hcount.symm.trans hinf)))

theorem Configuration.finiteSupport_labelledAtom_test (ξ : Configuration) (f : C_c(ℝ, ℝ)) :
    Function.HasFiniteSupport (fun a : ξ.LabelledAtoms => f a.val.1) := by
  apply (ξ.finite_labelledAtoms_in f.hasCompactSupport.isCompact.measurableSet
    f.hasCompactSupport.isCompact.isBounded).subset
  intro a ha
  exact subset_tsupport f ha

/-- Actual mixed-time atoms, with a separate label for every repeated copy. -/
abbrev JointLabelledAtoms {J : Finset ℝ} (x : J → Configuration) :=
  Σ t : J, (x t).LabelledAtoms

/-- A compact test has one continuous compactly supported slice at each observation time. -/
def jointAtomTest {J : Finset ℝ} (f : J → C_c(ℝ, ℝ)) {x : J → Configuration}
    (a : JointLabelledAtoms x) : ℝ := f a.1 a.2.val.1

 
def jointVagueTest {J : Finset ℝ} (f : J → C_c(ℝ, ℝ)) (x : J → Configuration) : ℝ :=
  ∑ t : J, vagueTest (f t) (x t)

theorem jointAtomTest_hasFiniteSupport {J : Finset ℝ} (f : J → C_c(ℝ, ℝ))
    (x : J → Configuration) : Function.HasFiniteSupport (jointAtomTest f (x := x)) := by
  have hfin := (Set.finite_univ : (univ : Set J).Finite).sigma
    (fun t ht => (x t).finiteSupport_labelledAtom_test (f t))
  apply hfin.subset
  intro a ha
  exact ⟨mem_univ _, ha⟩

theorem jointVagueTest_eq_tsum_atoms {J : Finset ℝ} (f : J → C_c(ℝ, ℝ))
    (x : J → Configuration) : jointVagueTest f x = ∑' a : JointLabelledAtoms x, jointAtomTest f a := by
  have hs : Summable (jointAtomTest f (x := x)) :=
    summable_of_hasFiniteSupport (jointAtomTest_hasFiniteSupport f x)
  rw [hs.tsum_sigma, tsum_fintype]
  unfold jointVagueTest
  apply Finset.sum_congr rfl
  intro t ht
  exact (x t).integral_eq_tsum_labelledAtoms (f t)

theorem continuous_jointVagueTest {J : Finset ℝ} (f : J → C_c(ℝ, ℝ)) :
    Continuous (jointVagueTest f : (J → Configuration) → ℝ) := by
  exact continuous_finsetSum _ fun t ht =>
    (continuous_vagueTest (f t)).comp (continuous_apply t)

 
def spaceTimeAtomsEquivJoint (J : Finset ℝ) (x : ℝ → Configuration) :
    SpaceTimeAtoms J x ≃ JointLabelledAtoms (fun t : J => x t) where
  toFun a := ⟨a.val.1.1, ⟨(a.val.1.2, a.val.2), a.property⟩⟩
  invFun a := ⟨((a.1, a.2.val.1), a.2.val.2), a.2.property⟩
  left_inv a := by cases a; rfl
  right_inv a := by cases a; rfl

/-- Product test summed over injective labelled choices. -/
def labelledFactorialSum {α : Type*} {n : ℕ} (f : Fin n → α → ℝ) : ℝ :=
  ∑' e : Fin n ↪ α, ∏ i : Fin n, f i (e i)

/-- Merge a new test into one existing factor, exactly accounting for a diagonal collision. -/
def mergeLabelTests {α : Type*} {n : ℕ} (g : α → ℝ) (f : Fin n → α → ℝ)
    (j : Fin n) (i : Fin n) (a : α) : ℝ :=
  (if i = j then g a else 1) * f i a

theorem prod_mergeLabelTests {α : Type*} {n : ℕ} (g : α → ℝ) (f : Fin n → α → ℝ)
    (j : Fin n) (e : Fin n ↪ α) :
    (∏ i, mergeLabelTests g f j i (e i)) = g (e j) * ∏ i, f i (e i) := by
  simp only [mergeLabelTests, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true]

/-- Exact all-order factorial recursion on a finite labelled set. -/
theorem finite_labelledFactorial_recursion {α : Type*} [Fintype α] {n : ℕ}
    (g : α → ℝ) (f : Fin n → α → ℝ) :
    (∑ e : Fin (n + 1) ↪ α, g (e 0) * ∏ i : Fin n, f i (e i.succ)) =
      (∑ a, g a) * (∑ e : Fin n ↪ α, ∏ i, f i (e i)) -
        ∑ j : Fin n, ∑ e : Fin n ↪ α, ∏ i, mergeLabelTests g f j i (e i) := by
  classical
  have hcomp (e : Fin n ↪ α) :
      (∑ a : {a // a ∉ range e}, g a) = (∑ a : α, g a) - ∑ i : Fin n, g (e i) := by
    let : Fintype (range e) := Subtype.fintype (fun a : α => a ∈ range e)
    have hs : (∑ a : range e, g a) + (∑ a : {a // a ∉ range e}, g a) = ∑ a : α, g a :=
      Fintype.sum_subtype_add_sum_subtype (fun a : α => a ∈ range e) g
    have hr : (∑ a : range e, g a) = ∑ i : Fin n, g (e i) :=
      ((Equiv.ofInjective e e.injective).sum_comp (fun a : range e => g a)).symm
    rw [hr] at hs
    linarith
  calc
    _ = ∑ p : Σ e : Fin n ↪ α, {a // a ∉ range e},
        g p.2.val * ∏ i, f i (p.1 i) := by
      apply Fintype.sum_equiv (Equiv.embeddingFinSucc n α)
      intro e
      rfl
    _ = ∑ e : Fin n ↪ α, (∑ a : {a // a ∉ range e}, g a) * ∏ i, f i (e i) := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro e he
      change (∑ a : {a // a ∉ range e}, g a * ∏ i, f i (e i)) = _
      exact (Finset.sum_mul _ _ _).symm
    _ = ∑ e : Fin n ↪ α, ((∑ a : α, g a) - ∑ j : Fin n, g (e j)) * ∏ i, f i (e i) := by
      simp_rw [hcomp]
    _ = _ := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_mul, prod_mergeLabelTests]
      rw [Finset.sum_comm]

/-- Compactly supported factorial sums reduce exactly to the finite set of
active labels; this is a theorem, not a representation assumption. -/
theorem labelledFactorialSum_eq_sum_on_support {α : Type*} {n : ℕ}
    (f : Fin n → α → ℝ) (U : Set α) (hU : U.Finite)
    (hzero : ∀ i a, a ∉ U → f i a = 0) :
    labelledFactorialSum f =
      let _ := hU.fintype
      ∑ e : Fin n ↪ U, ∏ i, f i (e i).val := by
  classical
  let : Fintype U := hU.fintype
  let V : Set (Fin n ↪ α) := {e | ∀ i, e i ∈ U}
  have hprod (e : Fin n ↪ α) (he : e ∉ V) : (∏ i, f i (e i)) = 0 := by
    have hnot : ¬ ∀ i, e i ∈ U := he
    push Not at hnot
    obtain ⟨i, hi⟩ := hnot
    exact Finset.prod_eq_zero (Finset.mem_univ i) (hzero i (e i) hi)
  have hs : (∑' e : V, ∏ i, f i (e.val i)) = labelledFactorialSum f := by
    apply (tsum_subtype V (fun e : Fin n ↪ α => ∏ i, f i (e i))).trans
    unfold labelledFactorialSum
    apply tsum_congr
    intro e
    by_cases he : e ∈ V
    · exact indicator_of_mem he _
    · rw [indicator_of_notMem he, hprod e he]
  rw [← hs]
  have heq : (∑' e : V, ∏ i, f i (e.val i)) =
      ∑' e : Fin n ↪ U, ∏ i, f i (e i).val :=
    (Equiv.codRestrict (Fin n) U).tsum_eq (fun e => ∏ i, f i (e i).val)
  exact heq.trans (tsum_fintype _)

/-- A first-order sum restricts to any finite set containing its support. -/
theorem tsum_eq_sum_on_support {α : Type*} (g : α → ℝ) (U : Set α) (hU : U.Finite)
    (hzero : ∀ a, a ∉ U → g a = 0) :
    (∑' a, g a) = let _ := hU.fintype; ∑ a : U, g a.val := by
  classical
  let : Fintype U := hU.fintype
  have hs : (∑' a : U, g a.val) = ∑' a : α, g a := by
    rw [tsum_subtype]
    apply tsum_congr
    intro a
    by_cases ha : a ∈ U
    · exact indicator_of_mem ha _
    · rw [indicator_of_notMem ha, hzero a ha]
  exact hs.symm.trans (tsum_fintype _)

/-- General compact-support factorial recursion over an arbitrary labelled atom type. -/
theorem labelledFactorialSum_recursion {α : Type*} {n : ℕ}
    (g : α → ℝ) (f : Fin n → α → ℝ)
    (hg : Function.HasFiniteSupport g) (hf : ∀ i, Function.HasFiniteSupport (f i)) :
    labelledFactorialSum (Fin.cons g f) = (∑' a, g a) * labelledFactorialSum f -
      ∑ j : Fin n, labelledFactorialSum (mergeLabelTests g f j) := by
  classical
  let U : Set α := Function.support g ∪ ⋃ i : Fin n, Function.support (f i)
  have hU : U.Finite := hg.union (Set.finite_iUnion fun i => hf i)
  have hg0 : ∀ a, a ∉ U → g a = 0 := by
    intro a ha
    by_contra h
    exact ha (Or.inl h)
  have hf0 : ∀ i a, a ∉ U → f i a = 0 := by
    intro i a ha
    by_contra h
    exact ha (Or.inr (mem_iUnion.mpr ⟨i, h⟩))
  have hc0 : ∀ i a, a ∉ U → (Fin.cons g f : Fin (n + 1) → α → ℝ) i a = 0 := by
    intro i
    refine Fin.cases (hg0) (fun j => hf0 j) i
  have hm0 (j : Fin n) : ∀ i a, a ∉ U → mergeLabelTests g f j i a = 0 := by
    intro i a ha
    simp only [mergeLabelTests, hf0 i a ha, mul_zero]
  rw [labelledFactorialSum_eq_sum_on_support _ U hU hc0,
    tsum_eq_sum_on_support _ U hU hg0,
    labelledFactorialSum_eq_sum_on_support _ U hU hf0]
  simp_rw [labelledFactorialSum_eq_sum_on_support _ U hU (hm0 _)]
  let : Fintype U := hU.fintype
  simpa only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, mergeLabelTests] using
    finite_labelledFactorial_recursion (fun a : U => g a.val) (fun i (a : U) => f i a.val)

/-- The actual factorial product test: sum over injective labelled atom choices. -/
def factorialCompactTest {J : Finset ℝ} {n : ℕ}
    (f : Fin n → J → C_c(ℝ, ℝ)) (x : J → Configuration) : ℝ :=
  labelledFactorialSum (fun i => jointAtomTest (f i) (x := x))

def mergeCompactTests {J : Finset ℝ} {n : ℕ} (g : J → C_c(ℝ, ℝ))
    (f : Fin n → J → C_c(ℝ, ℝ)) (j i : Fin n) (t : J) : C_c(ℝ, ℝ) :=
  if i = j then g t * f i t else f i t

/-- Exact factorial recursion with merged products, valid with all multiplicities. -/
theorem factorialCompactTest_recursion {J : Finset ℝ} {n : ℕ}
    (g : J → C_c(ℝ, ℝ)) (f : Fin n → J → C_c(ℝ, ℝ)) (x : J → Configuration) :
    factorialCompactTest (Fin.cons g f) x = jointVagueTest g x * factorialCompactTest f x -
      ∑ j : Fin n, factorialCompactTest (mergeCompactTests g f j) x := by
  have hc : (fun i => jointAtomTest ((Fin.cons g f : Fin (n + 1) → J → C_c(ℝ, ℝ)) i) (x := x)) =
      Fin.cons (jointAtomTest g (x := x)) (fun i => jointAtomTest (f i) (x := x)) := by
    funext i
    exact Fin.cases rfl (fun j => rfl) i
  have hm (j : Fin n) : (fun i => jointAtomTest (mergeCompactTests g f j i) (x := x)) =
      mergeLabelTests (jointAtomTest g (x := x)) (fun i => jointAtomTest (f i) (x := x)) j := by
    funext i a
    by_cases hi : i = j
    · simp [mergeCompactTests, mergeLabelTests, jointAtomTest, hi]
    · simp [mergeCompactTests, mergeLabelTests, jointAtomTest, hi]
  unfold factorialCompactTest
  rw [hc, labelledFactorialSum_recursion _ _ (jointAtomTest_hasFiniteSupport g x)
    (fun i => jointAtomTest_hasFiniteSupport (f i) x), ← jointVagueTest_eq_tsum_atoms]
  simp_rw [hm]

theorem factorialCompactTest_zero {J : Finset ℝ}
    (f : Fin 0 → J → C_c(ℝ, ℝ)) (x : J → Configuration) : factorialCompactTest f x = 1 := by
  simp [factorialCompactTest, labelledFactorialSum]

/-- All compact factorial product tests are continuous for the exact vague
product topology, because the diagonal corrections are merged compact tests. -/
theorem continuous_factorialCompactTest {J : Finset ℝ} {n : ℕ}
    (f : Fin n → J → C_c(ℝ, ℝ)) :
    Continuous (factorialCompactTest f : (J → Configuration) → ℝ) := by
  induction n with
  | zero =>
    have he : factorialCompactTest f = fun _ : J → Configuration => (1 : ℝ) :=
      funext (factorialCompactTest_zero f)
    rw [he]
    exact continuous_const
  | succ n ih =>
    let g := f 0
    let tail : Fin n → J → C_c(ℝ, ℝ) := fun i => f i.succ
    have hcons : Fin.cons g tail = f := by
      funext i
      exact Fin.cases rfl (fun j => rfl) i
    have heq (x : J → Configuration) : factorialCompactTest f x =
        jointVagueTest g x * factorialCompactTest tail x -
          ∑ j : Fin n, factorialCompactTest (mergeCompactTests g tail j) x := by
      rw [← hcons]
      exact factorialCompactTest_recursion g tail x
    have hc := ((continuous_jointVagueTest g).mul (ih tail)).sub
      (continuous_finsetSum Finset.univ (fun j hj => ih (mergeCompactTests g tail j)))
    exact hc.congr fun x => (heq x).symm

 
theorem factorialCompactTest_eq_spaceTimeAtom_sum (J : Finset ℝ) (x : ℝ → Configuration)
    {n : ℕ} (f : Fin n → J → C_c(ℝ, ℝ)) :
    factorialCompactTest f (fun t : J => x t) =
      ∑' e : Fin n ↪ SpaceTimeAtoms J x,
        ∏ i : Fin n, f i (e i).val.1.1 (e i).val.1.2 := by
  let E := (Equiv.refl (Fin n)).embeddingCongr (spaceTimeAtomsEquivJoint J x)
  have he := E.tsum_eq (fun e : Fin n ↪ JointLabelledAtoms (fun t : J => x t) =>
    ∏ i : Fin n, jointAtomTest (f i) (e i))
  exact he.symm



def factorialCountingMeasure (J : Finset ℝ) (x : ℝ → Configuration) (n : ℕ) :
    Measure (Fin n → J × ℝ) :=
  Measure.sum (fun e : Fin n ↪ SpaceTimeAtoms J x =>
    Measure.dirac (fun i => (e i).val.1))

theorem factorialCountingMeasure_apply (J : Finset ℝ) (x : ℝ → Configuration) (n : ℕ)
    {A : Set (Fin n → J × ℝ)} (hA : MeasurableSet A) :
    factorialCountingMeasure J x n A = factorialCount J x n A := by
  rw [factorialCountingMeasure, Measure.sum_apply _ hA]
  unfold factorialCount
  apply tsum_congr
  intro e
  simp only [Measure.dirac_apply' _ hA, indicator_apply, Pi.one_apply]



theorem Determinantal.expected_factorialCountingMeasure_integral
    {S : Set ℝ} {P : ConfigurationLaw} {K : CorrelationKernel} (h : Determinantal S P K)
    (J : Finset ℝ) (hJ : ↑J ⊆ S) (n : ℕ)
    (H : (Fin n → J × ℝ) → ℝ≥0∞) (hH : Measurable H) :
    AEMeasurable (fun x => ∫⁻ u, H u ∂factorialCountingMeasure J x n) P ∧
      (∫⁻ x, ∫⁻ u, H u ∂factorialCountingMeasure J x n ∂P) =
        ∫⁻ u, H u * ENNReal.ofReal (correlationDet K J n u).re ∂spaceTimeReference J n := by
  let ρ := fun u => ENNReal.ofReal (correlationDet K J n u).re
  have hρ : Measurable ρ :=
    (Complex.continuous_re.measurable.comp
      (measurable_correlationDet (fun s hs t ht => (h.2.1 s hs t ht).1) hJ n)).ennreal_ofReal
  refine Measurable.ennreal_induction ?_ ?_ ?_ hH
  · intro c A hA
    have he (x : ℝ → Configuration) :
        (∫⁻ u, A.indicator (fun _ => c) u ∂factorialCountingMeasure J x n) =
          c * factorialCount J x n A := by
      rw [lintegral_indicator hA, lintegral_const]
      simp only [Measure.restrict_apply MeasurableSet.univ, univ_inter,
        factorialCountingMeasure_apply J x n hA]
    obtain ⟨hmeas, hmean⟩ := (h.2.2 J hJ n).2 A hA
    refine ⟨?_, ?_⟩
    · simp_rw [he]
      exact aemeasurable_const.mul hmeas
    · simp_rw [he]
      rw [lintegral_const_mul'' c hmeas, hmean]
      have hfun : (fun u => A.indicator (fun _ => c) u * ρ u) =
          A.indicator (fun u => c * ρ u) := by
        funext u
        by_cases hu : u ∈ A <;> simp [hu]
      change c * (∫⁻ u in A, ρ u ∂spaceTimeReference J n) =
        ∫⁻ u, A.indicator (fun _ => c) u * ρ u ∂spaceTimeReference J n
      rw [hfun, lintegral_indicator hA, lintegral_const_mul c hρ]
  · intro f g hdisj hf hg ihf ihg
    have he (x : ℝ → Configuration) :
        (∫⁻ u, (f + g) u ∂factorialCountingMeasure J x n) =
          (∫⁻ u, f u ∂factorialCountingMeasure J x n) +
            ∫⁻ u, g u ∂factorialCountingMeasure J x n := lintegral_add_left hf g
    refine ⟨?_, ?_⟩
    · simp_rw [he]
      exact ihf.1.add ihg.1
    · simp_rw [he]
      rw [lintegral_add_left' ihf.1, ihf.2, ihg.2]
      simp only [Pi.add_apply, add_mul]
      exact (lintegral_add_left (hf.mul hρ) _).symm
  · intro f hf hmono ih
    have he (x : ℝ → Configuration) :
        (∫⁻ u, (⨆ k, f k u) ∂factorialCountingMeasure J x n) =
          ⨆ k, ∫⁻ u, f k u ∂factorialCountingMeasure J x n := lintegral_iSup hf hmono
    refine ⟨?_, ?_⟩
    · simp_rw [he]
      exact AEMeasurable.iSup (fun k => (ih k).1)
    · simp_rw [he]
      rw [lintegral_iSup' (fun k => (ih k).1)
        (Eventually.of_forall fun x i j hij => lintegral_mono (hmono hij))]
      simp_rw [(fun k => (ih k).2), ENNReal.iSup_mul]
      exact (lintegral_iSup (fun k => (hf k).mul hρ)
        (fun i j hij u => mul_le_mul' (hmono hij u) le_rfl)).symm

/-- Products over injective labelled tuples have finite support whenever their
individual factors do. -/
theorem finiteSupport_labelledFactorialProduct {α : Type*} {n : ℕ}
    (f : Fin n → α → ℝ) (hf : ∀ i, Function.HasFiniteSupport (f i)) :
    Function.HasFiniteSupport (fun e : Fin n ↪ α => ∏ i, f i (e i)) := by
  classical
  let U : Set α := ⋃ i : Fin n, Function.support (f i)
  have hU : U.Finite := Set.finite_iUnion fun i => hf i
  let : Fintype U := hU.fintype
  let V : Set (Fin n ↪ α) := {e | ∀ i, e i ∈ U}
  have hV : V.Finite := by
    apply Set.finite_coe_iff.mp
    exact Finite.of_injective (Equiv.codRestrict (Fin n) U)
      (Equiv.codRestrict (Fin n) U).injective
  apply hV.subset
  intro e he i
  exact mem_iUnion.mpr ⟨i, (Finset.prod_ne_zero_iff.mp he) i (Finset.mem_univ i)⟩

/-- The nonnegative product test on the actual tuple-coordinate space. -/
def tupleCompactProduct {J : Finset ℝ} {n : ℕ} (f : Fin n → J → C_c(ℝ, ℝ))
    (u : Fin n → J × ℝ) : ℝ≥0∞ :=
  ∏ i, ENNReal.ofReal (f i (u i).1 (u i).2)

theorem measurable_tupleCompactProduct {J : Finset ℝ} {n : ℕ}
    (f : Fin n → J → C_c(ℝ, ℝ)) : Measurable (tupleCompactProduct f) := by
  apply Finset.measurable_prod
  intro i hi
  have hm : Measurable (fun p : J × ℝ => f i p.1 p.2) :=
    measurable_from_prod_countable_right fun t => (f i t).continuous.measurable
  exact (hm.comp (measurable_pi_apply i)).ennreal_ofReal

/-- The actual factorial counting-measure integral is exactly the factorial
compact test; no atomic representation is assumed. -/
theorem factorialCountingMeasure_integral_tupleCompactProduct
    (J : Finset ℝ) (x : ℝ → Configuration) {n : ℕ} (f : Fin n → J → C_c(ℝ, ℝ))
    (hf : ∀ i t y, 0 ≤ f i t y) :
    (∫⁻ u, tupleCompactProduct f u ∂factorialCountingMeasure J x n) =
      ENNReal.ofReal (factorialCompactTest f (fun t : J => x t)) := by
  let E := spaceTimeAtomsEquivJoint J x
  have hFi (i : Fin n) : Function.HasFiniteSupport
      (fun a : SpaceTimeAtoms J x => f i a.val.1.1 a.val.1.2) := by
    exact Set.Finite.preimage E.injective.injOn
      (jointAtomTest_hasFiniteSupport (f i) (fun t : J => x t))
  have hF := finiteSupport_labelledFactorialProduct _ hFi
  have hs : Summable (fun e : Fin n ↪ SpaceTimeAtoms J x =>
      ∏ i, f i (e i).val.1.1 (e i).val.1.2) := summable_of_hasFiniteSupport hF
  rw [factorialCompactTest_eq_spaceTimeAtom_sum J x,
    ENNReal.ofReal_tsum_of_nonneg (fun e => Finset.prod_nonneg (fun i hi => hf i _ _)) hs]
  simp only [factorialCountingMeasure, lintegral_sum_measure, lintegral_dirac, tupleCompactProduct]
  apply tsum_congr
  intro e
  exact (ENNReal.ofReal_prod_of_nonneg (fun i hi => hf i _ _)).symm



theorem Determinantal.expected_factorialCompactTest
    {S : Set ℝ} {P : ConfigurationLaw} {K : CorrelationKernel} (h : Determinantal S P K)
    (J : Finset ℝ) (hJ : ↑J ⊆ S) {n : ℕ} (f : Fin n → J → C_c(ℝ, ℝ))
    (hf : ∀ i t y, 0 ≤ f i t y) :
    (∫⁻ x, ENNReal.ofReal (factorialCompactTest f (fun t : J => x t)) ∂P) =
      ∫⁻ u, tupleCompactProduct f u * ENNReal.ofReal (correlationDet K J n u).re
        ∂spaceTimeReference J n := by
  have hmean := (h.expected_factorialCountingMeasure_integral J hJ n
    (tupleCompactProduct f) (measurable_tupleCompactProduct f)).2
  simpa only [factorialCountingMeasure_integral_tupleCompactProduct J _ f hf] using hmean

 
theorem Configuration.card_labelledAtoms_in (ξ : Configuration) {A : Set ℝ}
    (hA : MeasurableSet A) (hAb : Bornology.IsBounded A) :
    let _ := (ξ.finite_labelledAtoms_in hA hAb).fintype
    Fintype.card ({a : ξ.LabelledAtoms | a.val.1 ∈ A} : Set ξ.LabelledAtoms) = ξ.count A := by
  classical
  let U : Set ξ.LabelledAtoms := {a | a.val.1 ∈ A}
  let : Fintype U := (ξ.finite_labelledAtoms_in hA hAb).fintype
  have hcount : (∑' _a : U, (1 : ℝ≥0∞)) = ξ.mass A := by
    apply (tsum_subtype U (fun _ => (1 : ℝ≥0∞))).trans
    have hm := congrArg (fun μ : Measure ℝ => μ A) ξ.mass_eq_sum_labelledAtoms
    rw [Measure.sum_apply _ hA] at hm
    apply Eq.trans _ hm.symm
    apply tsum_congr
    intro a
    by_cases ha : a.val.1 ∈ A <;> simp [U, ha, Measure.dirac_apply' _ hA]
  rw [ξ.measure_eq_count hA hAb] at hcount
  simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hcount
  exact_mod_cast hcount

/-- The active mixed-time label window. -/
def jointLabelWindow {J : Finset ℝ} (W : J → Set ℝ) (x : J → Configuration) :
    Set (JointLabelledAtoms x) := {a | a.2.val.1 ∈ W a.1}

theorem finite_jointLabelWindow {J : Finset ℝ} (W : J → Set ℝ)
    (hW : ∀ t, MeasurableSet (W t)) (hWb : ∀ t, Bornology.IsBounded (W t))
    (x : J → Configuration) : (jointLabelWindow W x).Finite := by
  have hfin := (Set.finite_univ : (univ : Set J).Finite).sigma
    (fun t ht => (x t).finite_labelledAtoms_in (hW t) (hWb t))
  exact hfin.subset fun a ha => ⟨mem_univ _, ha⟩

theorem card_jointLabelWindow {J : Finset ℝ} (W : J → Set ℝ)
    (hW : ∀ t, MeasurableSet (W t)) (hWb : ∀ t, Bornology.IsBounded (W t))
    (x : J → Configuration) :
    let _ := (finite_jointLabelWindow W hW hWb x).fintype
    Fintype.card (jointLabelWindow W x) = finiteWindowCount W x := by
  classical
  let U := jointLabelWindow W x
  let : Fintype U := (finite_jointLabelWindow W hW hWb x).fintype
  let V (t : J) := {a : (x t).LabelledAtoms // a.val.1 ∈ W t}
  let (t : J) : Fintype (V t) := ((x t).finite_labelledAtoms_in (hW t) (hWb t)).fintype
  let E : U ≃ Σ t : J, V t :=
    { toFun := fun a => ⟨a.val.1, ⟨a.val.2, a.property⟩⟩
      invFun := fun a => ⟨⟨a.1, a.2.val⟩, a.2.property⟩
      left_inv := fun a => by cases a; rfl
      right_inv := fun a => by cases a; rfl }
  calc
    Fintype.card U = Fintype.card (Σ t : J, V t) := Fintype.card_congr E
    _ = ∑ t : J, (x t).count (W t) := by
      rw [Fintype.card_sigma]
      apply Finset.sum_congr rfl
      intro t ht
      exact (x t).card_labelledAtoms_in (hW t) (hWb t)
    _ = finiteWindowCount W x := rfl

/-- The actual factorial compact test has the local count polynomial bound
needed for uniform integrability in the determinantal weak-limit passage. -/
theorem abs_factorialCompactTest_le_windowCount_pow {J : Finset ℝ} {n : ℕ}
    (f : Fin n → J → C_c(ℝ, ℝ)) (W : J → Set ℝ)
    (hW : ∀ t, MeasurableSet (W t)) (hWb : ∀ t, Bornology.IsBounded (W t))
    (C : ℝ) (hC : 0 ≤ C)
    (hsupport : ∀ i t y, y ∉ W t → f i t y = 0)
    (hbound : ∀ i t y, y ∈ W t → |f i t y| ≤ C) (x : J → Configuration) :
    |factorialCompactTest f x| ≤ C ^ n * (finiteWindowCount W x : ℝ) ^ n := by
  classical
  let U := jointLabelWindow W x
  have hU : U.Finite := finite_jointLabelWindow W hW hWb x
  let : Fintype U := hU.fintype
  have hzero : ∀ i a, a ∉ U → jointAtomTest (f i) a = 0 := by
    intro i a ha
    exact hsupport i a.1 a.2.val.1 ha
  rw [factorialCompactTest, labelledFactorialSum_eq_sum_on_support _ U hU hzero]
  have hcard : Fintype.card U = finiteWindowCount W x := card_jointLabelWindow W hW hWb x
  calc
    _ ≤ ∑ e : Fin n ↪ U, |∏ i, jointAtomTest (f i) (e i).val| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _e : Fin n ↪ U, C ^ n := by
      apply Finset.sum_le_sum
      intro e he
      rw [Finset.abs_prod]
      calc
        _ ≤ ∏ _i : Fin n, C := Finset.prod_le_prod₀ (fun i hi => abs_nonneg _)
          (fun i hi => hbound i (e i).val.1 (e i).val.2.val.1 (e i).property)
        _ = C ^ n := by simp
    _ = ((Fintype.card U).descFactorial n : ℝ) * C ^ n := by
      simp [Fintype.card_embedding_eq]
    _ ≤ (Fintype.card U : ℝ) ^ n * C ^ n := by
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hC _)
      exact_mod_cast Nat.descFactorial_le_pow (Fintype.card U) n
    _ = _ := by rw [hcard]; ring

def factorialTaperRadius (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem factorialTaperRadius_pos (n : ℕ) : 0 < factorialTaperRadius n := by
  unfold factorialTaperRadius
  positivity

theorem factorialTaperRadius_le_one (n : ℕ) : factorialTaperRadius n ≤ 1 := by
  unfold factorialTaperRadius
  exact (div_le_one (by positivity)).mpr (by have := Nat.cast_nonneg (α := ℝ) n; linarith)

def factorialIntervalTaper (a b : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (thickenedIndicator (factorialTaperRadius_pos n) (Icc a b) x : ℝ)

theorem continuous_factorialIntervalTaper (a b : ℝ) (n : ℕ) :
    Continuous (factorialIntervalTaper a b n) :=
  NNReal.continuous_coe.comp (thickenedIndicator (factorialTaperRadius_pos n) (Icc a b)).continuous

theorem factorialIntervalTaper_zero (a b : ℝ) (n : ℕ) {x : ℝ}
    (hx : x ∉ Metric.cthickening 1 (Icc a b)) : factorialIntervalTaper a b n x = 0 := by
  have hx' : x ∉ Metric.thickening (factorialTaperRadius n) (Icc a b) :=
    fun h => hx (Metric.thickening_subset_cthickening_of_le (factorialTaperRadius_le_one n) (Icc a b) h)
  simp [factorialIntervalTaper, thickenedIndicator_zero (factorialTaperRadius_pos n) _ hx']

theorem compactSupport_factorialIntervalTaper (a b : ℝ) (n : ℕ) :
    HasCompactSupport (factorialIntervalTaper a b n) := by
  apply HasCompactSupport.of_support_subset_isCompact
    ((isCompact_Icc : IsCompact (Icc a b)).cthickening (r := 1))
  intro x hx
  by_contra h
  exact hx (factorialIntervalTaper_zero a b n h)

theorem tendsto_factorialIntervalTaper (a b x : ℝ) :
    Tendsto (fun n => factorialIntervalTaper a b n x) atTop
      (𝓝 ((Icc a b).indicator (fun _ => (1 : ℝ)) x)) := by
  have h := tendsto_pi_nhds.mp
    (thickenedIndicator_tendsto_indicator_closure factorialTaperRadius_pos
      (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0)) (Icc a b)) x
  have hc := NNReal.continuous_coe.continuousAt.tendsto.comp h
  simpa [factorialIntervalTaper, Function.comp_def, IsClosed.closure_eq isClosed_Icc,
    NNReal.coe_indicator] using hc


def factorialIntervalCompactTest (a b : ℝ) (k : ℕ) : C_c(ℝ, ℝ) :=
  ⟨⟨factorialIntervalTaper a b k, continuous_factorialIntervalTaper a b k⟩,
    compactSupport_factorialIntervalTaper a b k⟩

def factorialRectangleTests {J : Finset ℝ} {n : ℕ} (B : Fin n → Set J)
    (a b : Fin n → ℝ) (k : ℕ) (i : Fin n) (t : J) : C_c(ℝ, ℝ) :=
  if t ∈ B i then factorialIntervalCompactTest (a i) (b i) k else 0

def factorialClosedRectangle {J : Finset ℝ} {n : ℕ} (B : Fin n → Set J)
    (a b : Fin n → ℝ) : Set (Fin n → J × ℝ) :=
  univ.pi (fun i => B i ×ˢ Icc (a i) (b i))

theorem measurableSet_factorialClosedRectangle {J : Finset ℝ} {n : ℕ}
    (B : Fin n → Set J) (a b : Fin n → ℝ) :
    MeasurableSet (factorialClosedRectangle B a b) :=
  MeasurableSet.univ_pi fun i => (Set.to_countable (B i)).measurableSet.prod measurableSet_Icc

theorem factorialRectangleTests_nonneg {J : Finset ℝ} {n : ℕ} (B : Fin n → Set J)
    (a b : Fin n → ℝ) (k : ℕ) : ∀ i t y, 0 ≤ factorialRectangleTests B a b k i t y := by
  intro i t y
  unfold factorialRectangleTests
  split_ifs
  · exact NNReal.coe_nonneg _
  · simp

/-- Closed bounded mixed-time rectangles are limits of actual nonnegative
compact tensor tests, for every measure finite on compact sets. -/
theorem tendsto_integral_factorialRectangleTests {J : Finset ℝ} {n : ℕ}
    (μ : Measure (Fin n → J × ℝ)) [IsFiniteMeasureOnCompacts μ]
    (B : Fin n → Set J) (a b : Fin n → ℝ) :
    Tendsto (fun k => ∫ u, ∏ i, factorialRectangleTests B a b k i (u i).1 (u i).2 ∂μ)
      atTop (𝓝 ((μ (factorialClosedRectangle B a b)).toReal)) := by
  classical
  let D := factorialClosedRectangle B a b
  let A (i : Fin n) := (univ : Set J) ×ˢ Metric.cthickening 1 (Icc (a i) (b i))
  let K := univ.pi A
  have hK : IsCompact K := isCompact_univ_pi fun i =>
    isCompact_univ.prod (isCompact_Icc.cthickening (r := 1))
  have hD : MeasurableSet D := measurableSet_factorialClosedRectangle B a b
  have hbound : Integrable (K.indicator (fun _ => (1 : ℝ))) μ := by
    exact IntegrableOn.integrable_indicator
      (integrableOn_const hK.measure_ne_top) hK.measurableSet
  have hmeas (k : ℕ) : Measurable (fun u : Fin n → J × ℝ =>
      ∏ i, factorialRectangleTests B a b k i (u i).1 (u i).2) := by
    apply Finset.measurable_prod
    intro i hi
    have hm : Measurable (fun p : J × ℝ => factorialRectangleTests B a b k i p.1 p.2) :=
      measurable_from_prod_countable_right fun t =>
        (factorialRectangleTests B a b k i t).continuous.measurable
    exact hm.comp (measurable_pi_apply i)
  have hlim (u : Fin n → J × ℝ) : Tendsto
      (fun k => ∏ i, factorialRectangleTests B a b k i (u i).1 (u i).2)
      atTop (𝓝 (D.indicator (fun _ => (1 : ℝ)) u)) := by
    have hi (i : Fin n) : Tendsto
        (fun k => factorialRectangleTests B a b k i (u i).1 (u i).2) atTop
        (𝓝 (((B i ×ˢ Icc (a i) (b i)).indicator (fun _ => (1 : ℝ))) (u i))) := by
      by_cases ht : (u i).1 ∈ B i
      · simpa [factorialRectangleTests, ht, factorialIntervalCompactTest,
          mem_prod, indicator_apply] using tendsto_factorialIntervalTaper (a i) (b i) (u i).2
      · simp [factorialRectangleTests, ht]
    have hp := tendsto_finsetProd Finset.univ (fun i hi' => hi i)
    have he : (∏ i, ((B i ×ˢ Icc (a i) (b i)).indicator (fun _ => (1 : ℝ))) (u i)) =
        D.indicator (fun _ => (1 : ℝ)) u := by
      by_cases hu : u ∈ D
      · have hu' : ∀ i, u i ∈ B i ×ˢ Icc (a i) (b i) := fun i => hu i (mem_univ i)
        simp [indicator_of_mem hu, hu']
      · have hu' : ∃ i, u i ∉ B i ×ˢ Icc (a i) (b i) := by
          simpa only [D, factorialClosedRectangle, mem_univ_pi, not_forall] using hu
        obtain ⟨i, hi⟩ := hu'
        rw [indicator_of_notMem hu]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)
    rwa [he] at hp
  have hdom (k : ℕ) (u : Fin n → J × ℝ) :
      ‖∏ i, factorialRectangleTests B a b k i (u i).1 (u i).2‖ ≤
        K.indicator (fun _ => (1 : ℝ)) u := by
    by_cases hu : u ∈ K
    · rw [indicator_of_mem hu, Real.norm_eq_abs, Finset.abs_prod]
      calc
        _ ≤ ∏ _i : Fin n, (1 : ℝ) := by
          apply Finset.prod_le_prod₀ (fun i hi => abs_nonneg _)
          intro i hi
          rw [abs_of_nonneg (factorialRectangleTests_nonneg B a b k i _ _)]
          unfold factorialRectangleTests
          split_ifs
          · exact_mod_cast thickenedIndicator_le_one (factorialTaperRadius_pos k) (Icc (a i) (b i)) (u i).2
          · simp
        _ = 1 := by simp
    · have hi : ∃ i, (u i).2 ∉ Metric.cthickening 1 (Icc (a i) (b i)) := by
        simpa only [K, A, mem_univ_pi, mem_prod, mem_univ, true_and, not_forall] using hu
      obtain ⟨i, hi⟩ := hi
      have hz : factorialRectangleTests B a b k i (u i).1 (u i).2 = 0 := by
        unfold factorialRectangleTests
        split_ifs
        · exact factorialIntervalTaper_zero _ _ _ hi
        · simp
      rw [Finset.prod_eq_zero (Finset.mem_univ i) hz, norm_zero, indicator_of_notMem hu]
  have h := tendsto_integral_of_dominated_convergence (K.indicator (fun _ => (1 : ℝ)))
    (fun k => (hmeas k).aestronglyMeasurable) hbound
    (fun k => Eventually.of_forall (hdom k)) (Eventually.of_forall hlim)
  simpa only [integral_indicator hD, integral_const, smul_eq_mul, mul_one,
    measureReal_def, Measure.restrict_apply MeasurableSet.univ, univ_inter] using h

/-- A generating family of mixed-time closed bounded rectangles. -/
def factorialRectangleBase (J : Finset ℝ) : Set (Set (J × ℝ)) :=
  Set.image2 (fun B A => B ×ˢ A) {B : Set J | MeasurableSet B}
    {A : Set ℝ | ∃ a b : ℝ, a ≤ b ∧ Icc a b = A}

def factorialRectangleGenerator (J : Finset ℝ) (n : ℕ) : Set (Set (Fin n → J × ℝ)) :=
  univ.pi '' univ.pi (fun _ : Fin n => factorialRectangleBase J)

theorem factorialRectangleBase_countablySpanning (J : Finset ℝ) :
    IsCountablySpanning (factorialRectangleBase J) := by
  apply isCountablySpanning_measurableSet.prod
  refine ⟨fun k : ℕ => Icc (-(k : ℝ)) (k : ℝ), ?_, ?_⟩
  · intro k
    exact ⟨-(k : ℝ), k, by linarith [Nat.cast_nonneg (α := ℝ) k], rfl⟩
  · apply eq_univ_of_forall
    intro y
    obtain ⟨k, hk⟩ := exists_nat_gt |y|
    exact mem_iUnion.mpr ⟨k, abs_le.mp hk.le⟩

theorem generateFrom_factorialRectangleGenerator (J : Finset ℝ) (n : ℕ) :
    generateFrom (factorialRectangleGenerator J n) =
      (inferInstance : MeasurableSpace (Fin n → J × ℝ)) := by
  have hbase : generateFrom (factorialRectangleBase J) =
      (inferInstance : MeasurableSpace (J × ℝ)) := by
    apply generateFrom_eq_prod generateFrom_measurableSet
      (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Icc ℝ)).symm
      isCountablySpanning_measurableSet
    refine ⟨fun k : ℕ => Icc (-(k : ℝ)) (k : ℝ), ?_, ?_⟩
    · intro k
      exact ⟨-(k : ℝ), k, by linarith [Nat.cast_nonneg (α := ℝ) k], rfl⟩
    · apply eq_univ_of_forall
      intro y
      obtain ⟨k, hk⟩ := exists_nat_gt |y|
      exact mem_iUnion.mpr ⟨k, abs_le.mp hk.le⟩
  exact generateFrom_eq_pi (fun _ => hbase)
    (fun _ => factorialRectangleBase_countablySpanning J)

theorem isPiSystem_factorialRectangleGenerator (J : Finset ℝ) (n : ℕ) :
    IsPiSystem (factorialRectangleGenerator J n) :=
  IsPiSystem.pi fun _ => isPiSystem_measurableSet.prod (isPiSystem_Icc id id)

/-- Closed rectangle masses are determined by nonnegative compact tensor integrals. -/
theorem factorialClosedRectangle_eq_of_tensor_integrals {J : Finset ℝ} {n : ℕ}
    (μ ν : Measure (Fin n → J × ℝ)) [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts ν]
    (htest : ∀ f : Fin n → J → C_c(ℝ, ℝ), (∀ i t y, 0 ≤ f i t y) →
      (∫ u, ∏ i, f i (u i).1 (u i).2 ∂μ) = ∫ u, ∏ i, f i (u i).1 (u i).2 ∂ν)
    (B : Fin n → Set J) (a b : Fin n → ℝ) :
    μ (factorialClosedRectangle B a b) = ν (factorialClosedRectangle B a b) := by
  have hμ := tendsto_integral_factorialRectangleTests μ B a b
  have hν := tendsto_integral_factorialRectangleTests ν B a b
  have heq : (fun k => ∫ u, ∏ i, factorialRectangleTests B a b k i (u i).1 (u i).2 ∂μ) =
      (fun k => ∫ u, ∏ i, factorialRectangleTests B a b k i (u i).1 (u i).2 ∂ν) :=
    funext fun k => htest _ (factorialRectangleTests_nonneg B a b k)
  rw [heq] at hμ
  have hreal := tendsto_nhds_unique hμ hν
  have hc : IsCompact (factorialClosedRectangle B a b) :=
    isCompact_univ_pi fun i => ((Set.finite_univ : (univ : Set J).Finite).subset (subset_univ (B i))).isCompact.prod isCompact_Icc
  exact (ENNReal.toReal_eq_toReal_iff' hc.measure_ne_top hc.measure_ne_top).mp hreal

/-- Nonnegative continuous compact tensor tests determine every measure finite
on compacts on the actual mixed-time tuple space. -/
theorem measure_eq_of_compact_tensor_integrals {J : Finset ℝ} {n : ℕ}
    (μ ν : Measure (Fin n → J × ℝ)) [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts ν]
    (htest : ∀ f : Fin n → J → C_c(ℝ, ℝ), (∀ i t y, 0 ≤ f i t y) →
      (∫ u, ∏ i, f i (u i).1 (u i).2 ∂μ) = ∫ u, ∏ i, f i (u i).1 (u i).2 ∂ν) : μ = ν := by
  classical
  let A (k : ℕ) : Set (Fin n → J × ℝ) :=
    factorialClosedRectangle (fun _ => univ) (fun _ => -(k : ℝ)) (fun _ => (k : ℝ))
  have hA (k : ℕ) : A k ∈ factorialRectangleGenerator J n := by
    refine ⟨fun _ : Fin n => (univ : Set J) ×ˢ Icc (-(k : ℝ)) (k : ℝ), ?_, rfl⟩
    intro i hi
    exact ⟨univ, by change MeasurableSet (univ : Set J); exact MeasurableSet.univ, Icc (-(k : ℝ)) (k : ℝ),
      ⟨-(k : ℝ), k, by linarith [Nat.cast_nonneg (α := ℝ) k], rfl⟩, rfl⟩
  have hcover : (⋃ k : ℕ, A k) = univ := by
    apply eq_univ_of_forall
    intro u
    obtain ⟨k, hk⟩ := exists_nat_gt (∑ i : Fin n, |(u i).2|)
    refine mem_iUnion.mpr ⟨k, fun i hi => ⟨mem_univ _, ?_⟩⟩
    apply abs_le.mp
    exact (Finset.single_le_sum (fun j hj => abs_nonneg _) (Finset.mem_univ i)).trans hk.le
  apply Measure.ext_of_generateFrom_of_iUnion (factorialRectangleGenerator J n) A
    (generateFrom_factorialRectangleGenerator J n).symm
    (isPiSystem_factorialRectangleGenerator J n) hcover hA
  · intro k
    have hc : IsCompact (A k) := isCompact_univ_pi fun i => isCompact_univ.prod isCompact_Icc
    exact hc.measure_ne_top
  · intro U hU
    obtain ⟨W, hW, rfl⟩ := hU
    have hW' (i : Fin n) : ∃ B : Set J, ∃ a b : ℝ,
        a ≤ b ∧ B ×ˢ Icc a b = W i := by
      obtain ⟨B, hB, V, ⟨a, b, hab, rfl⟩, heq⟩ := hW i (mem_univ i)
      exact ⟨B, a, b, hab, heq⟩
    choose B a b hab heq using hW'
    have hside : W = fun i => B i ×ˢ Icc (a i) (b i) := funext fun i => (heq i).symm
    rw [hside]
    exact factorialClosedRectangle_eq_of_tensor_integrals μ ν htest B a b

/-- Tensor products of compact slice tests are compactly supported continuous
functions on the full mixed-time tuple space. -/
theorem compact_tensor_product {J : Finset ℝ} {n : ℕ}
    (f : Fin n → J → C_c(ℝ, ℝ)) :
    Continuous (fun u : Fin n → J × ℝ => ∏ i, f i (u i).1 (u i).2) ∧
      HasCompactSupport (fun u : Fin n → J × ℝ => ∏ i, f i (u i).1 (u i).2) := by
  classical
  have hc : Continuous (fun u : Fin n → J × ℝ => ∏ i, f i (u i).1 (u i).2) := by
    apply continuous_finsetProd
    intro i hi
    have hi' : Continuous (fun p : J × ℝ => f i p.1 p.2) :=
      continuous_prod_of_discrete_left.mpr fun t => (f i t).continuous
    exact hi'.comp (continuous_apply i)
  let A (i : Fin n) : Set (J × ℝ) := ⋃ t : J, {t} ×ˢ tsupport (f i t)
  have hA (i : Fin n) : IsCompact (A i) :=
    isCompact_iUnion fun t => isCompact_singleton.prod (f i t).hasCompactSupport.isCompact
  refine ⟨hc, HasCompactSupport.of_support_subset_isCompact (isCompact_univ_pi hA) ?_⟩
  intro u hu i hi
  refine mem_iUnion.mpr ⟨(u i).1, rfl, ?_⟩
  exact subset_tsupport (f i (u i).1)
    ((Finset.prod_ne_zero_iff.mp hu) i (Finset.mem_univ i))

/-- The real/ENNReal bridge for nonnegative tensor integrals. -/
theorem lintegral_tupleCompactProduct_eq_ofReal_integral {J : Finset ℝ} {n : ℕ}
    (μ : Measure (Fin n → J × ℝ)) [IsFiniteMeasureOnCompacts μ]
    (f : Fin n → J → C_c(ℝ, ℝ)) (hf : ∀ i t y, 0 ≤ f i t y) :
    (∫⁻ u, tupleCompactProduct f u ∂μ) =
      ENNReal.ofReal (∫ u, ∏ i, f i (u i).1 (u i).2 ∂μ) := by
  have hc := compact_tensor_product f
  have hint := hc.1.integrable_of_hasCompactSupport (μ := μ) hc.2
  have he := ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall (fun u => Finset.prod_nonneg (fun i hi => hf i _ _)))
  rw [he]
  apply lintegral_congr
  intro u
  exact (ENNReal.ofReal_prod_of_nonneg (fun i hi => hf i _ _)).symm

/-- Nonnegative tensor lintegrals also determine the measure; this matches
the exact factorial expectation and limiting correlation identities. -/
theorem measure_eq_of_compact_tensor_lintegrals {J : Finset ℝ} {n : ℕ}
    (μ ν : Measure (Fin n → J × ℝ)) [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts ν]
    (htest : ∀ f : Fin n → J → C_c(ℝ, ℝ), (∀ i t y, 0 ≤ f i t y) →
      (∫⁻ u, tupleCompactProduct f u ∂μ) = ∫⁻ u, tupleCompactProduct f u ∂ν) : μ = ν := by
  apply measure_eq_of_compact_tensor_integrals μ ν
  intro f hf
  have he := congrArg ENNReal.toReal (htest f hf)
  rw [lintegral_tupleCompactProduct_eq_ofReal_integral μ f hf,
    lintegral_tupleCompactProduct_eq_ofReal_integral ν f hf] at he
  simpa only [ENNReal.toReal_ofReal (integral_nonneg (fun u =>
    Finset.prod_nonneg (fun i hi => hf i _ _)))] using he

/-- The actual real factorial integral equals the signed labelled-atom test
whenever the tensor integrand is integrable. -/
theorem factorialCountingMeasure_integral_tensor {J : Finset ℝ} {n : ℕ}
    (x : ℝ → Configuration) (f : Fin n → J → C_c(ℝ, ℝ))
    (hf : Integrable (fun u : Fin n → J × ℝ => ∏ i, f i (u i).1 (u i).2)
      (factorialCountingMeasure J x n)) :
    (∫ u, ∏ i, f i (u i).1 (u i).2 ∂factorialCountingMeasure J x n) =
      factorialCompactTest f (fun t : J => x t) := by
  rw [factorialCompactTest_eq_spaceTimeAtom_sum]
  exact (integral_sum_measure hf).trans (tsum_congr fun e => integral_dirac _ _)

theorem isCompact_factorialClosedRectangle {J : Finset ℝ} {n : ℕ}
    (B : Fin n → Set J) (a b : Fin n → ℝ) :
    IsCompact (factorialClosedRectangle B a b) :=
  isCompact_univ_pi fun i =>
    ((Set.finite_univ : (univ : Set J).Finite).subset (subset_univ (B i))).isCompact.prod isCompact_Icc

theorem factorialClosedRectangle_inter {J : Finset ℝ} {n : ℕ}
    (B C : Fin n → Set J) (a b c d : Fin n → ℝ) :
    factorialClosedRectangle B a b ∩ factorialClosedRectangle C c d =
      factorialClosedRectangle (fun i => B i ∩ C i) (fun i => max (a i) (c i))
        (fun i => min (b i) (d i)) := by
  ext u
  simp only [factorialClosedRectangle, mem_inter_iff, mem_univ_pi, mem_prod, mem_Icc,
    max_le_iff, le_min_iff]
  constructor
  · rintro ⟨h, h'⟩ i
    exact ⟨⟨(h i).1, (h' i).1⟩, ⟨(h i).2.1, (h' i).2.1⟩, ⟨(h i).2.2, (h' i).2.2⟩⟩
  · intro h
    exact ⟨fun i => ⟨(h i).1.1, (h i).2.1.1, (h i).2.2.1⟩,
      fun i => ⟨(h i).1.2, (h i).2.1.2, (h i).2.2.2⟩⟩

end
end InfiniteDyson
