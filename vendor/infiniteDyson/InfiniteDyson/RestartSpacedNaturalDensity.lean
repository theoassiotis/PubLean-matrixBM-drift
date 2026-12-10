module

public import InfiniteDyson.RestartSpacedDensity
public import InfiniteDyson.FiniteDysonLawExistence
public import InfiniteDyson.RestartNaturalTruncations
public import InfiniteDyson.ContourKernelConvergence

/-! Source-facing finite and infinite natural-configuration density bounds. -/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal NNReal BigOperators Classical Topology

namespace InfiniteDyson

private theorem atom_of_countingMeasure {ξ : Configuration} {I : Finset ℤ} {a : ℤ → ℝ}
    (hmass : ξ.mass = countingMeasure I a) {i : ℤ} (hi : i ∈ I) : ξ.HasAtom (a i) := by
  have hle : (1 : ℝ≥0∞) ≤ ξ.mass {a i} := by
    rw [hmass, countingMeasure, Measure.finsetSum_apply]
    calc
      _ = Measure.dirac (a i) {a i} := by simp
      _ ≤ ∑ j ∈ I, Measure.dirac (a j) {a i} :=
        Finset.single_le_sum (f := fun j => Measure.dirac (a j) {a i})
          (fun _ _ => bot_le) hi
  exact zero_lt_one.trans_le hle

/-- The finite uniform density bound stated without an enumeration premise. -/
theorem exists_finite_natural_spaced_diagonal_bound {d : ℝ} (hd : 0 < d)
    (t : ℝ≥0) (ht : t ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (b : ℝ) (v : ExtendedInitial b) (ξ : Configuration),
      NaturalData ξ v → IsFiniteMeasure ξ.mass → ξ.Simple →
      (∀ a c, ξ.HasAtom a → ξ.HasAtom c → a ≠ c → d ≤ |a - c|) → ∀ x : ℝ,
        ‖extendedKernel v t x t x‖ ≤ C := by
  obtain ⟨C, hC, hbound⟩ := exists_extendedKernel_finite_spaced_diagonal_bound hd t ht
  refine ⟨C, hC, ?_⟩
  intro b v ξ hv hfinite hsimple hsep x
  let : IsFiniteMeasure ξ.mass := hfinite
  obtain ⟨n, hn⟩ := ξ.exists_hasCardinality_of_isFiniteMeasure
  obtain ⟨I, a, ha, hmass⟩ := ξ.exists_ordered_countingMeasure_of_hasCardinality hsimple hn
  apply hbound b v ξ hv I a hmass ?_ x
  intro i hi j hj hij
  exact hsep (a i) (a j) (atom_of_countingMeasure hmass hi) (atom_of_countingMeasure hmass hj)
    (ha.injOn.ne hi hj hij)

/-- Proposition 6.23 and its limiting-density consequence: one constant
controls all natural simple configurations with the same minimum spacing. -/
theorem exists_natural_spaced_diagonal_bound {d : ℝ} (hd : 0 < d)
    (t : ℝ≥0) (ht : t ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (b : ℝ) (v : ExtendedInitial b) (ξ : Configuration),
      NaturalData ξ v → ξ.Simple →
      (∀ a c, ξ.HasAtom a → ξ.HasAtom c → a ≠ c → d ≤ |a - c|) → ∀ x : ℝ,
        ‖extendedKernel v t x t x‖ ≤ C := by
  obtain ⟨C, hC, hbound⟩ := exists_finite_natural_spaced_diagonal_bound hd t ht
  refine ⟨C, hC, ?_⟩
  intro b v ξ hv hsimple hsep x
  obtain ⟨k, hk⟩ := exists_nat_gt b
  let N (n : ℕ) := n + k
  have hN : Tendsto N atTop atTop := tendsto_add_atTop_nat k
  have hbN (n : ℕ) : b < (N n : ℝ) :=
    hk.trans_le (by dsimp [N]; exact_mod_cast Nat.le_add_left k n)
  obtain ⟨u, hu, hlim⟩ := hv.exists_closedTruncations_natural_and_converge hN hbN
  let ζ (n : ℕ) := ξ.restrict (Icc (-(N n : ℝ)) (N n : ℝ)) measurableSet_Icc
  have hFin (n : ℕ) : IsFiniteMeasure (ζ n).mass := by
    let : IsLocallyFiniteMeasure ξ.mass := ξ.locallyFinite
    refine ⟨?_⟩
    change (ξ.mass.restrict (Icc (-(N n : ℝ)) (N n : ℝ))) univ < ⊤
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact isCompact_Icc.measure_lt_top
  have hSimple (n : ℕ) : (ζ n).Simple := Configuration.restrict_simple hsimple measurableSet_Icc
  have hSep (n : ℕ) : ∀ a c, (ζ n).HasAtom a → (ζ n).HasAtom c →
      a ≠ c → d ≤ |a - c| := by
    intro a c ha hc hac
    exact hsep a c (ha.trans_le (Measure.restrict_apply_le _ _))
      (hc.trans_le (Measure.restrict_apply_le _ _)) hac
  have htR : 0 < (t : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr ht)
  have htV : (t : ℝ) ∈ v.times := hv.times_eq_positive ▸ htR
  have hconv := (tendstoLocallyUniformly_extendedKernel hv.1.1 hlim htV htV).tendstoLocallyUniformlyOn.tendsto_at (mem_univ (x, x))
  apply le_of_tendsto hconv.norm
  exact Eventually.of_forall fun n => hbound b (u n) (ζ n) (hu n) (hFin n) (hSimple n) (hSep n) x

/-- The real one-point correlation density has the same uniform bound. -/
theorem exists_natural_spaced_onePoint_bound {d : ℝ} (hd : 0 < d)
    (t : ℝ≥0) (ht : t ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (b : ℝ) (v : ExtendedInitial b) (ξ : Configuration),
      NaturalData ξ v → ξ.Simple →
      (∀ a c, ξ.HasAtom a → ξ.HasAtom c → a ≠ c → d ≤ |a - c|) → ∀ x : ℝ,
        (extendedKernel v t x t x).re ≤ C := by
  obtain ⟨C, hC, hb⟩ := exists_natural_spaced_diagonal_bound hd t ht
  exact ⟨C, hC, fun b v ξ hv hs hsep x =>
    (Complex.re_le_norm _).trans (hb b v ξ hv hs hsep x)⟩

/-- The same source-facing bound with an ordinary positive real time. -/
theorem exists_natural_spaced_onePoint_bound_real {d t : ℝ} (hd : 0 < d) (ht : 0 < t) :
    ∃ C : ℝ, 0 < C ∧ ∀ (b : ℝ) (v : ExtendedInitial b) (ξ : Configuration),
      NaturalData ξ v → ξ.Simple →
      (∀ a c, ξ.HasAtom a → ξ.HasAtom c → a ≠ c → d ≤ |a - c|) → ∀ x : ℝ,
        (extendedKernel v t x t x).re ≤ C := by
  exact exists_natural_spaced_onePoint_bound hd ⟨t, ht.le⟩ (by
    change (⟨t, ht.le⟩ : ℝ≥0) ≠ 0
    exact fun he => ht.ne' (congrArg NNReal.toReal he))

end InfiniteDyson
