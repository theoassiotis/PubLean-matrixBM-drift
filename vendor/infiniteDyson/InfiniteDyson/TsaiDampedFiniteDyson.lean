module

public import InfiniteDyson.TsaiDampedFiniteDysonCollision
public import InfiniteDyson.BrownianDeterministicShift
public import InfiniteDyson.TsaiDampedFiniteDysonRate

/-! Global strong finite Dyson with nonnegative linear damping, on the
supplied Brownian filtration. Actual Picard cutoffs are glued after the
proved damped radial/log exit estimates force exhaustion. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal Topology
namespace InfiniteDyson

theorem tsaiDampedCutoff_exit_probability_bound
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time m} {B : Particles Ω} (hB : BrownianFamily P F B)
    (I : Finset ℤ) (β ell δ R κ : ℝ) (hβ : 1 ≤ β) (hell : 0 ≤ ell) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hR : 1 ≤ R) (hκ : 0 < κ) (hδκ : δ ≤ κ)
    (X : Time → Ω → Fin I.card → ℝ) (hXa : StronglyAdapted F X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hX2 : ∀ t, MemLp (X t) 2 P)
    (hcap : ∀ T, ∃ C : ℝ, 0 ≤ C ∧ ∀ t, t ≤ T → (∫ ω, ‖X t ω‖ ^ 2 ∂P) ≤ C)
    (x : Fin I.card → ℝ) (hx : ‖x‖ ≤ R ∧ ∀ i j, i ≠ j → κ ≤ |x i - x j|)
    (hXe : ∀ᵐ ω ∂P, ∀ T i, X T ω i = x i + B (I.equivFin.symm i) T ω +
      ∫ r in (0 : ℝ)..(T : ℝ), tsaiDampedCutoffDrift β ell δ (X r.toNNReal ω) i) (T : Time) :
    P.real {ω | dysonCutoffExit δ R (fun t => X t ω) ≤ (T : WithTop Time)} ≤
      (dysonRadius x + ((I.card : ℝ) + β / 2 * (I.card : ℝ) * ((I.card : ℝ) - 1)) * (T : ℝ)) / R ^ 2 +
      ((I.card : ℝ) ^ 2 * Real.log (2 * R) -
        (1 / 2 : ℝ) * (I.card : ℝ) * ((I.card - 1 : ℕ) : ℝ) * Real.log κ + ell * (I.card : ℝ)^2 * (T : ℝ)) / (-Real.log δ) := by
  classical
  let A := {ω | dysonCutoffExit δ R (fun t => X t ω) ≤ (T : WithTop Time)}
  let E := {ω | ∃ s ≤ T, R ^ 2 ≤ dysonRadius (X s ω)}
  let C := {ω | ∃ i j, i ≠ j ∧
    |X (dysonLogBoundedExit I.card δ R X T ω).untopA ω i -
      X (dysonLogBoundedExit I.card δ R X T ω).untopA ω j| ≤ δ}
  have hsub : ∀ᵐ ω ∂P, ω ∈ A → ω ∈ E ∪ C := by
    filter_upwards [hXc] with ω hc
    intro hhit
    have ht : upperThresholdTime (fun t ω => dysonLogExitMonitor I.card δ R (X t ω)) 0 ω ≤
        (T : WithTop Time) := by
      rw [dysonLogExitMonitor_threshold_eq_cutoffExit]
      exact hhit
    let ρ := dysonLogBoundedExit I.card δ R X T ω
    have hρT : ρ ≤ (T : WithTop Time) := dysonLogBoundedExit_le I.card δ R X T ω
    have hρne : ρ ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hρT
    have hτeq : upperThresholdTime (fun t ω => dysonLogExitMonitor I.card δ R (X t ω)) 0 ω =
        (((ρ.untopA : Time)) : WithTop Time) := by
      have hρeq : ρ = upperThresholdTime (fun t ω => dysonLogExitMonitor I.card δ R (X t ω)) 0 ω :=
        min_eq_right ht
      rw [← hρeq, WithTop.untopA_eq_untop hρne]
      exact (WithTop.coe_untop _ _).symm
    have hmon := upperThresholdTime_value_ge (fun t ω => dysonLogExitMonitor I.card δ R (X t ω))
      0 ω ((dysonLogExitMonitor_continuous I.card δ R).comp hc) ρ.untopA hτeq
    rcases (dysonLogExitMonitor_nonneg_iff I.card δ R _).mp hmon with hr | ⟨i, j, hij, hg⟩
    · left
      refine ⟨ρ.untopA, WithTop.untopA_le hρT, ?_⟩
      exact (pow_le_pow_left₀ (by linarith : 0 ≤ R) hr 2).trans (norm_sq_le_dysonRadius _)
    · right
      exact ⟨i, j, hij, hg⟩
  have hA : P.real A ≤ P.real E + P.real C :=
    (ENNReal.toReal_mono (by finiteness) (measure_mono_ae hsub)).trans (measureReal_union_le E C)
  have hrad := tsaiDampedCutoff_fin_radius_hit_probability hB I β ell δ (by linarith) hell hδ X hXa hXc
    hX2 hcap x hXe (R ^ 2) (sq_nonneg R) T
  have hE : P.real E ≤ (dysonRadius x +
      ((I.card : ℝ) + β / 2 * (I.card : ℝ) * ((I.card : ℝ) - 1)) * (T : ℝ)) / R ^ 2 := by
    apply (le_div_iff₀ (sq_pos_of_pos (by linarith : 0 < R))).mpr
    rw [mul_comm]
    exact hrad
  have hC := tsaiDampedCutoff_first_exit_collision_probability_initial_gap hB I β ell δ R κ hβ hell hδ hδ1 hR hκ hδκ
    X hXa hXc x hx hXe T
  exact hA.trans (add_le_add hE hC)

/-- Finite strong existence with nonnegative linear damping on the supplied
Brownian filtration, for every finite ordered deterministic row. -/
theorem exists_finite_strong_damped_dyson
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time m} {B : Particles Ω} (hB : BrownianFamily P F B)
    (I : Finset ℤ) (β ell : ℝ) (hβ : 1 ≤ β) (hell : 0 ≤ ell) (x : ℤ → ℝ)
    (hx : StrictMonoOn x (↑I : Set ℤ)) :
    ∃ X : Particles Ω, FiniteDampedDysonSolution P F B β ell I x X ∧ StrongFor P B X := by
  classical
  let e := I.equivFin
  let x₀ := fun k : Fin I.card => x (e.symm k)
  have hx₀ : Function.Injective x₀ := by
    intro i j he
    apply e.symm.injective
    apply Subtype.ext
    exact hx.injOn (e.symm i).property (e.symm j).property he
  obtain ⟨κ, hκ, hgap⟩ := exists_finite_pair_separation I.card x₀ hx₀
  let δ := finiteExistenceCutoff I.card κ ‖x₀‖
  let R := finiteExistenceRadius ‖x₀‖
  have hδ := finiteExistenceCutoff_properties I.card κ ‖x₀‖ hκ
  have hR := finiteExistenceRadius_properties ‖x₀‖
  obtain ⟨Z, hFam, hZa, hZc, hZ2, hcap, hZe⟩ :=
    exists_moment_controlled_tsaiDampedCutoff_family hB I β ell x δ (fun n => (hδ.1 n).1)
  have hprob (k : ℕ) : Tendsto (fun n => P.real {ω | dysonCutoffExit (δ n) (R n)
      (fun t (i : I) => finiteCutoffPad I x (Z n) i t ω) ≤ ((k : Time) : WithTop Time)}) atTop (𝓝 0) := by
    simp only [finiteCutoffPad_exit]
    let A := dysonRadius x₀ + ((I.card : ℝ) + β / 2 * (I.card : ℝ) * ((I.card : ℝ) - 1)) * (k : ℝ)
    let c := ell * (I.card : ℝ)^2 * (k : ℝ)
    have hc : 0 ≤ c := by dsimp [c]; positivity
    have hb (n : ℕ) : P.real {ω | dysonCutoffExit (δ n) (R n) (fun t => Z n t ω) ≤
        ((k : Time) : WithTop Time)} ≤ A / (R n) ^ 2 + (1 + c) / ((n : ℝ) + 1) := by
      have hh := tsaiDampedCutoff_exit_probability_bound hB I β ell (δ n) (R n) κ hβ hell (hδ.1 n).1
        (hδ.1 n).2.1 (hR.1 n).1 hκ (hδ.1 n).2.2 (Z n) (hZa n) (hZc n)
        (hZ2 n) (hcap n) x₀ ⟨(hR.1 n).2, hgap⟩ (hZe n) (k : Time)
      have hrate := tsaiDampedFiniteExistence_collision_rate I.card κ ‖x₀‖ c hc n
      apply hh.trans
      convert! add_le_add (le_refl (A / (R n) ^ 2)) hrate using 1
    apply squeeze_zero (fun _ => measureReal_nonneg) hb
    have hrad : Tendsto (fun n => A / (R n) ^ 2) atTop (𝓝 0) :=
      Tendsto.div_atTop tendsto_const_nhds ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hR.2.2)
    have hcoll : Tendsto (fun n : ℕ => (1 + c) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      simpa only [mul_zero, mul_one_div] using
        tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (1 + c)
    simpa only [zero_add] using hrad.add hcoll
  obtain ⟨hStrong, hSol⟩ := hFam.finiteDampedDysonSolution_of_exit_probability hB
    (fun n => (hδ.1 n).1) hδ.2 hx R hprob
  exact ⟨dysonCutoffGlue (fun n => finiteCutoffPad I x (Z n)), hSol, hStrong⟩

end InfiniteDyson
