module

public import MatrixBMDrift.Section4StrongBesqArrayVersions
public import MatrixBMDrift.Section4StrongBesqArrayInputs

/-! A completed strong row retains a measurable full-path factor through
its own initial label, its own driver block and the completed lower path. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option Elab.async false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open InterlacingDiffusions InterlacingDiffusions.Analysis
open InterlacingDiffusions.Stochastic InterlacingDiffusions.Stochastic.ScalarStartLaw

namespace MatrixBMDrift

/-- Countably many deterministic prefix readouts give a single full-path
factor. No future upper initial values or future driver blocks occur. -/
theorem HasOriginalReflectedRowReadouts.full_path_factor
    {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype κ]
    {P : Measure Ω} {ξ : Ω → ι → ℝ} {B : ι → Time → Ω → ℝ}
    {X LP UP : Time → Ω → ι → ℝ} {Y : Time → Ω → κ → ℝ}
    (h : HasOriginalReflectedRowReadouts P ξ B X LP UP Y) :
    ∃ g : (Time → κ → ℝ) × ((ι → ℝ) × (Time → ι → ℝ)) → (Time → ι → ℝ),
      Measurable g ∧
      (fun ω => g ((fun t => Y t ω),ξ ω,fun t i => B i t ω)) =ᵐ[P] fun ω t => X t ω := by
  classical
  choose F hF hEq using fun j : ℕ => h (j : Time)
  let cap (t : Time) := ⌈(t : ℝ)⌉₊
  have hCap (t : Time) : t ≤ (cap t : Time) := by exact_mod_cast Nat.le_ceil (t : ℝ)
  let prepare (j : ℕ)
      (p : (Time → κ → ℝ) × ((ι → ℝ) × (Time → ι → ℝ))) :
      ReflectedRowHistory (ι → ℝ) (ι → ℝ) (κ → ℝ) (j : Time) :=
    (p.2.1,(fun s => p.2.2 s.val),fun s => p.1 s.val)
  have hPrepare (j : ℕ) : Measurable (prepare j) :=
    measurable_snd.fst.prodMk
      ((Measurable.of_eval fun s => (measurable_pi_apply s.val).comp measurable_snd.snd).prodMk
        (Measurable.of_eval fun s => (measurable_pi_apply s.val).comp measurable_fst))
  let g (p : (Time → κ → ℝ) × ((ι → ℝ) × (Time → ι → ℝ))) (t : Time) (i : ι) :=
    (F (cap t) (prepare (cap t) p) ⟨t,hCap t⟩ i).1
  have hg : Measurable g := by
    apply Measurable.of_eval
    intro t
    apply Measurable.of_eval
    intro i
    simpa only [g,Function.comp_def] using
      measurable_fst.comp ((measurable_pi_apply i).comp
        ((measurable_pi_apply (⟨t,hCap t⟩ : Iic (cap t : Time))).comp
          ((hF (cap t)).comp (hPrepare (cap t)))))
  refine ⟨g,hg,?_⟩
  filter_upwards [ae_all_iff.mpr hEq] with ω he
  funext t i
  exact (congrArg Prod.fst (congrFun (he (cap t) ⟨t,hCap t⟩) i)).symm

end MatrixBMDrift
