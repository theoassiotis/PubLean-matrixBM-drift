module

public import InfiniteDyson.Particles

/-! Deterministic restarts of the supplied countable Brownian family.
The original common-past independence is retained for the shifted filtration;
no Markov or stopping-time restart assumption is introduced. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace InfiniteDyson

/-- The original filtration viewed from deterministic time `s`. -/
def brownianShiftFiltration {Ω : Type*} {m : MeasurableSpace Ω}
    (F : Filtration Time m) (s : Time) : Filtration Time m where
  seq t := F (s + t)
  mono' _ _ h := F.mono (add_le_add le_rfl h)
  le' t := F.le (s + t)

@[simp] theorem brownianShiftFiltration_apply {Ω : Type*} {m : MeasurableSpace Ω}
    (F : Filtration Time m) (s t : Time) : brownianShiftFiltration F s t = F (s + t) := rfl

/-- Subtract the value at the deterministic restart time, coordinatewise. -/
def brownianShift {Ω : Type*} (B : Particles Ω) (s : Time) : Particles Ω :=
  fun i t ω => B i (s + t) ω - B i s ω

@[simp] theorem brownianShift_apply {Ω : Type*} (B : Particles Ω)
    (s : Time) (i : ℤ) (t : Time) (ω : Ω) :
    brownianShift B s i t ω = B i (s + t) ω - B i s ω := rfl

@[simp] theorem brownianShift_zero {Ω : Type*} (B : Particles Ω)
    (s : Time) (i : ℤ) (ω : Ω) : brownianShift B s i 0 ω = 0 := by
  simp [brownianShift]

/-- Every deterministic restart is an actual Brownian family for the
deterministically shifted original filtration. Mutual independence uses
measurable maps of the whole independent coordinate paths. -/
theorem BrownianFamily.deterministicShift
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {F : Filtration Time m} {B : Particles Ω}
    (hB : BrownianFamily P F B) (s : Time) :
    BrownianFamily P (brownianShiftFiltration F s) (brownianShift B s) := by
  refine ⟨fun i => ⟨(hB.1 i).1.shift s, ?_⟩, ?_, ?_⟩
  · intro t
    exact ((hB.1 i).2 (s + t)).sub
      (((hB.1 i).2 s).mono (F.mono (le_add_of_nonneg_right t.coe_nonneg)) le_rfl)
  · exact hB.2.1.comp (fun _ (f : Time → ℝ) => fun t => f (s + t) - f s)
      (fun _ => measurable_pi_iff.mpr fun t =>
        (measurable_pi_apply (s + t)).sub (measurable_pi_apply s))
  · intro u v huv
    have he : (fun ω i => brownianShift B s i v ω - brownianShift B s i u ω) =
        (fun ω i => B i (s + v) ω - B i (s + u) ω) := by
      funext ω i
      simp only [brownianShift]
      ring
    rw [he]
    exact hB.2.2 (s + u) (s + v) (add_le_add le_rfl huv)

end InfiniteDyson
