module

public import MatrixBMDrift.BesqAdmissibility
public import MatrixBMDrift.BesqCanonicalPath
public import MatrixBMDrift.BesqSuppliedConditioning
public import MatrixBMDrift.WideBesqBackwardLaplace











@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open InterlacingDiffusions.Stochastic
open scoped ENNReal NNReal

namespace MatrixBMDrift

 
theorem exists_wideBesq_canonical_law {ν rate x : ℝ}
    (hν : 0 ≤ ν) (hr : 0 ≤ rate) (hx : 0 < x) :
    ∃ P : Measure RealPath, IsProbabilityMeasure P ∧
      (∀ᵐ w ∂P, w.val 0 = x ∧ ∀ t, 0 < w.val t) ∧
      HasMarkovLaw P (fun t w => w.val t) (wideBesqMarkovSemigroup ν rate hν hr) ∧
      SolvesDiffusionMartingaleProblem (Ioi 0) (fun y => 2*y)
        (wideDrift (fun y => 2*y) (fun _ => 2*(ν+1)) (besselPhi ν rate)) P := by
  obtain ⟨E, X, _, _, hAlive, _⟩ := exists_wideBesq_conservative_interior_family hν hr hx
  exact exists_constructed_canonical_law X (wideBesq_regularOn hν hr) hAlive
    (wideBesqMarkovSemigroup ν rate hν hr)
    (hasMarkovLaw_wideBesqInteriorFamily hν hr X hAlive)

/-- Construct the family required by the Section 3 proof with the
literal squared-Bessel coefficients, kernel density, and eigenfunction. -/
theorem exists_besq_admissibleInteriorDiffusionFamily (δ : ℝ) (hδ : 2 ≤ δ) :
    ∃ D : DiffusionFamily, D.interval = Ioi 0 ∧
      D.a = (fun x => 2*x) ∧ D.b = (fun _ => δ) ∧
      D.p = besqDensity (δ / 2 - 1) ∧ D.eigenfunction = besselPhi (δ / 2 - 1) ∧
      D.IsAdmissible := by
  classical
  let ν := δ / 2 - 1
  have hν : 0 ≤ ν := by dsimp [ν]; linarith
  have hL (rate : ℝ) (hr : 0 ≤ rate) (x : ℝ) (hx : 0 < x) :
      ∃ P : Measure RealPath,
        (∀ᵐ w ∂P, w.val 0 = x ∧ ∀ t, 0 < w.val t) ∧
        HasMarkovLaw P (fun t w => w.val t) (besqDiffusionTransitions ν hν rate) ∧
        SolvesDiffusionMartingaleProblem (Ioi 0) (fun z => 2*z)
          (wideDrift (fun z => 2*z) (fun _ => 2*(ν+1)) (besselPhi ν rate)) P := by
    rcases hr.eq_or_lt with hzero | hpos
    · subst rate
      obtain ⟨P, _, hstart, hMarkov, hMP⟩ := exists_besq_canonical_law hν hx
      rw [besqDiffusionTransitions_zero, wideDrift_besselPhi_zero]
      exact ⟨P, hstart, hMarkov, hMP⟩
    · obtain ⟨P, _, hstart, hMarkov, hMP⟩ := exists_wideBesq_canonical_law hν hpos.le hx
      rw [besqDiffusionTransitions_of_pos ν hν hpos]
      exact ⟨P, hstart, hMarkov, hMP⟩
  let L (rate x : ℝ) : Measure RealPath :=
    if h : 0 ≤ rate ∧ 0 < x then (hL rate h.1 x h.2).choose else 0
  let D := besqInteriorDiffusionFamily ν hν L
  refine ⟨D, besqInteriorDiffusionFamily_interval ν hν L, rfl, ?_, rfl, rfl, ?_⟩
  · funext x
    change 2*(δ / 2 - 1 + 1) = δ
    ring
  · apply besqInteriorDiffusionFamily_isAdmissible hν L
    intro rate hr x hx
    simp only [L, dite_eq_left (And.intro hr hx)]
    exact (hL rate hr x hx).choose_spec

/-- The full supplied-law conditioning conclusion of Theorem 1.4, with the
matching interior family constructed internally. -/
theorem theorem14_supplied_laws {n : ℕ} (δ : ℝ) (μ : Chamber n) (hδ : 2 ≤ δ) :
    ∀ laws : Fin n → ℝ → Measure RealPath,
      (∀ i, IsWideBESQ δ (μ.val i / 2) (laws i)) →
      ∃ Q : MarkovSemigroup (Row n),
        (∀ x : Chamber n,
          let P := independentLaw laws x.val
          let A := noCollision (n := n) (Ioi 0)
          0 < P A ∧ HasMarkovLaw (ProbabilityTheory.cond P A) observe Q) ∧
        ∀ (x : Chamber n) (t : Time), 0 < t →
          HasDensityOn (Q.kernel t x.val) volume (positiveChamber n)
            (driftSpectralDensity (δ / 2 - 1) μ.val t x.val) := by
  obtain ⟨D, hI, ha, hb, hp, hψ, hD⟩ := exists_besq_admissibleInteriorDiffusionFamily δ hδ
  exact theorem14_supplied_laws_of_admissible D δ hδ μ hI ha hb hp hψ hD




theorem theorem14_of_wideBesq_zero_entrance {n : ℕ}
    (hzero : ∀ (δ rate : ℝ) (hδ : 2 ≤ δ) (hr : 0 < rate),
      ∃ P : Measure RealPath,
        (∀ᵐ w ∂P, w.val 0 = 0 ∧ ∀ t : Time, 0 < t → 0 < w.val t) ∧
        HasMarkovLaw P (fun t w => w.val t)
          (wideBesqMarkovSemigroup (δ / 2 - 1) rate (by linarith) hr.le) ∧
        SolvesDiffusionMartingaleProblem (Ioi 0) (fun z => 2*z)
          (wideDrift (fun z => 2*z) (fun _ => δ) (besselPhi (δ / 2 - 1) rate)) P) :
    theorem14Statement n := by
  classical
  intro δ μ hδ
  refine ⟨?_, theorem14_supplied_laws δ μ hδ⟩
  intro i
  let ν := δ / 2 - 1
  let rate := μ.val i / 2
  have hν : 0 ≤ ν := by dsimp [ν]; linarith
  have hr : 0 < rate := div_pos (μ.property.1 i) (by norm_num)
  obtain ⟨P₀, hStart₀, hMarkov₀, hMP₀⟩ := hzero δ rate hδ hr
  let Q := wideBesqMarkovSemigroup ν rate hν hr.le
  have hpos (x : ℝ) (hx : 0 < x) :=
    exists_wideBesq_canonical_law hν hr.le hx
  let L (x : ℝ) : Measure RealPath :=
    if hx : 0 < x then (hpos x hx).choose else P₀
  refine ⟨L, Q, ?_⟩
  intro x hx
  have hden (t : Time) (ht : 0 < t) :
      HasDensityOn (Q.kernel t x) volume (Ioi 0) (wideBesqDensity ν rate t x) :=
    wideBesqMarkovSemigroup_hasDensity hν hr.le hx t ht
  by_cases hp : 0 < x
  · obtain ⟨_, hStart, hMarkov, hMP⟩ := (hpos x hp).choose_spec
    change (∀ᵐ w ∂L x, w.val 0 = x ∧ ∀ t : Time, 0 < t → 0 < w.val t) ∧ _
    rw [show L x = (hpos x hp).choose by simp [L, hp]]
    refine ⟨hStart.mono (fun _ hw => ⟨hw.1, fun t _ => hw.2 t⟩), hMarkov, ?_, hden⟩
    have hdim : (fun _ : ℝ => 2*(ν+1)) = (fun _ => δ) := by
      funext z
      dsimp [ν]
      ring
    exact (congrArg (fun b => SolvesDiffusionMartingaleProblem (Ioi 0) (fun z => 2*z)
      (wideDrift (fun z => 2*z) b (besselPhi ν rate)) ((hpos x hp).choose)) hdim).mp hMP
  · have hz : x = 0 := le_antisymm (not_lt.mp hp) hx
    subst x
    change (∀ᵐ w ∂L 0, w.val 0 = 0 ∧ ∀ t : Time, 0 < t → 0 < w.val t) ∧ _
    rw [show L 0 = P₀ by simp [L]]
    exact ⟨hStart₀, hMarkov₀, hMP₀, hden⟩

end MatrixBMDrift
