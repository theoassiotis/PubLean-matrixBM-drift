module

public import MatrixBMDrift.BesqFellerConditioning








@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

namespace MatrixBMDrift
noncomputable section

/-- Replace only the supplied finite set of spectral path laws. The scalar
semigroups and all coefficient/eigenfunction data are unchanged. -/
def DiffusionFamily.withSuppliedBesqPaths {n : ℕ} (D : DiffusionFamily)
    (rate : Row n) (laws : Fin n → ℝ → Measure RealPath) : DiffusionFamily :=
  { D with paths := fun r => if h : ∃ i, rate i = r then laws h.choose else D.paths r }

theorem DiffusionFamily.withSuppliedBesqPaths_paths {n : ℕ} (D : DiffusionFamily)
    (rate : Row n) (laws : Fin n → ℝ → Measure RealPath) (hinj : Function.Injective rate) (i : Fin n) :
    (D.withSuppliedBesqPaths rate laws).paths (rate i) = laws i := by
  classical
  have he : ∃ j, rate j = rate i := ⟨i, rfl⟩
  simp only [withSuppliedBesqPaths, dite_eq_left he]
  exact congrArg laws (hinj he.choose_spec)

theorem DiffusionFamily.withSuppliedBesqPaths_paths_zero {n : ℕ} (D : DiffusionFamily)
    (rate : Row n) (laws : Fin n → ℝ → Measure RealPath) (hpos : ∀ i, 0 < rate i) :
    (D.withSuppliedBesqPaths rate laws).paths 0 = D.paths 0 := by
  classical
  have he : ¬∃ i, rate i = 0 := by
    rintro ⟨i, hi⟩
    exact (hpos i).ne' hi
  simp only [withSuppliedBesqPaths, dite_eq_right he]

/-- A supplied wide BESQ law has the canonical wide semigroup on every
strictly positive starting state. This includes the time-zero identity. -/
theorem IsWideBESQ.hasMarkovLaw_matching_admissible
    {D : DiffusionFamily} {δ rate : ℝ} {L : ℝ → Measure RealPath}
    (hδ : 2 ≤ δ) (hrate : 0 ≤ rate) (hL : IsWideBESQ δ rate L)
    (hD : D.IsAdmissibleAt rate) (hI : D.interval = Ioi 0)
    (hp : D.p = besqDensity (δ / 2 - 1)) (hψ : D.eigenfunction = besselPhi (δ / 2 - 1))
    {x : ℝ} (hx : 0 < x) :
    HasMarkovLaw (L x) (fun t (w : RealPath) => w.val t) (D.transitions rate) := by
  obtain ⟨Q, hQ⟩ := hL
  obtain ⟨hs, hm, _, _⟩ := hQ x hx.le
  apply hm.congr_kernel_on (I := Ioi 0)
  · intro s
    filter_upwards [hs] with w hw
    by_cases hs0 : s = 0
    · simpa only [hs0, hw.1, mem_Ioi] using hx
    · exact hw.2 s (lt_of_le_of_ne (by positivity) (Ne.symm hs0))
  · intro t y hy
    by_cases ht : t = 0
    · subst t
      rw [Q.zero, (D.transitions rate).zero]
    · have ht' : 0 < t := lt_of_le_of_ne (by positivity) (Ne.symm ht)
      have hν : 0 ≤ δ / 2 - 1 := by linarith
      rw [((hQ y hy.le).2.2.2 t ht').2.2]
      have hy' : y ∈ D.interval := hI ▸ hy
      rw [hD.kernel_eq_wideBesq hν hrate hI hp hψ t hy']
      exact (wideBesqMarkovSemigroup_hasDensity hν hrate hy.le t ht').2.2.symm




theorem DiffusionFamily.withSuppliedBesqPaths_isAdmissible {n : ℕ}
    (D : DiffusionFamily) (δ : ℝ) (hδ : 2 ≤ δ)
    (hI : D.interval = Ioi 0) (ha : D.a = fun z => 2 * z) (hb : D.b = fun _ => δ)
    (hp : D.p = besqDensity (δ / 2 - 1)) (hψ : D.eigenfunction = besselPhi (δ / 2 - 1))
    (hD : D.IsAdmissible) (rate : Row n) (hinj : Function.Injective rate)
    (hrpos : ∀ i, 0 < rate i) (laws : Fin n → ℝ → Measure RealPath)
    (hlaws : ∀ i, IsWideBESQ δ (rate i) (laws i)) :
    (D.withSuppliedBesqPaths rate laws).IsAdmissible := by
  classical
  let E := D.withSuppliedBesqPaths rate laws
  have hnotzero : ¬∃ i, rate i = 0 := by
    rintro ⟨i, hi⟩
    exact (hrpos i).ne' hi
  refine ⟨hD.1, ?_⟩
  intro r hr
  obtain ⟨hc, heig, hpos, hpaths⟩ := hD.2 r hr
  refine ⟨hc, ?_, hpos, ?_⟩
  · simpa only [DiffusionFamily.withSuppliedBesqPaths, DiffusionFamily.interval,
      dite_eq_right hnotzero] using heig
  · intro x hx
    change x ∈ D.interval at hx
    obtain ⟨hstay, hm, hmp, hd⟩ := hpaths x hx
    by_cases hs : ∃ i, rate i = r
    · obtain ⟨i, hi⟩ := hs
      have hpath : E.paths r = laws i := hi ▸ D.withSuppliedBesqPaths_paths rate laws hinj i
      have hx' : 0 < x := by simpa only [hI, mem_Ioi] using hx
      obtain ⟨Q, hQ⟩ := hlaws i
      obtain ⟨hstart, _, hmp', _⟩ := hQ x hx'.le
      rw [hpath]
      refine ⟨?_, ?_, ?_, hd⟩
      · filter_upwards [hstart] with w hw
        refine ⟨hw.1, ?_⟩
        intro t
        change w.val t ∈ D.interval
        rw [hI]
        by_cases ht : t = 0
        · simpa only [ht, hw.1, mem_Ioi] using hx'
        · exact hw.2 t (lt_of_le_of_ne (by positivity) (Ne.symm ht))
      · change HasMarkovLaw (laws i x) (fun t (w : RealPath) => w.val t) (D.transitions r)
        exact (hi ▸ hlaws i).hasMarkovLaw_matching_admissible hδ hr (hD.2 r hr) hI hp hψ hx'
      · change SolvesDiffusionMartingaleProblem D.interval D.a
          (wideDrift D.a D.b (D.eigenfunction r)) (laws i x)
        simpa only [hI, ha, hb, hψ, hi] using hmp'
    · have hpath : E.paths r = D.paths r := by
        dsimp [E, DiffusionFamily.withSuppliedBesqPaths]
        rw [dite_eq_right hs]
      rw [hpath]
      exact ⟨hstay, hm, hmp, hd⟩


/-- The universal supplied-laws branch of Theorem 1.4, conditional only on
one matching admissible BESQ family. Supplied path laws appear literally in
the independent product and its conditioning event. -/
theorem theorem14_supplied_laws_of_admissible {n : ℕ}
    (D : DiffusionFamily) (δ : ℝ) (hδ : 2 ≤ δ) (μ : Chamber n)
    (hI : D.interval = Ioi 0) (ha : D.a = fun z => 2 * z) (hb : D.b = fun _ => δ)
    (hp : D.p = besqDensity (δ / 2 - 1)) (hψ : D.eigenfunction = besselPhi (δ / 2 - 1))
    (hD : D.IsAdmissible) :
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
  intro laws hlaws
  let rate : Row n := fun i => μ.val i / 2
  have hrpos : ∀ i, 0 < rate i := fun i => div_pos (μ.property.1 i) (by norm_num)
  have hrmono : StrictMono rate := μ.property.2.div_const (by norm_num)
  let E := D.withSuppliedBesqPaths rate laws
  have hE : E.IsAdmissible := D.withSuppliedBesqPaths_isAdmissible δ hδ hI ha hb hp hψ
    hD rate hrmono.injective hrpos laws hlaws
  have heq : (fun i => E.paths (μ.val i / 2)) = laws := by
    funext i
    exact D.withSuppliedBesqPaths_paths rate laws hrmono.injective i
  obtain ⟨Q, hQ, hd⟩ := besq_conditioning_of_admissible E δ hδ μ hI hp hψ hE
  refine ⟨Q, ?_, hd⟩
  intro x
  simpa only [heq] using hQ x

end
end MatrixBMDrift
