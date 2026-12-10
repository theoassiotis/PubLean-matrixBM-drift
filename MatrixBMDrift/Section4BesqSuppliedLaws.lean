module

public import MatrixBMDrift.Section4BesqBottomLaw
public import MatrixBMDrift.Section4BesqBottomCausal
public import MatrixBMDrift.Section4BesqSuppliedRows
public import MatrixBMDrift.Section4

/-! The exact supplied BESQ array laws on their original state carriers. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory
open InterlacingDiffusions InterlacingDiffusions.Stochastic

namespace MatrixBMDrift

/-- The scalar bottom law on the reindexed one-coordinate carrier of
the alternating induction. -/
theorem wideBesq_supplied_bottom_row_law
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n)
    {ν : ℝ} (hν : 0 ≤ ν) (parameter : ℕ → ℝ) (hr : 0 ≤ parameter 0)
    {P : Measure Ω} [IsProbabilityMeasure P] {X W Kplus Kminus : Time → Ω → HalfArray n}
    (hRef : IsReflectedHalfArray P X W Kplus Kminus (fun z => 2*z)
      (levelDrift (fun z => 2*z) (fun _ => 2*(ν+1)) (besselPhi ν) (gibbsRatePrefix parameter n))) :
    HasMarkovLaw P (section4Row X 0 (halfArrayRow_width_even 0))
        (section4ScalarRowSemigroup (wideBesqMarkovSemigroup ν (parameter 0) hν hr)) ∧
    HasInteriorDensity
        (section4ScalarRowSemigroup (wideBesqMarkovSemigroup ν (parameter 0) hν hr))
        (generalConditionedDensity (besselPhi ν) (besqDensity ν) (gibbsRatePrefix parameter 1)) := by
  have hA := hRef
  obtain ⟨_, hW, hZ, hB, hInd, hFresh, hAdapt, _, _⟩ := hA
  let ℱ := halfArrayDriverFiltration W (X 0) hW hZ
  have hWa : StronglyAdapted ℱ W := by
    intro t
    exact ((measurable_naturalPast W (le_rfl : t ≤ t)).mono
      (show naturalPast W t ≤ ℱ t from le_sup_left) le_rfl).stronglyMeasurable
  have hXA : StronglyAdapted ℱ X := fun t => (hAdapt t).1.stronglyMeasurable
  have hBaseScalar := section4BesqBottom_hasMarkovLawIn hn P X W Kplus Kminus
    ν parameter hν hr hRef ℱ hXA hWa
    (fun j _ _ hst => halfArrayDriverFiltration_increment_indep W (X 0) hW hZ hB hInd hFresh j hst)
  have hBaseRow := section4ScalarRowSemigroup_hasMarkovLawIn hBaseScalar
  have hRow : (fun t ω => section4ScalarRowEquiv.symm (section4BesqBottom X t ω)) =
      section4Row X 0 (halfArrayRow_width_even 0) := by
    funext t ω i
    change Fin 1 at i
    rw [show i = 0 from Subsingleton.elim _ _]
    rfl
  rw [hRow] at hBaseRow
  refine ⟨hBaseRow.mono ?_, ?_⟩
  · intro t
    apply iSup_le
    intro u
    have hu : Measurable[ℱ u.val] (section4Row X 0 (halfArrayRow_width_even 0) u.val) :=
      measurable_section4Row X _ (hAdapt u.val).1
    exact (hu.mono (ℱ.mono u.property) le_rfl).comap_le
  · have he : gibbsRatePrefix parameter 1 = fun _ => parameter 0 := by
      funext i
      rw [show i = 0 from Subsingleton.elim _ _]
      rfl
    rw [he]
    exact fun x hx t ht => section4_wideBesqRowSemigroup_hasDensity hν hr hx t ht

/-- The row used in the finite-width induction equals the literal
original row when its width is kept as the index. -/
private theorem section4Row_native {Ω : Type*} {n : ℕ} (X : Time → Ω → HalfArray n)
    (k : Level n) :
    section4Row X k.val (show (k.val+2)/2 = rowWidth k from rfl) = fun t ω => X t ω k := by
  funext t ω i
  rw [section4Row_apply X k.isLt]
  rfl

private theorem section4Row_law_native
    {Ω : Type*} [MeasurableSpace Ω] {n r : ℕ} (X : Time → Ω → HalfArray n)
    (P : Measure Ω) (k : Level n) (d : ∀ r, Time → Row r → Row r → ℝ)
    (h : rowWidth k = r)
    (hLaw : ∃ Q : MarkovSemigroup (Row r),
      HasMarkovLaw P (section4Row X k.val h) Q ∧ HasInteriorDensity Q (d r)) :
    ∃ Q : MarkovSemigroup (Row (rowWidth k)),
      HasMarkovLaw P (fun t ω => X t ω k) Q ∧ HasInteriorDensity Q (d (rowWidth k)) := by
  subst r
  rwa [section4Row_native] at hLaw

/-- The selected killed wide BESQ dual density for every nonnegative
rate. The negative branch is unused by the array. -/
def section4BesqDualDensity (ν : ℝ) (hν : 0 ≤ ν) (rate : ℝ) : Time → ℝ → ℝ → ℝ :=
  if h : 0 ≤ rate then wideBesqKilledDualDensity hν h else 0

theorem section4BesqDualDensity_of_nonneg {ν rate : ℝ} (hν : 0 ≤ ν) (hr : 0 ≤ rate) :
    section4BesqDualDensity ν hν rate = wideBesqKilledDualDensity hν hr := by
  rw [section4BesqDualDensity, dite_eq_left hr]

/-- Every supplied BESQ array row is Markov on its literal state
carrier and has its prescribed parity-dependent transition density. -/
theorem wideBesq_supplied_native_row_law
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n) {ν : ℝ} (hν : 0 ≤ ν)
    (D : DiffusionFamily) (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    (hzero : D.IsAdmissibleAt 0) (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    (ha : D.a = fun x => 2*x) (hb : D.b = fun _ => 2*(ν+1))
    (hp : D.p = besqDensity ν) (hψ : D.eigenfunction = besselPhi ν)
    (parameter : ℕ → ℝ) (hrate : StrictMono (gibbsRatePrefix parameter n))
    (hr0 : ∀ i : Fin n, 0 ≤ parameter i.val)
    (hrD : ∀ i : Fin n, D.IsAdmissibleAt (parameter i.val))
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X W Kplus Kminus : Time → Ω → HalfArray n)
    (hRef : IsReflectedHalfArray P X W Kplus Kminus (fun x => 2*x)
      (levelDrift (fun x => 2*x) (fun _ => 2*(ν+1)) (besselPhi ν) (gibbsRatePrefix parameter n)))
    (M : Measure (Row n)) [IsProbabilityMeasure M] (hM : M (positiveChamber n)ᶜ = 0)
    (hLaw : P.map (X 0) = gibbsLaw hn D.a D.b D.eigenfunction (gibbsRatePrefix parameter n) M)
    (k : Level n) :
    ∃ Q : MarkovSemigroup (Row (rowWidth k)),
      HasMarkovLaw P (fun t ω => X t ω k) Q ∧ HasInteriorDensity Q
        (levelDensity D (gibbsRatePrefix parameter n) (section4BesqDualDensity ν hν) k) := by
  have hr : 0 ≤ parameter 0 := hr0 ⟨0, hn⟩
  let C := wideBesq_array_rowCausalMaps hν parameter hr0 hRef
    (wideBesq_array_bottomPrefixReadout hn hν parameter hr hRef)
  have hBottom : ∃ Q : MarkovSemigroup (Row 1),
      HasMarkovLaw P (section4Row X 0 (halfArrayRow_width_even 0)) Q ∧
      HasInteriorDensity Q (generalConditionedDensity D.eigenfunction D.p (gibbsRatePrefix parameter 1)) := by
    rw [hψ, hp]
    exact ⟨_, wideBesq_supplied_bottom_row_law hn hν parameter hr hRef⟩
  have hw : rowWidth k ≤ n := by
    have hk := k.isLt
    change (k.val+2)/2 ≤ n
    omega
  have hPrefix : rowPrefix (gibbsRatePrefix parameter n) k = gibbsRatePrefix parameter (rowWidth k) := by
    funext i
    have hi := i.isLt.trans_le hw
    simp [rowPrefix, gibbsRatePrefix, hi]
  unfold levelDensity
  by_cases hParity : k.val % 2 = 0
  · simp only [hParity, ite_true, hPrefix]
    obtain ⟨m, hm⟩ : ∃ m, k.val = 2*m := ⟨k.val/2, by omega⟩
    have hmn : m < n := by have := k.isLt; omega
    have hwidth : rowWidth k = m+1 := by
      change (k.val+2)/2 = m+1
      rw [hm]
      exact halfArrayRow_width_even m
    apply section4Row_law_native X P k
      (fun j => generalConditionedDensity D.eigenfunction D.p (gibbsRatePrefix parameter j)) hwidth
    cases k with
    | mk k hk =>
      change k = 2*m at hm
      subst k
      exact wideBesq_supplied_even_row_law hn hν D hI hcoef hzero hentrance ha hb hp hψ
        parameter hrate hr0 hrD P X W Kplus Kminus hRef M hM hLaw C hBottom m hmn
  · simp only [hParity, ite_false, hPrefix]
    obtain ⟨m, hm⟩ : ∃ m, k.val = 2*m+1 := ⟨k.val/2, by omega⟩
    have hmn : m+1 < n := by have := k.isLt; omega
    have hwidth : rowWidth k = m+1 := by
      change (k.val+2)/2 = m+1
      rw [hm]
      exact halfArrayRow_width_odd m
    have hθ : evenParameter (gibbsRatePrefix parameter n) k = parameter (m+1) := by
      unfold evenParameter
      have hlt : rowWidth k < n := hwidth ▸ hmn
      rw [dite_eq_left hlt]
      exact congrArg parameter hwidth
    simp only [hθ, section4BesqDualDensity_of_nonneg hν (hr0 ⟨m+1,hmn⟩)]
    apply section4Row_law_native X P k
      (fun j => dualConditionedDensity D (wideBesqKilledDualDensity hν (hr0 ⟨m+1,hmn⟩))
        (gibbsRatePrefix parameter j) (parameter (m+1))) hwidth
    cases k with
    | mk k hk =>
      change k = 2*m+1 at hm
      subst k
      exact (wideBesq_supplied_adjacent_history_laws hn hν D hI hcoef hzero hentrance ha hb hp hψ
        parameter hrate hr0 hrD P X W Kplus Kminus hRef M hM hLaw C hBottom m hmn).1

/-- The supplied-law part of Proposition 4.17 for the BESQ family,
including all native row densities and the evolved full-array Gibbs law. -/
theorem wideBesq_supplied_array_law
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n) {ν : ℝ} (hν : 0 ≤ ν)
    (D : DiffusionFamily) (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    (hzero : D.IsAdmissibleAt 0) (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    (ha : D.a = fun x => 2*x) (hb : D.b = fun _ => 2*(ν+1))
    (hp : D.p = besqDensity ν) (hψ : D.eigenfunction = besselPhi ν)
    (parameter : ℕ → ℝ) (hrate : StrictMono (gibbsRatePrefix parameter n))
    (hr0 : ∀ i : Fin n, 0 ≤ parameter i.val)
    (hrD : ∀ i : Fin n, D.IsAdmissibleAt (parameter i.val))
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X W Kplus Kminus : Time → Ω → HalfArray n)
    (hRef : IsReflectedHalfArray P X W Kplus Kminus (fun x => 2*x)
      (levelDrift (fun x => 2*x) (fun _ => 2*(ν+1)) (besselPhi ν) (gibbsRatePrefix parameter n)))
    (M : Measure (Row n)) [IsProbabilityMeasure M] (hM : M (positiveChamber n)ᶜ = 0)
    (hLaw : P.map (X 0) = gibbsLaw hn D.a D.b D.eigenfunction (gibbsRatePrefix parameter n) M) :
    ∃ (Qtop : MarkovSemigroup (Row n))
        (Q : (k : Level n) → MarkovSemigroup (Row (rowWidth k))),
      HasMarkovLaw P (fun t ω => topRow hn (X t ω)) Qtop ∧
      HasInteriorDensity Qtop
        (generalConditionedDensity D.eigenfunction D.p (gibbsRatePrefix parameter n)) ∧
      (∀ k, HasMarkovLaw P (fun t ω => X t ω k) (Q k) ∧ HasInteriorDensity (Q k)
        (levelDensity D (gibbsRatePrefix parameter n) (section4BesqDualDensity ν hν) k)) ∧
      ∀ t, P.map (X t) = gibbsLaw hn D.a D.b D.eigenfunction (gibbsRatePrefix parameter n)
        (M.bind (Qtop.kernel t)) := by
  have hr : 0 ≤ parameter 0 := hr0 ⟨0, hn⟩
  let C := wideBesq_array_rowCausalMaps hν parameter hr0 hRef
    (wideBesq_array_bottomPrefixReadout hn hν parameter hr hRef)
  have hBottom : ∃ Q : MarkovSemigroup (Row 1),
      HasMarkovLaw P (section4Row X 0 (halfArrayRow_width_even 0)) Q ∧
      HasInteriorDensity Q (generalConditionedDensity D.eigenfunction D.p (gibbsRatePrefix parameter 1)) := by
    rw [hψ, hp]
    exact ⟨_, wideBesq_supplied_bottom_row_law hn hν parameter hr hRef⟩
  obtain ⟨Qtop, hMarkov, hDensity, hEvolution⟩ := wideBesq_supplied_top_and_gibbs_law hn hν
    D hI hcoef hzero hentrance ha hb hp hψ parameter hrate hr0 hrD P X W Kplus Kminus
    hRef M hM hLaw C hBottom
  choose Q hQ using fun k => wideBesq_supplied_native_row_law hn hν D hI hcoef hzero
    hentrance ha hb hp hψ parameter hrate hr0 hrD P X W Kplus Kminus hRef M hM hLaw k
  exact ⟨Qtop, Q, hMarkov, hDensity, hQ, hEvolution⟩

end MatrixBMDrift
