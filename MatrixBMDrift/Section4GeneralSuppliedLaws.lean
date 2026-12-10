module

public import MatrixBMDrift.Section4GeneralSuppliedBottom
public import MatrixBMDrift.Section4GeneralSuppliedRows
public import MatrixBMDrift.Section4

/-! Exact supplied general array laws on their original state carriers. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory
open InterlacingDiffusions InterlacingDiffusions.Stochastic

namespace MatrixBMDrift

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

/-- Every supplied general array row is Markov on its literal state
carrier and has its prescribed parity-dependent transition density. -/
theorem section4General_supplied_native_row_law
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n)
    (D : DiffusionFamily) (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    (hzero : D.IsAdmissibleAt 0) (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    (parameter : ℕ → ℝ) (hrate : StrictMono (gibbsRatePrefix parameter n))
    (hr0 : ∀ i : Fin n, 0 ≤ parameter i.val)
    (hrD : ∀ i : Fin n, D.IsAdmissibleAt (parameter i.val))
    (hYW : ∀ i : Fin n, let b := wideDrift D.a D.b (D.eigenfunction (parameter i.val))
      YamadaWatanabe D.a b ∧ YamadaWatanabe D.a (fun z => deriv D.a z-b z))
    (dualP : ℝ → Time → ℝ → ℝ → ℝ)
    (hdual : ∀ i : Fin n, IsKilledDualDensity D.a
      (wideDrift D.a D.b (D.eigenfunction (parameter i.val))) (dualP (parameter i.val)))
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X W Kplus Kminus : Time → Ω → HalfArray n)
    (hRef : IsReflectedHalfArray P X W Kplus Kminus D.a
      (levelDrift D.a D.b D.eigenfunction (gibbsRatePrefix parameter n)))
    (M : Measure (Row n)) [IsProbabilityMeasure M] (hM : M (positiveChamber n)ᶜ = 0)
    (hLaw : P.map (X 0) = gibbsLaw hn D.a D.b D.eigenfunction (gibbsRatePrefix parameter n) M)
    (k : Level n) :
    ∃ Q : MarkovSemigroup (Row (rowWidth k)),
      HasMarkovLaw P (fun t ω => X t ω k) Q ∧ HasInteriorDensity Q
        (levelDensity D (gibbsRatePrefix parameter n) dualP k) := by
  have hr : 0 ≤ parameter 0 := hr0 ⟨0, hn⟩
  let C := section4General_array_rowCausalMaps D hI hcoef parameter hr0 hrD hYW hRef
    (section4General_array_bottomPrefixReadout hn D hI hcoef parameter hr0 hrD hYW hRef)
  have hBottom : ∃ Q : MarkovSemigroup (Row 1),
      HasMarkovLaw P (section4Row X 0 (halfArrayRow_width_even 0)) Q ∧
      HasInteriorDensity Q (generalConditionedDensity D.eigenfunction D.p (gibbsRatePrefix parameter 1)) := by
    exact ⟨_, section4General_supplied_bottom_row_law hn D hI hcoef hentrance parameter hr
      (hrD ⟨0,hn⟩) (hYW ⟨0,hn⟩).1 hRef⟩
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
      exact section4General_supplied_even_row_law hn D hI hcoef hzero hentrance parameter hrate hr0 hrD hYW dualP hdual P X W Kplus Kminus hRef M hM hLaw C hBottom m hmn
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
    simp only [hθ]
    apply section4Row_law_native X P k
      (fun j => dualConditionedDensity D (dualP (parameter (m+1)))
        (gibbsRatePrefix parameter j) (parameter (m+1))) hwidth
    cases k with
    | mk k hk =>
      change k = 2*m+1 at hm
      subst k
      exact (section4General_supplied_adjacent_history_laws hn D hI hcoef hzero hentrance parameter hrate hr0 hrD hYW dualP hdual P X W Kplus Kminus hRef M hM hLaw C hBottom m hmn).1

/-- The supplied-law part of Proposition 4.17 for the general family,
including all native row densities and the evolved full-array Gibbs law. -/
theorem section4General_supplied_array_law
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n)
    (D : DiffusionFamily) (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    (hzero : D.IsAdmissibleAt 0) (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    (parameter : ℕ → ℝ) (hrate : StrictMono (gibbsRatePrefix parameter n))
    (hr0 : ∀ i : Fin n, 0 ≤ parameter i.val)
    (hrD : ∀ i : Fin n, D.IsAdmissibleAt (parameter i.val))
    (hYW : ∀ i : Fin n, let b := wideDrift D.a D.b (D.eigenfunction (parameter i.val))
      YamadaWatanabe D.a b ∧ YamadaWatanabe D.a (fun z => deriv D.a z-b z))
    (dualP : ℝ → Time → ℝ → ℝ → ℝ)
    (hdual : ∀ i : Fin n, IsKilledDualDensity D.a
      (wideDrift D.a D.b (D.eigenfunction (parameter i.val))) (dualP (parameter i.val)))
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X W Kplus Kminus : Time → Ω → HalfArray n)
    (hRef : IsReflectedHalfArray P X W Kplus Kminus D.a
      (levelDrift D.a D.b D.eigenfunction (gibbsRatePrefix parameter n)))
    (M : Measure (Row n)) [IsProbabilityMeasure M] (hM : M (positiveChamber n)ᶜ = 0)
    (hLaw : P.map (X 0) = gibbsLaw hn D.a D.b D.eigenfunction (gibbsRatePrefix parameter n) M) :
    ∃ (Qtop : MarkovSemigroup (Row n))
        (Q : (k : Level n) → MarkovSemigroup (Row (rowWidth k))),
      HasMarkovLaw P (fun t ω => topRow hn (X t ω)) Qtop ∧
      HasInteriorDensity Qtop
        (generalConditionedDensity D.eigenfunction D.p (gibbsRatePrefix parameter n)) ∧
      (∀ k, HasMarkovLaw P (fun t ω => X t ω k) (Q k) ∧ HasInteriorDensity (Q k)
        (levelDensity D (gibbsRatePrefix parameter n) dualP k)) ∧
      ∀ t, P.map (X t) = gibbsLaw hn D.a D.b D.eigenfunction (gibbsRatePrefix parameter n)
        (M.bind (Qtop.kernel t)) := by
  have hr : 0 ≤ parameter 0 := hr0 ⟨0, hn⟩
  let C := section4General_array_rowCausalMaps D hI hcoef parameter hr0 hrD hYW hRef
    (section4General_array_bottomPrefixReadout hn D hI hcoef parameter hr0 hrD hYW hRef)
  have hBottom : ∃ Q : MarkovSemigroup (Row 1),
      HasMarkovLaw P (section4Row X 0 (halfArrayRow_width_even 0)) Q ∧
      HasInteriorDensity Q (generalConditionedDensity D.eigenfunction D.p (gibbsRatePrefix parameter 1)) := by
    exact ⟨_, section4General_supplied_bottom_row_law hn D hI hcoef hentrance parameter hr
      (hrD ⟨0,hn⟩) (hYW ⟨0,hn⟩).1 hRef⟩
  obtain ⟨Qtop, hMarkov, hDensity, hEvolution⟩ := section4General_supplied_top_and_gibbs_law hn
    D hI hcoef hzero hentrance parameter hrate hr0 hrD hYW dualP hdual P X W Kplus Kminus
    hRef M hM hLaw C hBottom
  choose Q hQ using fun k => section4General_supplied_native_row_law hn D hI hcoef hzero
    hentrance parameter hrate hr0 hrD hYW dualP hdual P X W Kplus Kminus hRef M hM hLaw k
  exact ⟨Qtop, Q, hMarkov, hDensity, hQ, hEvolution⟩

 
theorem section4General_supplied_array_law_of_rate
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n)
    (D : DiffusionFamily) (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    (hzero : D.IsAdmissibleAt 0) (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    (rate : Row n) (hstrict : StrictMono rate) (hr0 : ∀ i, 0 ≤ rate i)
    (hrD : ∀ i, D.IsAdmissibleAt (rate i))
    (hYW : ∀ i, let b := wideDrift D.a D.b (D.eigenfunction (rate i))
      YamadaWatanabe D.a b ∧ YamadaWatanabe D.a (fun z => deriv D.a z-b z))
    (dualP : ℝ → Time → ℝ → ℝ → ℝ)
    (hdual : ∀ i, IsKilledDualDensity D.a
      (wideDrift D.a D.b (D.eigenfunction (rate i))) (dualP (rate i)))
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X W Kplus Kminus : Time → Ω → HalfArray n)
    (hRef : IsReflectedHalfArray P X W Kplus Kminus D.a (levelDrift D.a D.b D.eigenfunction rate))
    (M : Measure (Row n)) [IsProbabilityMeasure M] (hM : M (positiveChamber n)ᶜ = 0)
    (hLaw : P.map (X 0) = gibbsLaw hn D.a D.b D.eigenfunction rate M) :
    ∃ (Qtop : MarkovSemigroup (Row n))
        (Q : (k : Level n) → MarkovSemigroup (Row (rowWidth k))),
      HasMarkovLaw P (fun t ω => topRow hn (X t ω)) Qtop ∧
      HasInteriorDensity Qtop (generalConditionedDensity D.eigenfunction D.p rate) ∧
      (∀ k, HasMarkovLaw P (fun t ω => X t ω k) (Q k) ∧
        HasInteriorDensity (Q k) (levelDensity D rate dualP k)) ∧
      ∀ t, P.map (X t) = gibbsLaw hn D.a D.b D.eigenfunction rate (M.bind (Qtop.kernel t)) := by
  let parameter (k : ℕ) := if hk : k < n then rate ⟨k,hk⟩ else 0
  have hp (i : Fin n) : parameter i.val = rate i := by simp [parameter,i.isLt]
  have hPrefix : gibbsRatePrefix parameter n = rate := by
    funext i
    exact hp i
  have hstrict' : StrictMono (gibbsRatePrefix parameter n) := hPrefix ▸ hstrict
  have hr0' (i : Fin n) : 0 ≤ parameter i.val := hp i ▸ hr0 i
  have hrD' (i : Fin n) : D.IsAdmissibleAt (parameter i.val) := hp i ▸ hrD i
  have hYW' (i : Fin n) :
      let b := wideDrift D.a D.b (D.eigenfunction (parameter i.val))
      YamadaWatanabe D.a b ∧ YamadaWatanabe D.a (fun z => deriv D.a z-b z) := hp i ▸ hYW i
  have hdual' (i : Fin n) : IsKilledDualDensity D.a
      (wideDrift D.a D.b (D.eigenfunction (parameter i.val))) (dualP (parameter i.val)) := hp i ▸ hdual i
  have hRef' : IsReflectedHalfArray P X W Kplus Kminus D.a
      (levelDrift D.a D.b D.eigenfunction (gibbsRatePrefix parameter n)) := hPrefix ▸ hRef
  have hLaw' : P.map (X 0) = gibbsLaw hn D.a D.b D.eigenfunction (gibbsRatePrefix parameter n) M :=
    hPrefix ▸ hLaw
  simpa only [hPrefix] using section4General_supplied_array_law hn D hI hcoef hzero hentrance
    parameter hstrict' hr0' hrD' hYW' dualP hdual' P X W Kplus Kminus hRef' M hM hLaw'

end MatrixBMDrift
