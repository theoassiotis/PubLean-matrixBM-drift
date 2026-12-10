module

public import MatrixBMDrift.Section4BesqSuppliedAdjacent
public import MatrixBMDrift.Section4AlternatingPosteriors
import MatrixBMDrift.Section4GibbsEvolution

/-! Induct over the actual even and odd rows of a supplied wide BESQ
array, using the original-space pair laws at each adjoining step. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory
open InterlacingDiffusions.Multilevel

namespace MatrixBMDrift

section Supplied

variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n) {ν : ℝ} (hν : 0 ≤ ν)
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
    (C : ∀ t, RowCausalMaps P (halfArrayRowProcess X) (halfArrayDriverPath W) t (2*n-2))
    (hBottom : ∃ Q : MarkovSemigroup (Row 1),
      HasMarkovLaw P (section4Row X 0 (halfArrayRow_width_even 0)) Q ∧
      HasInteriorDensity Q (generalConditionedDensity D.eigenfunction D.p (gibbsRatePrefix parameter 1)))

include hn hν D hI hcoef hzero hentrance ha hb hp hψ parameter hrate hr0 hrD P X W Kplus Kminus
  hRef M hM hLaw C hBottom in
/-- Every even row inherits its prescribed primal law via an equal
step to the odd row followed by the unequal step to the next even row. -/
theorem wideBesq_supplied_even_row_law (m : ℕ) (hm : m < n) :
    ∃ Q : MarkovSemigroup (Row (m+1)),
      HasMarkovLaw P (section4Row X (2*m) (halfArrayRow_width_even m)) Q ∧
      HasInteriorDensity Q
        (generalConditionedDensity D.eigenfunction D.p (gibbsRatePrefix parameter (m+1))) := by
  induction m with
  | zero => exact hBottom
  | succ m ih =>
    obtain ⟨L, hL, hLD⟩ := ih (Nat.lt_of_succ_lt hm)
    obtain ⟨hProjection, _⟩ := wideBesq_supplied_even_adjacent_law hn hν D hI hcoef hzero
      hentrance ha hb hp hψ parameter hrate hr0 hrD P X W Kplus Kminus hRef M hM hLaw C m hm L hL hLD
    obtain ⟨Q, hQD, hQ, _, _, _⟩ := hProjection
    obtain ⟨hProjection', _⟩ := wideBesq_supplied_odd_adjacent_law hn hν D hI hcoef hzero
      hentrance ha hb hp hψ parameter hrate hr0 hrD P X W Kplus Kminus hRef M hM hLaw C m hm Q hQ hQD
    obtain ⟨R, hRD, hR, _, _, _⟩ := hProjection'
    exact ⟨R, hR, hRD⟩

include hn hν D hI hcoef hzero hentrance ha hb hp hψ parameter hrate hr0 hrD P X W Kplus Kminus
  hRef M hM hLaw C hBottom in
/-- Every odd row has its prescribed dual density and the actual two
adjacent history laws are available at all finite levels. -/
theorem wideBesq_supplied_adjacent_history_laws (m : ℕ) (hm : m+1 < n) :
    (∃ Q : MarkovSemigroup (Row (m+1)),
      HasMarkovLaw P (section4Row X (2*m+1) (halfArrayRow_width_odd m)) Q ∧
      HasInteriorDensity Q
        (dualConditionedDensity D (wideBesqKilledDualDensity hν (hr0 ⟨m+1, hm⟩))
          (gibbsRatePrefix parameter (m+1)) (parameter (m+1)))) ∧
    HasTwoLevelHistoryLaw P
      (section4Row X (2*m) (halfArrayRow_width_even m))
      (section4Row X (2*m+1) (halfArrayRow_width_odd m))
      (equalLevelLink D (gibbsRatePrefix parameter (m+1)) (parameter (m+1))) ∧
    HasTwoLevelHistoryLaw P
      (section4Row X (2*m+1) (halfArrayRow_width_odd m))
      (section4Row X (2*m+2) (halfArrayRow_width_even (m+1)))
      (unequalLevelLink D (gibbsRatePrefix parameter (m+1)) (parameter (m+1))) := by
  obtain ⟨L, hL, hLD⟩ := wideBesq_supplied_even_row_law hn hν D hI hcoef hzero
    hentrance ha hb hp hψ parameter hrate hr0 hrD P X W Kplus Kminus hRef M hM hLaw C hBottom m (by omega)
  obtain ⟨hProjection, hEqual⟩ := wideBesq_supplied_even_adjacent_law hn hν D hI hcoef hzero
    hentrance ha hb hp hψ parameter hrate hr0 hrD P X W Kplus Kminus hRef M hM hLaw C m hm L hL hLD
  obtain ⟨Q, hQD, hQ, _, _, _⟩ := hProjection
  obtain ⟨_, hUnequal⟩ := wideBesq_supplied_odd_adjacent_law hn hν D hI hcoef hzero
    hentrance ha hb hp hψ parameter hrate hr0 hrD P X W Kplus Kminus hRef M hM hLaw C m hm Q hQ hQD
  exact ⟨⟨Q, hQ, hQD⟩, hEqual, hUnequal⟩

include hn hν D hI hcoef hzero hentrance ha hb hp hψ parameter hrate hr0 hrD P X W Kplus Kminus
  hRef M hM hLaw C hBottom in
omit [IsProbabilityMeasure P] in
/-- The full supplied array has the literal Gibbs posterior given the
entire observed top history. The scalar bottom law is the induction base. -/
theorem wideBesq_supplied_array_history_posterior (t : Time) :
    HasCondDistrib (X t) (rowHistory (halfArrayRowProcess X) t (2*n-2))
      ((finiteGibbsArrayKernel hn D hI hcoef hzero hentrance parameter hrate hr0 hrD).comap
        (fun p : Iic t → HalfArrayRow (2*n-2) => halfArrayTopRowEquiv hn (p ⟨t, le_rfl⟩))
        ((halfArrayTopRowEquiv hn).measurable.comp (measurable_pi_apply _))) P := by
  have hSup := hRef
  obtain ⟨_, _, _, _, _, _, _, hGeom, _⟩ := hSup
  have hHist (m : ℕ) (hm : m+1 < n) := wideBesq_supplied_adjacent_history_laws hn hν D hI hcoef hzero
    hentrance ha hb hp hψ parameter hrate hr0 hrD P X W Kplus Kminus hRef M hM hLaw C hBottom m hm
  apply finiteGibbs_hasCondDistrib_of_reflected_rowCausalMaps hn D hI hcoef hzero hentrance
    parameter hrate hr0 hrD P X W Kplus Kminus _ _ hRef M hM hLaw t (C t)
  apply finiteGibbs_adjacent_posteriors_of_parity D hI hcoef hzero hentrance parameter
    hrate hr0 hrD P X
  · intro m hm
    exact ⟨hGeom.mono (fun ω h s => (section4_equal_geometry X hm s ω (h.1 s)).2.1),
      (hHist m hm).2.1⟩
  · intro m hm
    exact ⟨hGeom.mono (fun ω h s => (section4_unequal_geometry X hm s ω (h.1 s)).2.1),
      (hHist m hm).2.2⟩

include hn hν D hI hcoef hzero hentrance ha hb hp hψ parameter hrate hr0 hrD P X W Kplus Kminus
  hRef M hM hLaw C hBottom in
/-- The supplied top row has the primal determinant density, and the
one-time array law equals the paper's Gibbs law at the evolved top marginal. -/
theorem wideBesq_supplied_top_and_gibbs_law :
    ∃ Q : MarkovSemigroup (Row n),
      HasMarkovLaw P (fun t ω => topRow hn (X t ω)) Q ∧
      HasInteriorDensity Q
        (generalConditionedDensity D.eigenfunction D.p (gibbsRatePrefix parameter n)) ∧
      ∀ t, P.map (X t) = gibbsLaw hn D.a D.b D.eigenfunction (gibbsRatePrefix parameter n)
        (M.bind (Q.kernel t)) := by
  have hTop : ∃ Q : MarkovSemigroup (Row n),
      HasMarkovLaw P (fun t ω => topRow hn (X t ω)) Q ∧
      HasInteriorDensity Q
        (generalConditionedDensity D.eigenfunction D.p (gibbsRatePrefix parameter n)) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n-1, by omega⟩
    obtain ⟨Q, hMarkov, hDensity⟩ := wideBesq_supplied_even_row_law hn hν D hI hcoef hzero
      hentrance ha hb hp hψ parameter hrate hr0 hrD P X W Kplus Kminus hRef M hM hLaw C hBottom m (by omega)
    refine ⟨Q, ?_, hDensity⟩
    have hRow : section4Row X (2*m) (halfArrayRow_width_even m) =
        fun t ω => topRow hn (X t ω) := by
      funext t ω i
      rw [section4Row_eq_arrayAt X (by omega)]
      have hlevel : 2*m = 2*(m+1)-2 := by omega
      rw [hlevel]
      have hk : 2*(m+1)-2 < 2*(m+1)-1 := by omega
      have hi : i.val < rowWidth (⟨2*(m+1)-2,hk⟩ : Level (m+1)) := by
        change i.val < rowWidth (topLevel hn)
        rw [rowWidth_top]
        exact i.isLt
      simp only [arrayAt, dite_eq_left hk, dite_eq_left hi, topRow, topLevel]
      rfl
    exact hRow ▸ hMarkov
  obtain ⟨Q, hMarkov, hDensity⟩ := hTop
  have hSup := hRef
  obtain ⟨_, hW, hX₀, _, _, _, hAdapt, _, _⟩ := hSup
  have hX (t : Time) : Measurable (X t) := (hAdapt t).1.mono
    (sup_le (naturalPast_le W hW t) hX₀.comap_le) le_rfl
  refine ⟨Q, hMarkov, hDensity, fun t => ?_⟩
  apply section4_map_eq_evolved_gibbs hn D hI hcoef hzero hentrance
    parameter hrate hr0 hrD M hM P X hX Q hLaw hMarkov hDensity t
  exact wideBesq_supplied_array_history_posterior hn hν D hI hcoef hzero hentrance
    ha hb hp hψ parameter hrate hr0 hrD P X W Kplus Kminus hRef M hM hLaw C hBottom t

end Supplied

end MatrixBMDrift
