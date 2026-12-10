module

public import MatrixBMDrift.Section4BesqSuppliedLaws

/-! Lift a strictly supported entrance family for the top semigroup to
the full Gibbs array, as in Proposition 5.7. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory

namespace MatrixBMDrift

/-- Only the part of assumption (E) used to evolve the Gibbs law:
the top entrance family has mass one, stays in the strict chamber, and
satisfies the entrance-law consistency. -/
def IsStrictChamberEntranceLaw {n : ℕ}
    (M : Time → Measure (Row n)) (Q : MarkovSemigroup (Row n)) : Prop :=
  ∀ t : Time, 0 < t → IsProbabilityMeasure (M t) ∧ (M t) (positiveChamber n)ᶜ = 0 ∧
    ∀ s : Time, (M t).bind (Q.kernel s) = M (t + s)

/-- A top initial law supported in the strict chamber can use either
version of a semigroup with the specified transition density. -/
theorem chamber_bind_eq_of_same_density {n : ℕ}
    {Q R : MarkovSemigroup (Row n)} {d : Time → Row n → Row n → ℝ}
    (hQ : HasInteriorDensity Q d) (hR : HasInteriorDensity R d)
    {M : Measure (Row n)} (hM : M (positiveChamber n)ᶜ = 0) (s : Time) :
    M.bind (Q.kernel s) = M.bind (R.kernel s) := by
  rcases eq_or_lt_of_le (show 0 ≤ s from bot_le) with hs | hs
  · subst s
    rw [Q.zero, R.zero]
  · ext A hA
    rw [Measure.bind_apply hA (Q.kernel s).aemeasurable,
      Measure.bind_apply hA (R.kernel s).aemeasurable]
    apply lintegral_congr_ae
    have hpos : ∀ᵐ x ∂M, x ∈ positiveChamber n := ae_iff.mpr hM
    filter_upwards [hpos] with x hx
    rw [(hQ x hx s hs).2.2, (hR x hx s hs).2.2]

/-- Proposition 5.7 follows from Proposition 4.17 for general
coefficients and the strictly supported top entrance family. -/
theorem proposition57_of_section4
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hSection4 : section4Statement n (Ω := Ω))
    (hn : 0 < n) (D : DiffusionFamily) (rate : Row n)
    (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients) (hzero : D.IsAdmissibleAt 0)
    (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    (hr : StrictMono rate) (hr0 : ∀ i, 0 ≤ rate i) (hrD : ∀ i, D.IsAdmissibleAt (rate i))
    (hYW : ∀ i, let b := wideDrift D.a D.b (D.eigenfunction (rate i))
      YamadaWatanabe D.a b ∧ YamadaWatanabe D.a (fun x => deriv D.a x - b x))
    (dualP : ℝ → Time → ℝ → ℝ → ℝ)
    (hDual : ∀ i, IsKilledDualDensity D.a (wideDrift D.a D.b (D.eigenfunction (rate i)))
      (dualP (rate i)))
    (M : Time → Measure (Row n)) (Q : MarkovSemigroup (Row n))
    (hQ : HasInteriorDensity Q (generalConditionedDensity D.eigenfunction D.p rate))
    (hE : IsStrictChamberEntranceLaw M Q)
    (P : Measure Ω) (X W LP UP : Time → Ω → HalfArray n)
    (t s : Time) (ht : 0 < t)
    (hInit : P.map (X 0) = gibbsLaw hn D.a D.b D.eigenfunction rate (M t))
    (hRef : IsReflectedHalfArray P X W LP UP D.a (levelDrift D.a D.b D.eigenfunction rate)) :
    P.map (X s) = gibbsLaw hn D.a D.b D.eigenfunction rate (M (t+s)) := by
  obtain ⟨hProb, hSupport, hEvolveTop⟩ := hE t ht
  obtain ⟨_, _, _, hArray⟩ := hSection4 hn D rate hI hcoef hzero hentrance hr hr0 hrD hYW
    dualP hDual (M t) hProb hSupport
  obtain ⟨Qtop, _, _, hDensity, _, hEvolution⟩ := hArray P X W LP UP hInit hRef
  rw [hEvolution s, chamber_bind_eq_of_same_density hDensity hQ hSupport, hEvolveTop s]

/-- The positive-time Gibbs family is well-defined and starts in the
strict array chamber. -/
theorem proposition57_gibbs_probability
    {n : ℕ} (hn : 0 < n) (D : DiffusionFamily)
    (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients) (hzero : D.IsAdmissibleAt 0)
    (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    (rate : Row n) (hr : StrictMono rate) (hr0 : ∀ i, 0 ≤ rate i)
    (hrD : ∀ i, D.IsAdmissibleAt (rate i))
    (M : Time → Measure (Row n)) (Q : MarkovSemigroup (Row n))
    (hE : IsStrictChamberEntranceLaw M Q) (t : Time) (ht : 0 < t) :
    let G := gibbsLaw hn D.a D.b D.eigenfunction rate (M t)
    IsProbabilityMeasure G ∧ G.map (topRow hn) = M t ∧ ∀ᵐ z ∂G, InHalfArray z := by
  obtain ⟨hProb,hSupport,_⟩ := hE t ht
  let : IsProbabilityMeasure (M t) := hProb
  refine ⟨gibbsLaw_isProbabilityMeasure hn D hI hcoef hzero hentrance rate hr hr0 hrD (M t) hSupport,
    gibbsLaw_top_marginal hn D hI hcoef hzero hentrance rate hr hr0 hrD (M t) hSupport, ?_⟩
  let parameter := gibbsParameterExtension rate
  have he : gibbsRatePrefix parameter n = rate := gibbsRatePrefix_parameterExtension rate
  have h0 (i : Fin n) : 0 ≤ parameter i.val := by
    change 0 ≤ gibbsRatePrefix parameter n i
    rw [he]
    exact hr0 i
  have hD (i : Fin n) : D.IsAdmissibleAt (parameter i.val) := by
    change D.IsAdmissibleAt (gibbsRatePrefix parameter n i)
    rw [he]
    exact hrD i
  have h := finiteGibbs_initial_inHalfArray hn D hI hcoef hzero hentrance parameter
    (he.symm ▸ hr) h0 hD
    (gibbsLaw hn D.a D.b D.eigenfunction rate (M t)) (fun _ => id) measurable_id (M t)
    (by rw [he, Measure.map_id])
  exact h

end MatrixBMDrift
