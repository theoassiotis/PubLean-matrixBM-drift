module

public import MatrixBMDrift.BesqInteriorConditioning
public import MatrixBMDrift.GibbsNormalization
import MatrixBMDrift.WideBesselCoefficients

@[expose] public section

open Filter MeasureTheory Set

namespace MatrixBMDrift

private lemma besq_entrance_of_coefficients {D : DiffusionFamily} {δ : ℝ} (hδ : 2 ≤ δ)
    (ha : D.a = (fun z => 2*z)) (hb : D.b = (fun _ => δ)) :
    EntranceZeroNaturalInfinity D.a D.b := by
  have hν : 0 ≤ δ / 2 - 1 := by linarith
  rw [ha, hb]
  have he : (fun _ : ℝ => 2 * (δ / 2 - 1 + 1)) = (fun _ => δ) := by
    funext z
    ring
  rw [← he]
  exact entranceZeroNaturalInfinity_bessel hν

/-- The literal BESQ Gibbs initial measure in Theorem 1.7 has mass one
and top marginal `M`. The smallest drift parameter may be zero. -/
theorem besqGibbs_isProbabilityMeasure_and_top_marginal {n : ℕ}
    (hn : 0 < n) (δ : ℝ) (hδ : 2 ≤ δ) (μ : ClosedChamber n) (hμ : StrictMono μ.val)
    (M : Measure (Row n)) [IsProbabilityMeasure M] (hM : M (positiveChamber n)ᶜ = 0) :
    let G := gibbsLaw hn (fun z => 2*z) (fun _ => δ) (besselPhi (δ / 2 - 1))
      (fun i => μ.val i / 2) M
    IsProbabilityMeasure G ∧ G.map (topRow hn) = M := by
  obtain ⟨D, hI, ha, hb, _, hψ, hD⟩ := exists_besq_admissibleInteriorDiffusionFamily δ hδ
  have hentrance := besq_entrance_of_coefficients hδ ha hb
  let rate : Row n := fun i => μ.val i / 2
  have hrate : StrictMono rate := hμ.div_const (by norm_num)
  have hr0 (i : Fin n) : 0 ≤ rate i := div_nonneg (μ.property.1 i) (by norm_num)
  have hrD (i : Fin n) : D.IsAdmissibleAt (rate i) := hD.2 _ (hr0 i)
  change IsProbabilityMeasure (gibbsLaw hn (fun z => 2*z) (fun _ => δ)
    (besselPhi (δ / 2 - 1)) rate M) ∧ _
  rw [← ha, ← hb, ← hψ]
  exact ⟨gibbsLaw_isProbabilityMeasure hn D hI hD.1 (hD.2 0 le_rfl)
      hentrance rate hrate hr0 hrD M hM,
    gibbsLaw_top_marginal hn D hI hD.1 (hD.2 0 le_rfl)
      hentrance rate hrate hr0 hrD M hM⟩

/-- The initial top-row assertion of Theorem 1.7 follows directly from
the supplied initial array law. -/
theorem theorem17_initial_top_marginal {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (hn : 0 < n) (δ : ℝ) (hδ : 2 ≤ δ) (μ : ClosedChamber n) (hμ : StrictMono μ.val)
    (M : Measure (Row n)) [IsProbabilityMeasure M] (hM : M (positiveChamber n)ᶜ = 0)
    (P : Measure Ω) (X₀ : Ω → HalfArray n) (hX₀ : Measurable X₀)
    (hInit : P.map X₀ = gibbsLaw hn (fun z => 2*z) (fun _ => δ) (besselPhi (δ / 2 - 1))
      (fun i => μ.val i / 2) M) :
    P.map (fun ω => topRow hn (X₀ ω)) = M := by
  change P.map (topRow hn ∘ X₀) = M
  rw [← Measure.map_map (measurable_topRow hn) hX₀, hInit]
  exact (besqGibbs_isProbabilityMeasure_and_top_marginal hn δ hδ μ hμ M hM).2

/-- Specialization of the exact Section 4 array law to Theorem 1.7.
The two remaining inputs are the general reflected array law and the
absorbed dual scalar laws at nonnegative BESQ rates. -/
theorem theorem17_of_section4_and_killedDual {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (hSection4 : section4Statement n (Ω := Ω))
    (hDual : ∀ δ r : ℝ, 2 ≤ δ → 0 ≤ r →
      ∃ p : Time → ℝ → ℝ → ℝ,
        IsKilledDualDensity (fun z => 2*z)
          (wideDrift (fun z => 2*z) (fun _ => δ) (besselPhi (δ / 2 - 1) r)) p) :
    theorem17Statement n (Ω := Ω) := by
  classical
  intro hn δ μ hδ hμ
  dsimp only
  intro M P X W Kplus Kminus hMprob hM hInit hReflected
  obtain ⟨D, hI, ha, hb, hp, hψ, hD⟩ := exists_besq_admissibleInteriorDiffusionFamily δ hδ
  have hν : 0 ≤ δ / 2 - 1 := by linarith
  have hdim : 2 * (δ / 2 - 1 + 1) = δ := by ring
  let rate : Row n := fun i => μ.val i / 2
  have hrate : StrictMono rate := hμ.div_const (by norm_num)
  have hr0 (i : Fin n) : 0 ≤ rate i := div_nonneg (μ.property.1 i) (by norm_num)
  have hrD (i : Fin n) : D.IsAdmissibleAt (rate i) := hD.2 _ (hr0 i)
  have hYW (i : Fin n) :
      YamadaWatanabe D.a (wideDrift D.a D.b (D.eigenfunction (rate i))) ∧
      YamadaWatanabe D.a (fun z => deriv D.a z -
        wideDrift D.a D.b (D.eigenfunction (rate i)) z) := by
    rw [ha, hb, hψ]
    simpa only [hdim] using yamadaWatanabe_wideBessel hν (hr0 i)
  let dualP (r : ℝ) : Time → ℝ → ℝ → ℝ :=
    if h : 0 ≤ r then (hDual δ r hδ h).choose else 0
  have hDP (i : Fin n) :
      IsKilledDualDensity D.a (wideDrift D.a D.b (D.eigenfunction (rate i)))
        (dualP (rate i)) := by
    rw [ha, hb, hψ]
    simpa only [dualP, dite_eq_left (hr0 i)] using (hDual δ (rate i) hδ (hr0 i)).choose_spec
  have hG := hSection4 hn D rate hI hD.1 (hD.2 0 le_rfl)
    (besq_entrance_of_coefficients hδ ha hb) hrate hr0 hrD hYW dualP hDP M hMprob hM
  have hInit' : P.map (X 0) = gibbsLaw hn D.a D.b D.eigenfunction rate M := by
    simpa only [ha, hb, hψ] using hInit
  have hReflected' :
      IsReflectedHalfArray P X W Kplus Kminus D.a (levelDrift D.a D.b D.eigenfunction rate) := by
    simpa only [ha, hb, hψ] using hReflected
  obtain ⟨Qtop, _, hMarkov, hDensity, _⟩ :=
    hG.2.2.2 P X W Kplus Kminus hInit' hReflected'
  have := hMprob
  refine ⟨Qtop, theorem17_initial_top_marginal hn δ hδ μ hμ M hM P (X 0)
    hReflected.2.2.1 hInit, hMarkov, ?_⟩
  intro x hx t ht
  apply (hDensity x hx t ht).congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_positiveChamber n)] with y hy
  rw [hp, hψ]
  exact generalConditionedDensity_besq_eq_driftSpectralDensity hν μ hμ t hx hy

end MatrixBMDrift
