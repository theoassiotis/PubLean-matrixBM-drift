module
public import MatrixBMDrift.AppendixAGlobalChartSystem

/-! # A consistent same-basis compact exhaustion of equation (50) -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators
open LaguerreGeneral.Internal
namespace MatrixBMDrift

lemma appendix_boundedExit_mono {Ω : Type*} (f g : Time → Ω → ℝ) (T U : Time) (ω : Ω)
    (hTU : T ≤ U) (hfg : ∀ s, f s ω ≤ g s ω) :
    boundedClosedExitTime f T ω ≤ boundedClosedExitTime g U ω := by
  apply le_csInf ⟨U,Or.inr (mem_singleton U)⟩
  intro s hs
  rcases hs with hs | hs
  · by_cases hsT : s ≤ T
    · exact csInf_le ⟨0,fun _ _ => bot_le⟩ (Or.inl ⟨hsT,(hfg s).trans hs.2⟩)
    · exact (boundedClosedExitTime_le f T ω).trans (le_of_not_ge hsT)
  · exact ((boundedClosedExitTime_le f T ω).trans hTU).trans_eq (mem_singleton_iff.mp hs).symm

lemma appendixCompactExit_mono {Ω : Type*} {n : ℕ} (K L : Set (Row n))
    (hKL : K ⊆ L) (hLc : Lᶜ.Nonempty) (Y : Time → Ω → Row n) (T U : Time)
    (hTU : T ≤ U) (ω : Ω) : appendixCompactExit K Y T ω ≤ appendixCompactExit L Y U ω :=
  appendix_boundedExit_mono _ _ T U ω hTU (fun _ =>
    Metric.infDist_le_infDist_of_subset (compl_subset_compl.mpr hKL) hLc)

lemma appendixCompactChart_compl_nonempty {n : ℕ} (hn : 0 < n) (k : ℕ) :
    (appendixCompactChart n k)ᶜ.Nonempty := by
  refine ⟨fun _ => 0,?_⟩
  intro h
  have hp : 0 < 1/((k:ℝ)+1) := by positivity
  exact (not_lt_of_ge (h.1 ⟨0,hn⟩).1) hp

/-- All compact systems live on the original Brownian basis. Their stopped
paths are consistent simultaneously in the exhaustion index, and their genuine
raw exit clocks increase. No infinite-lifetime assertion is included. -/
theorem DiffusionFamily.IsAdmissible.exists_appendix_consistent_exhaustion
    {D : DiffusionFamily} (hD : D.IsAdmissible) (hI : D.interval = Ioi 0)
    (hentrance : EntranceZeroNaturalInfinity D.a D.b) {n : ℕ} (hn : 0 < n) (rate : Row n)
    (horder : StrictMono rate) (hr : ∀ i, 0 ≤ rate i) (x : Row n) (hx : x ∈ positiveChamber n)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    (B : Fin n → Time → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration Time mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P) :
    ∃ k₀ : ℕ, ∃ S : ∀ k : ℕ, AppendixChartSystem B hB ℱ hBa hind
      (appendixSingularDrift D rate) (@appendixDiffusionCoefficient D n)
      (appendixCompactChart n (k₀+k)) (fun _ => x),
      (∀ k, x ∈ appendixCompactChart n (k₀+k)) ∧
      ∀ᵐ ω ∂P, ∀ k l : ℕ, k ≤ l →
        appendixCompactExit (appendixCompactChart n (k₀+k)) (S k).Y (k+1) ω ≤
          appendixCompactExit (appendixCompactChart n (k₀+l)) (S l).Y (l+1) ω ∧
        ∀ t ≤ appendixCompactExit (appendixCompactChart n (k₀+k)) (S k).Y (k+1) ω,
          (S k).Y t ω = (S l).Y t ω := by
  obtain ⟨k₀,hk₀⟩ := (eventually_mem_appendixCompactChart x hx).exists
  have hstart (k : ℕ) : x ∈ appendixCompactChart n (k₀+k) :=
    monotone_appendixCompactChart n (Nat.le_add_right k₀ k) hk₀
  have hS (k : ℕ) := hD.nonempty_appendixChartSystem rate hr
    (appendixCompactChart n (k₀+k)) (isCompact_appendixCompactChart n (k₀+k))
    (convex_appendixCompactChart n (k₀+k))
    ((appendixCompactChart_subset_positiveChamber n (k₀+k)).trans
      (hD.positiveChamber_subset_appendixRegularDomain hI hentrance rate horder hr))
    P B hB ℱ hBa hind (fun _ => x) stronglyMeasurable_const (ae_of_all _ (fun _ => hstart k))
  let S := fun k => Classical.choice (hS k)
  refine ⟨k₀,S,hstart,?_⟩
  have he (k l : ℕ) : ∀ᵐ ω ∂P, k ≤ l →
      appendixCompactExit (appendixCompactChart n (k₀+k)) (S k).Y (k+1) ω =
        appendixCompactExit (appendixCompactChart n (k₀+k)) (S l).Y (k+1) ω ∧
      ∀ t ≤ appendixCompactExit (appendixCompactChart n (k₀+k)) (S k).Y (k+1) ω,
        (S k).Y t ω = (S l).Y t ω := by
    by_cases hkl : k ≤ l
    · exact ((S k).nested_consistency (S l) (isCompact_appendixCompactChart n (k₀+k))
        (monotone_appendixCompactChart n (Nat.add_le_add_left hkl k₀))
        (ae_of_all _ (fun _ => hstart k)) (k+1)).mono (fun _ h _ => h)
    · exact ae_of_all _ (fun _ h => (hkl h).elim)
  filter_upwards [ae_all_iff.mpr (fun k => ae_all_iff.mpr (he k))] with ω hω k l hkl
  refine ⟨?_,(hω k l hkl).2⟩
  rw [(hω k l hkl).1]
  exact appendixCompactExit_mono _ _ (monotone_appendixCompactChart n (Nat.add_le_add_left hkl k₀))
    (appendixCompactChart_compl_nonempty hn (k₀+l)) (S l).Y (k+1) (l+1)
    (by exact_mod_cast Nat.add_le_add_right hkl 1) ω

end MatrixBMDrift
