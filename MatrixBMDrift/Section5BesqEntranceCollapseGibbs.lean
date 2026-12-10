module

public import MatrixBMDrift.Section5BesqEntranceCollapseTransport
public import MatrixBMDrift.Section5Entrance
public import MatrixBMDrift.BesqTheorem17

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators
namespace MatrixBMDrift

/-- The exact positive-time Gibbs entrance laws in Proposition 5.7. -/
def besqZeroEntranceGibbs {n : ℕ} (hn : 0 < n) (δ : ℝ) (μ : ClosedChamber n)
    (t : Time) : Measure (HalfArray n) :=
  gibbsLaw hn (fun z => 2*z) (fun _ => δ) (besselPhi (δ/2-1))
    (fun i => μ.val i/2) (wideBesqZeroEntranceMeasure (δ/2-1) μ t)

theorem besqZeroEntranceGibbs_probability_top_support {n : ℕ} (hn : 0 < n)
    (δ : ℝ) (hδ : 2 ≤ δ) (μ : ClosedChamber n) (hμ : StrictMono μ.val)
    {t : Time} (ht : 0 < t) :
    IsProbabilityMeasure (besqZeroEntranceGibbs hn δ μ t) ∧
      (besqZeroEntranceGibbs hn δ μ t).map (topRow hn) = wideBesqZeroEntranceMeasure (δ/2-1) μ t ∧
      ∀ᵐ z ∂besqZeroEntranceGibbs hn δ μ t, InHalfArray z := by
  obtain ⟨Q,hQ,hE,_⟩ := lemma59_besq_zero_entrance δ hδ μ hμ
  obtain ⟨D,hI,ha,hb,hp,hψ,hD⟩ := exists_besq_admissibleInteriorDiffusionFamily δ hδ
  have hν : 0 ≤ δ/2-1 := by linarith
  have hentrance : EntranceZeroNaturalInfinity D.a D.b := by
    rw [ha,hb]
    convert entranceZeroNaturalInfinity_bessel hν using 1
    funext z
    ring
  let rate : Row n := fun i => μ.val i/2
  have hr : StrictMono rate := hμ.div_const (by norm_num)
  have hr0 (i : Fin n) : 0 ≤ rate i := div_nonneg (μ.property.1 i) (by norm_num)
  have h := proposition57_gibbs_probability hn D hI hD.1 (hD.2 0 le_rfl) hentrance
    rate hr hr0 (fun i => hD.2 _ (hr0 i)) (wideBesqZeroEntranceMeasure (δ/2-1) μ) Q hE t ht
  dsimp only at h
  rw [ha,hb,hψ] at h
  exact h

/-- Extend the positive-time Gibbs laws at zero by the point mass on
the zero array. This definition asserts only a family of one-time laws. -/
def besqZeroEntranceGibbsProbability {n : ℕ} (hn : 0 < n) (δ : ℝ) (hδ : 2 ≤ δ)
    (μ : ClosedChamber n) (hμ : StrictMono μ.val) (t : Time) : ProbabilityMeasure (HalfArray n) :=
  if ht : 0 < t then ⟨besqZeroEntranceGibbs hn δ μ t,
    (besqZeroEntranceGibbs_probability_top_support hn δ hδ μ hμ ht).1⟩ else
      ⟨Measure.dirac 0,inferInstance⟩

/-- Every positive-time BESQ Gibbs entrance family converges weakly to
the zero half-array. This holds for every δ≥2 and permits the smallest
spectral parameter to vanish. -/
theorem tendsto_besqZeroEntranceGibbsProbability_zero {n : ℕ} (hn : 0 < n)
    (δ : ℝ) (hδ : 2 ≤ δ) (μ : ClosedChamber n) (hμ : StrictMono μ.val) :
    Tendsto (besqZeroEntranceGibbsProbability hn δ hδ μ hμ) (𝓝[>] 0)
      (𝓝 (⟨Measure.dirac (0 : HalfArray n),inferInstance⟩ : ProbabilityMeasure (HalfArray n))) := by
  have hν : 0 ≤ δ/2-1 := by linarith
  apply tendsto_dirac_zero_of_norm_le_map
    (besqZeroEntranceGibbsProbability hn δ hδ μ hμ)
    (wideBesqZeroEntranceProbability hν μ hμ) (topRow hn) (measurable_topRow hn)
  · intro t
    by_cases ht : 0 < t
    · simpa only [besqZeroEntranceGibbsProbability,wideBesqZeroEntranceProbability,
        dite_eq_left ht,ProbabilityMeasure.coe_mk] using
        (besqZeroEntranceGibbs_probability_top_support hn δ hδ μ hμ ht).2.1
    · simp only [besqZeroEntranceGibbsProbability,wideBesqZeroEntranceProbability,
        dite_eq_right ht,ProbabilityMeasure.coe_mk]
      rw [Measure.map_dirac (0 : HalfArray n)]
      congr 1
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    simp only [besqZeroEntranceGibbsProbability,dite_eq_left ht',ProbabilityMeasure.coe_mk]
    filter_upwards [(besqZeroEntranceGibbs_probability_top_support hn δ hδ μ hμ ht').2.2]
      with z hz
    exact norm_halfArray_le_norm_topRow hn hz
  · exact tendsto_wideBesqZeroEntranceProbability_zero hν μ hμ

end MatrixBMDrift
