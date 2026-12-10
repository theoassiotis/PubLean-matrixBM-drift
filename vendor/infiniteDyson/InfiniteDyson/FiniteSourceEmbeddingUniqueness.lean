module

public import InfiniteDyson.ClosedDysonSpatialTruncation

/-! Finite-source encoding independence, including the exact closed cutoff. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal BigOperators Topology Classical
namespace InfiniteDyson

/-- Any two finite encodings with identical root measure, prescribed linear
coordinate and zero defect have the same literal fixed-contour kernel.
Multiplicity and zero roots are allowed. -/
theorem ExtendedInitial.extendedKernel_eq_of_finite_source_embeddings
    {b : ℝ} (v w : ExtendedInitial b) (hb : 0 < b) (η : Configuration)
    (hfin : IsFiniteMeasure η.mass) (r : ℝ)
    (hv : v.IsEmbedding η.mass r) (hw : w.IsEmbedding η.mass r) :
    extendedKernel v = extendedKernel w := by
  let : IsFiniteMeasure η.mass := hfin
  obtain ⟨z, hNat⟩ := v.exists_naturalData_of_finite_source hb η hfin r hv
  obtain ⟨hp, hn⟩ := v.eventually_zero_of_rootMeasure_univ_lt_top (by
    rw [hv.1]
    exact measure_lt_top η.mass univ)
  let ι := FiniteRootArrayIndex v hp hn
  let e := (Fintype.equivFin ι).symm
  let a : Fin (Fintype.card ι) → ℝ := fun j => v.finiteRootBasePoint hp hn (e j)
  have hm : η.mass = ∑ j, Measure.dirac (a j) := by
    calc
      _ = v.rootMeasure := hv.1.symm
      _ = ∑ i : ι, Measure.dirac (v.finiteRootBasePoint hp hn i) :=
        v.rootMeasure_eq_sum_finiteRootBasePoint hp hn
      _ = _ := (Equiv.sum_comp e (fun i : ι => Measure.dirac (v.finiteRootBasePoint hp hn i))).symm
  exact (extendedKernel_eq_of_finite_embedding z η hNat a hm v r hv).trans
    (extendedKernel_eq_of_finite_embedding z η hNat a hm w r hw).symm

/-- Their determinantal laws agree at every nonnegative admissible source
time, namely all strictly positive times for these zero-defect embeddings. -/
theorem Determinantal.sameLawOn_of_finite_source_embeddings
    {b : ℝ} (v w : ExtendedInitial b) (hb : 0 < b) (η : Configuration)
    (hfin : IsFiniteMeasure η.mass) (r : ℝ)
    (hv : v.IsEmbedding η.mass r) (hw : w.IsEmbedding η.mass r)
    {P Q : ConfigurationLaw}
    (hP : Determinantal v.times P (extendedKernel v))
    (hQ : Determinantal w.times Q (extendedKernel w)) : SameLawOn (Ioi 0) P Q := by
  have htv : v.times = Ioi 0 := by ext t; simp [ExtendedInitial.times, hv.2.2]
  have htw : w.times = Ioi 0 := by ext t; simp [ExtendedInitial.times, hw.2.2]
  have hK := v.extendedKernel_eq_of_finite_source_embeddings w hb η hfin r hv hw
  rw [htv] at hP
  rw [htw, ← hK] at hQ
  exact hP.sameLawOn hQ

/-- The chosen open-radius representative of the closed truncation has the
same kernel as every prescribed-r encoding of the literal closed root measure. -/
theorem ExtendedInitial.extendedKernel_closedSpatialTruncate_eq
    {b : ℝ} (u : ExtendedInitial b) (hb : 0 < b) (L : ℝ) (hL : b < L)
    (w : ExtendedInitial b)
    (hw : w.IsEmbedding (u.rootMeasure.restrict (Icc (-L) L)) u.gamma1) :
    extendedKernel (u.closedSpatialTruncate hb L hL) = extendedKernel w := by
  let v := u.closedSpatialTruncate hb L hL
  have hfin : IsFiniteMeasure v.rootConfiguration.mass := by
    rw [ExtendedInitial.rootConfiguration_mass]
    exact u.closedSpatialTruncate_finite_rootMeasure hb L hL
  have hv : v.IsEmbedding v.rootConfiguration.mass u.gamma1 := by
    rw [ExtendedInitial.rootConfiguration_mass]
    exact ⟨rfl, rfl, u.closedSpatialTruncate_gamma2 hb L hL⟩
  have hw' : w.IsEmbedding v.rootConfiguration.mass u.gamma1 := by
    rw [ExtendedInitial.rootConfiguration_mass]
    change w.IsEmbedding (u.closedSpatialTruncate hb L hL).rootMeasure u.gamma1
    rw [u.closedSpatialTruncate_rootMeasure hb L hL]
    exact hw
  exact v.extendedKernel_eq_of_finite_source_embeddings w hb v.rootConfiguration hfin u.gamma1 hv hw'

end InfiniteDyson
