module

public import InfiniteDyson.FiniteDysonSourceRepresentation
public import InfiniteDyson.ConfigurationAffineLaw
public import InfiniteDyson.FiniteNaturalDysonEntrance

/-! Assumption-explicit determinantal-law bridge for the finite source
representation. The only finite kernel-identification input is the named
simple finite natural Dyson input. Relative drift uses Proposition 3.10. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Function
open InterlacingDiffusions
open scoped NNReal ENNReal BigOperators Topology

namespace InfiniteDyson

/-- At zero defect, Proposition 3.10 is a constant-drift spatial translation
and its nonzero Gaussian gauge. -/
theorem extendedKernel_withScalars_zero_drift {b : ℝ} (v : ExtendedInitial b)
    (r : ℝ) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x y : ℝ) :
    extendedKernel (v.withScalars r 0 (by positivity)) s x t y =
      (affineGauge r 0 t y / affineGauge r 0 s x) *
        extendedKernel (v.withScalars 0 0 (by positivity)) s (x + r * s) t (y + r * t) := by
  have hs' : s ∈ (v.withScalars r 0 (by positivity)).times := by
    simpa only [ExtendedInitial.times, ExtendedInitial.gamma2_withScalars, zero_mul, Set.mem_ofPred_eq] using
      (show 0 < s ∧ (0 : ℝ) < 1 from ⟨hs, by norm_num⟩)
  have ht' : t ∈ (v.withScalars r 0 (by positivity)).times := by
    simpa only [ExtendedInitial.times, ExtendedInitial.gamma2_withScalars, zero_mul, Set.mem_ofPred_eq] using
      (show 0 < t ∧ (0 : ℝ) < 1 from ⟨ht, by norm_num⟩)
  have h := extendedKernel_affine (v.withScalars r 0 (by positivity)) hs' ht' x y
  have hbase : (v.withScalars r 0 (by positivity)).withScalars 0 0 (by positivity) =
      v.withScalars 0 0 (by positivity) := rfl
  simpa only [ExtendedInitial.gamma2_withScalars, show (v.withScalars r 0 (by positivity)).gamma1 = r from rfl,
    hbase, affineKernelFactor, affineTimeFactor, zero_mul, sub_zero, Real.sqrt_one, Complex.ofReal_one,
    mul_one, affineTime, affineSpace, div_one] using h

/-- The Gaussian drift gauges compose with precisely the shifted spatial
argument required for a relative change of reciprocal parameter. -/
theorem affineGauge_zero_drift_add (p c t y : ℝ) :
    affineGauge (p + c) 0 t y = affineGauge c 0 t y * affineGauge p 0 t (y + c * t) := by
  unfold affineGauge
  rw [← Complex.exp_add]
  congr 1
  simp only [affineGaugeExponent, affineTimeFactor, zero_mul, zero_div, sub_zero]
  push_cast
  ring

/-- Relative zero-defect kernel translation: the baseline natural reciprocal
parameter is subtracted from the prescribed parameter. -/
theorem extendedKernel_relative_zero_drift {b : ℝ} (v : ExtendedInitial b)
    (hg2 : v.gamma2 = 0) (r : ℝ) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x y : ℝ) :
    extendedKernel (v.withScalars r 0 (by positivity)) s x t y =
      (affineGauge (r - v.gamma1) 0 t y / affineGauge (r - v.gamma1) 0 s x) *
        extendedKernel v s (x + (r - v.gamma1) * s) t (y + (r - v.gamma1) * t) := by
  have hv : v.withScalars v.gamma1 0 (by positivity) = v := by
    simpa only [hg2] using v.withScalars_self
  have hr := extendedKernel_withScalars_zero_drift v r hs ht x y
  have hp := extendedKernel_withScalars_zero_drift v v.gamma1 hs ht
    (x + (r - v.gamma1) * s) (y + (r - v.gamma1) * t)
  rw [hv] at hp
  have hx : x + (r - v.gamma1) * s + v.gamma1 * s = x + r * s := by ring
  have hy : y + (r - v.gamma1) * t + v.gamma1 * t = y + r * t := by ring
  rw [hx, hy] at hp
  rw [hr, hp]
  have hgs := affineGauge_zero_drift_add v.gamma1 (r - v.gamma1) s x
  have hgt := affineGauge_zero_drift_add v.gamma1 (r - v.gamma1) t y
  rw [add_sub_cancel] at hgs hgt
  rw [hgs, hgt]
  field_simp [affineGauge_ne_zero]

/-- Finite prescribed-r embeddings of the same root counting measure have
identical actual fixed-contour kernels. -/
theorem extendedKernel_eq_of_finite_embedding {n : ℕ} {b : ℝ}
    (v : ExtendedInitial b) (η : Configuration) (hNat : NaturalData η v)
    (a : Fin n → ℝ) (hmass : η.mass = ∑ j, Measure.dirac (a j))
    (u : ExtendedInitial b) (r : ℝ) (hu : u.IsEmbedding η.mass r) :
    extendedKernel u = extendedKernel (v.withScalars r 0 (by positivity)) := by
  have hrootV : (v.withScalars r 0 (by positivity)).rootMeasure = ∑ j, Measure.dirac (a j) :=
    hNat.2.2.1.1.trans hmass
  have hz : (v.withScalars r 0 (by positivity)).gamma2 = 0 := v.gamma2_withScalars r 0 _
  have hratio (z w : ℂ) : u.canonical w / u.canonical z =
      (v.withScalars r 0 (by positivity)).canonical w / (v.withScalars r 0 (by positivity)).canonical z := by
    rw [u.canonical_ratio_eq_exp_mul_finiteProduct hNat.1.1 hu.2.2 Finset.univ a
      (hu.1.trans hmass) w z,
      (v.withScalars r 0 (by positivity)).canonical_ratio_eq_exp_mul_finiteProduct hNat.1.1 hz
        Finset.univ a hrootV w z, hu.2.1]
    rfl
  have hcont (s x t y sign : ℝ) : contourIntegral u s x t y sign =
      contourIntegral (v.withScalars r 0 (by positivity)) s x t y sign := by
    unfold contourIntegral
    apply integral_congr_ae
    exact Eventually.of_forall fun p => by dsimp only; rw [hratio]
  funext s x t y
  simp only [extendedKernel, hcont]

/-- The total measurable path equivalence for the finite relative drift. -/
def finiteSourceShift (c : ℝ) : (ℝ → Configuration) ≃ᵐ (ℝ → Configuration) :=
  configurationAffinePathEquiv (Equiv.refl ℝ) (fun _ => 1) (fun t => -(c * t))

/-- Proposition 3.10 transports a zero-defect determinantal law by the
relative drift, with no completed-filtration or path-version requirement. -/
theorem Determinantal.finiteSourceShift {b : ℝ} (v : ExtendedInitial b)
    (hg2 : v.gamma2 = 0) {P : ConfigurationLaw}
    (hP : Determinantal v.times P (extendedKernel v)) (r : ℝ) :
    Determinantal (v.withScalars r 0 (by positivity)).times
      (P.map (finiteSourceShift (r - v.gamma1)))
      (extendedKernel (v.withScalars r 0 (by positivity))) := by
  have htimes : (v.withScalars r 0 (by positivity)).times = v.times := by
    simp only [ExtendedInitial.times, ExtendedInitial.gamma2_withScalars, hg2]
  have htrans := hP.affinePathEquiv (Equiv.refl ℝ) (fun _ => 1) (fun t => -((r - v.gamma1) * t))
    (S := (v.withScalars r 0 (by positivity)).times)
    (by intro t ht; simpa only [htimes, Equiv.refl_apply] using ht) (by intro t ht; norm_num)
  have hgauge := htrans.affineGauge (r - v.gamma1) 0
  apply hgauge.congrKernel
  intro s hs t ht x y
  rw [extendedKernel_relative_zero_drift v hg2 r hs.1 ht.1]
  simp only [InfiniteDyson.gaugeKernel, affineTransportKernel, Equiv.refl_apply, Complex.ofReal_one, inv_one,
    one_mul, sub_neg_eq_add, div_one]

/-- The simple finite natural kernel input yields the prescribed-r finite
source law by the checked affine translation, including arbitrary valid
encodings of the same initial finite roots. -/
theorem exists_finiteSource_determinantalLaw_of_simple_input
    (hSimple : SimpleFiniteNaturalDysonKernelInput)
    {n : ℕ} {b : ℝ} (v : ExtendedInitial b) (η : Configuration) (hNat : NaturalData η v)
    (hSimpleη : η.Simple) (a : Fin n → ℝ) (hmass : η.mass = ∑ j, Measure.dirac (a j))
    (u : ExtendedInitial b) (r : ℝ) (hu : u.IsEmbedding η.mass r) :
    ∃ P : ConfigurationLaw, FiniteDysonLaw η P ∧
      Determinantal u.times (P.map (finiteSourceShift (r - v.gamma1))) (extendedKernel u) := by
  have hfin : IsFiniteMeasure η.mass := by rw [hmass]; infer_instance
  obtain ⟨P, hP, hdet⟩ := hSimple v η hNat hfin hSimpleη
  refine ⟨P, hP, ?_⟩
  have ht : u.times = (v.withScalars r 0 (by positivity)).times := by
    simp only [ExtendedInitial.times, hu.2.2, ExtendedInitial.gamma2_withScalars]
  rw [ht, extendedKernel_eq_of_finite_embedding v η hNat a hmass u r hu]
  exact hdet.finiteSourceShift v hNat.2.2.1.2.2 r


/-- The exact pointwise mass transport of the finite relative-drift path map. -/
theorem finiteSourceShift_mass (c : ℝ) (x : ℝ → Configuration) (t : ℝ) :
    (finiteSourceShift c x t).mass = (x t).mass.map (fun y => y - c * t) := by
  have h := configurationAffinePathEquiv_mass (Equiv.refl ℝ) (fun _ => 1)
    (fun t => -(c * t)) x (t := t) (by norm_num)
  simpa only [finiteSourceShift, Equiv.refl_apply, one_mul, sub_eq_add_neg] using h




theorem exists_finiteSource_pushLaw_of_simple_input
    (hSimple : SimpleFiniteNaturalDysonKernelInput)
    {n : ℕ} {b : ℝ} (v : ExtendedInitial b) (η : Configuration) (hNat : NaturalData η v)
    (hSimpleη : η.Simple) (a : Fin n → ℝ) (hmass : η.mass = ∑ j, Measure.dirac (a j))
    (u : ExtendedInitial b) (r : ℝ) (hu : u.IsEmbedding η.mass r) :
    ∃ P Q : ConfigurationLaw, FiniteDysonLaw η P ∧ Determinantal u.times Q (extendedKernel u) ∧
      PushLaw P id (fun t y => y - (r - v.gamma1) * t) Q u.times := by
  obtain ⟨P, hP, hdet⟩ := exists_finiteSource_determinantalLaw_of_simple_input
    hSimple v η hNat hSimpleη a hmass u r hu
  refine ⟨P, P.map (finiteSourceShift (r - v.gamma1)), hP, hdet, ?_⟩
  refine ⟨finiteSourceShift (r - v.gamma1), (finiteSourceShift _).measurable, ?_, fun J hJ => rfl⟩
  exact Eventually.of_forall fun x t ht => by
    simpa only [id_eq] using finiteSourceShift_mass (r - v.gamma1) x t

end InfiniteDyson
