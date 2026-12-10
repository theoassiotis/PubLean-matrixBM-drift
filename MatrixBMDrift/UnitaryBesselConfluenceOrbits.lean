module

public import MatrixBMDrift.UnitaryBesselConfluenceDouble
public import MatrixBMDrift.WishartMatrixDensity
public import MatrixBMDrift.UnitarySchurOrthogonalitySpectralMoments

/-!
# Closed-spectrum consumers of strict Haar evaluations

The strict approximation is lifted through the actual continuous Gram square
root section and fixed unitary matrices. Consequently the normalized compact
Haar weight has the correct literal limit, without assuming that an orbital
weight depends only on an unproved singular-value formula.
-/

@[expose] public section
noncomputable section
open scoped BigOperators Topology Matrix ComplexOrder
open Filter Matrix MeasureTheory

namespace MatrixBMDrift.CompactHaarSchur

/-- A globally defined continuous closed-chamber perturbation, strict for positive `ε`. -/
def closedRowApproximation {n : ℕ} (x : ClosedChamber n) (ε : ℝ) : ClosedChamber n :=
  ⟨strictRowApproximation x.val (max ε 0), by
    constructor
    · intro i
      exact add_nonneg (x.property.1 i) (mul_nonneg (le_max_right _ _) (by positivity))
    · intro i j hij
      exact add_le_add (x.property.2 hij)
        (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.add_le_add_right hij 1)
          (le_max_right _ _))⟩

@[simp]
theorem closedRowApproximation_zero {n : ℕ} (x : ClosedChamber n) :
    closedRowApproximation x 0 = x := by
  apply Subtype.ext
  funext i
  simp [closedRowApproximation, strictRowApproximation]

@[simp]
theorem closedRowApproximation_val_of_pos {n : ℕ} (x : ClosedChamber n)
    {ε : ℝ} (hε : 0 < ε) :
    (closedRowApproximation x ε).val = strictRowApproximation x.val ε := by
  simp only [closedRowApproximation, max_eq_left hε.le]

theorem continuous_closedRowApproximation {n : ℕ} (x : ClosedChamber n) :
    Continuous (closedRowApproximation x) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  unfold strictRowApproximation
  fun_prop

theorem tendsto_closedRowApproximation {n : ℕ} (x : ClosedChamber n) :
    Tendsto (closedRowApproximation x) (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 x) := by
  simpa only [closedRowApproximation_zero] using
    ((continuous_closedRowApproximation x).continuousAt (x := 0)).tendsto.mono_left
      nhdsWithin_le_nhds

/-- A prescribed rectangular matrix admits continuous positive strict spectral approximations.
Its left and right singular directions stay fixed, while the real spectral row is perturbed. -/
theorem exists_matrix_strictRowApproximation {k n : ℕ} (hkn : n ≤ k) (M : CMatrix k n) :
    ∃ L : ℝ → CMatrix k n,
      Tendsto L (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 M) ∧
      ∀ ε : ℝ, 0 < ε →
        (ascendingEigenvalues (gram (L ε))).val =
          strictRowApproximation (ascendingEigenvalues (gram M)).val ε := by
  let u := ascendingEigenvalues (gram M)
  obtain ⟨V, hV⟩ := (ascendingEigenvalues_eq_iff_unitary_conjugate
    (spectralDiagonal u) (gram M)).mp (ascendingEigenvalues_spectralDiagonal u)
  have hG : (gramSection hkn (gram M))ᴴ * gramSection hkn (gram M) = Mᴴ * M :=
    congrArg Subtype.val (gram_gramSection hkn (gram M))
  obtain ⟨R, hR⟩ := exists_unitaryGroup_mul_eq_of_gram_eq hG
  let L : ℝ → CMatrix k n := fun ε => (R : CMatrix k k) *
    gramSection hkn (spectralConjugate V (spectralDiagonal (closedRowApproximation u ε)))
  refine ⟨L, ?_, ?_⟩
  · have hdiag := (continuous_spectralDiagonal n).tendsto u |>.comp
      (tendsto_closedRowApproximation u)
    have hconj : Continuous (fun X : PSDMatrix n => spectralConjugate V X) :=
      (continuous_spectralConjugate n).comp (continuous_const.prodMk continuous_id)
    have hg := (continuous_gramSection hkn).tendsto
      (spectralConjugate V (spectralDiagonal u)) |>.comp (hconj.tendsto _ |>.comp hdiag)
    have hmul : Continuous (fun A : CMatrix k n => (R : CMatrix k k) * A) :=
      continuous_const.matrix_mul continuous_id
    have hm := (hmul.tendsto _).comp hg
    simpa only [L, hV, hR, Function.comp_def] using hm
  · intro ε hε
    change (ascendingEigenvalues (gram ((R : CMatrix k k) * _))).val = _
    rw [gram_mul_unitary, gram_gramSection, ascendingEigenvalues_spectralConjugate,
      ascendingEigenvalues_spectralDiagonal, closedRowApproximation_val_of_pos u hε]

/-- The actual compact Haar integral is jointly continuous in both rectangular matrix inputs. -/
theorem continuous_unitaryOrbitWeight_pair (k n : ℕ) :
    Continuous (fun p : CMatrix k n × CMatrix k n => unitaryOrbitWeight p.1 p.2) := by
  let _ : LocallyCompactSpace (CMatrix k n × CMatrix k n) :=
    inferInstanceAs (LocallyCompactSpace ((Fin k → Fin n → ℂ) × (Fin k → Fin n → ℂ)))
  have hc : Continuous (Function.uncurry (fun p : CMatrix k n × CMatrix k n =>
      unitaryOrbitExponential p.1 p.2)) := by
    unfold Function.uncurry unitaryOrbitExponential Matrix.trace
    fun_prop
  change Continuous (fun p : CMatrix k n × CMatrix k n =>
    ∫ U, unitaryOrbitExponential p.1 p.2 U ∂unitaryHaar k)
  simpa only [Measure.restrict_univ] using
    continuous_parametric_integral_of_continuous (μ := unitaryHaar k) hc isCompact_univ

/-- Continuity of the actual spectral Haar weight in its drift matrix. -/
theorem continuous_spectralOrbitWeight_first {k n : ℕ} (hkn : n ≤ k)
    (x : ClosedChamber n) : Continuous (fun M : CMatrix k n => spectralOrbitWeight hkn M x) := by
  let _ : LocallyCompactSpace (CMatrix k n) :=
    inferInstanceAs (LocallyCompactSpace (Fin k → Fin n → ℂ))
  have hconj : Continuous (fun V : Matrix.unitaryGroup (Fin n) ℂ =>
      spectralConjugate V (spectralDiagonal x)) :=
    (continuous_spectralConjugate n).comp (continuous_id.prodMk continuous_const)
  have hc : Continuous (Function.uncurry (fun M : CMatrix k n =>
      fun V : Matrix.unitaryGroup (Fin n) ℂ =>
        gramOrbitWeight hkn M (spectralConjugate V (spectralDiagonal x)))) := by
    have hp : Continuous (fun p : CMatrix k n × Matrix.unitaryGroup (Fin n) ℂ =>
        (p.1, gramSection hkn (spectralConjugate p.2 (spectralDiagonal x)))) :=
      continuous_fst.prodMk ((continuous_gramSection hkn).comp (hconj.comp continuous_snd))
    change Continuous (fun p : CMatrix k n × Matrix.unitaryGroup (Fin n) ℂ =>
      unitaryOrbitWeight p.1 (gramSection hkn (spectralConjugate p.2 (spectralDiagonal x))))
    simpa only [Function.comp_def] using (continuous_unitaryOrbitWeight_pair k n).comp hp
  change Continuous (fun M : CMatrix k n => ∫ V,
    gramOrbitWeight hkn M (spectralConjugate V (spectralDiagonal x)) ∂unitaryHaar n)
  simpa only [Measure.restrict_univ] using
    continuous_parametric_integral_of_continuous (μ := unitaryHaar n) hc isCompact_univ

/-- A strict double-Haar evaluation extends to every drift matrix and every closed spectrum.
The given normalization `c` is preserved exactly. -/
theorem doubleOrbitEvaluation_of_strict {k n : ℕ} (hkn : n ≤ k) (c : ℝ)
    (heq : ∀ (M : CMatrix k n) (y : ClosedChamber n),
      StrictMono (ascendingEigenvalues (gram M)).val →
      (∀ i, 0 < (ascendingEigenvalues (gram M)).val i) →
      StrictMono y.val → (∀ i, 0 < y.val i) →
      doubleAlternant (fun a z => besselSeries ((k - n : ℕ) : ℝ) (a * z))
        (ascendingEigenvalues (gram M)).val y.val = c * spectralOrbitWeight hkn M y)
    (M : CMatrix k n) (y : ClosedChamber n) :
    doubleAlternant (fun a z => besselSeries ((k - n : ℕ) : ℝ) (a * z))
      (ascendingEigenvalues (gram M)).val y.val = c * spectralOrbitWeight hkn M y := by
  have hright (A : CMatrix k n) (hA : StrictMono (ascendingEigenvalues (gram A)).val)
      (hA0 : ∀ i, 0 < (ascendingEigenvalues (gram A)).val i) :
      doubleAlternant (fun a z => besselSeries ((k - n : ℕ) : ℝ) (a * z))
        (ascendingEigenvalues (gram A)).val y.val = c * spectralOrbitWeight hkn A y := by
    have hb := tendsto_doubleAlternant_besselSeries_right_approximation (Nat.cast_nonneg (k-n))
      (ascendingEigenvalues (gram A)).val y.val hA.injective y.property.2
    have hf := ((continuous_spectralOrbitWeight hkn A).const_mul c).tendsto y |>.comp
      (tendsto_closedRowApproximation y)
    have hh : (fun ε => doubleAlternant (fun a z => besselSeries ((k-n : ℕ) : ℝ) (a*z))
        (ascendingEigenvalues (gram A)).val (strictRowApproximation y.val ε))
        =ᶠ[𝓝[Set.Ioi (0 : ℝ)] 0]
        (fun ε => c * spectralOrbitWeight hkn A (closedRowApproximation y ε)) := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      rw [← closedRowApproximation_val_of_pos y hε]
      apply heq A _ hA hA0
      · rw [closedRowApproximation_val_of_pos y hε]
        exact strictRowApproximation_strictMono y.val y.property.2 hε
      · rw [closedRowApproximation_val_of_pos y hε]
        exact strictRowApproximation_pos y.val y.property.1 hε
    exact tendsto_nhds_unique (hb.congr' hh) hf
  obtain ⟨L, hL, hspec⟩ := exists_matrix_strictRowApproximation hkn M
  have hb := tendsto_doubleAlternant_besselSeries_left_approximation (Nat.cast_nonneg (k-n))
    (ascendingEigenvalues (gram M)).val y.val (ascendingEigenvalues (gram M)).property.2
  have hf := ((continuous_spectralOrbitWeight_first hkn y).const_mul c).tendsto M |>.comp hL
  have hh : (fun ε => doubleAlternant (fun a z => besselSeries ((k-n : ℕ) : ℝ) (a*z))
      (strictRowApproximation (ascendingEigenvalues (gram M)).val ε) y.val)
      =ᶠ[𝓝[Set.Ioi (0 : ℝ)] 0]
      (fun ε => c * spectralOrbitWeight hkn (L ε) y) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [← hspec ε hε]
    apply hright
    · rw [hspec ε hε]
      exact strictRowApproximation_strictMono _ (ascendingEigenvalues (gram M)).property.2 hε
    · rw [hspec ε hε]
      exact strictRowApproximation_pos _ (ascendingEigenvalues (gram M)).property.1 hε
  exact tendsto_nhds_unique (hb.congr' hh) hf

/-- Theorem 1.1 needs only the literal positive strict double-Haar evaluation:
the general Gaussian law and every closed-spectrum confluence are already checked. -/
theorem theorem11_of_strict_orbit {Ω : Type*} [MeasurableSpace Ω] {k n : ℕ}
    (hkn : n ≤ k) {c : ℝ} (hc : 0 < c)
    (heq : ∀ (M : CMatrix k n) (y : ClosedChamber n),
      StrictMono (ascendingEigenvalues (gram M)).val →
      (∀ i, 0 < (ascendingEigenvalues (gram M)).val i) →
      StrictMono y.val → (∀ i, 0 < y.val i) →
      doubleAlternant (fun a z => besselSeries ((k - n : ℕ) : ℝ) (a * z))
        (ascendingEigenvalues (gram M)).val y.val = c * spectralOrbitWeight hkn M y) :
    theorem11Statement k n (Ω := Ω) := by
  apply theorem11_of_orbit hkn
  intro M
  exact ⟨c, hc, doubleOrbitEvaluation_of_strict hkn c heq M⟩

/-- The actual spectral orbital weight written on the real Gram spectral section,
with both normalized unitary Haar integrals literal. -/
theorem spectralOrbitWeight_eq_HaarSection {k n : ℕ} (hkn : n ≤ k)
    (M : CMatrix k n) (y : ClosedChamber n) :
    spectralOrbitWeight hkn M y =
      ∫ U, ∫ V, Real.exp (((Mᴴ * ((U : CMatrix k k) *
        gramSection hkn (spectralDiagonal y) * (V : CMatrix n n))).trace).re)
          ∂unitaryHaar n ∂unitaryHaar k := by
  have h := spectralOrbitWeight_eq_doubleUnitaryIntegral hkn M
    (gramSection hkn (spectralDiagonal y))
  rwa [gram_gramSection, ascendingEigenvalues_spectralDiagonal] at h

/-- Literal strict double-Haar evaluation is enough for Theorem 1.1 on every closed spectrum.
The normalization is exactly the given positive `c`. -/
theorem theorem11_of_strict_doubleHaar {Ω : Type*} [MeasurableSpace Ω] {k n : ℕ}
    (hkn : n ≤ k) {c : ℝ} (hc : 0 < c)
    (heq : ∀ (M : CMatrix k n) (y : ClosedChamber n),
      StrictMono (ascendingEigenvalues (gram M)).val →
      (∀ i, 0 < (ascendingEigenvalues (gram M)).val i) →
      StrictMono y.val → (∀ i, 0 < y.val i) →
      doubleAlternant (fun a z => besselSeries ((k - n : ℕ) : ℝ) (a * z))
        (ascendingEigenvalues (gram M)).val y.val =
          c * ∫ U, ∫ V, Real.exp (((Mᴴ * ((U : CMatrix k k) *
            gramSection hkn (spectralDiagonal y) * (V : CMatrix n n))).trace).re)
              ∂unitaryHaar n ∂unitaryHaar k) :
    theorem11Statement k n (Ω := Ω) := by
  apply theorem11_of_strict_orbit hkn hc
  intro M y hM hM0 hy hy0
  rw [spectralOrbitWeight_eq_HaarSection]
  exact heq M y hM hM0 hy hy0

/-- The source's exact positive double-Bessel normalization, evaluated at the zero row. -/
def doubleBesselOrbitNormalization (k n : ℕ) : ℝ :=
  ∏ j : Fin n, doubleBesselZeroCoefficient ((k-n : ℕ) : ℝ) j.val

theorem doubleBesselOrbitNormalization_pos (k n : ℕ) :
    0 < doubleBesselOrbitNormalization k n :=
  Finset.prod_pos fun j _ => doubleBesselZeroCoefficient_pos (Nat.cast_nonneg _) j.val

/-- A strict double-orbit evaluation necessarily has the exact zero-row normalization. -/
theorem doubleOrbitNormalization_eq_of_strict {k n : ℕ} (hkn : n ≤ k) (c : ℝ)
    (heq : ∀ (M : CMatrix k n) (y : ClosedChamber n),
      StrictMono (ascendingEigenvalues (gram M)).val →
      (∀ i, 0 < (ascendingEigenvalues (gram M)).val i) →
      StrictMono y.val → (∀ i, 0 < y.val i) →
      doubleAlternant (fun a z => besselSeries ((k - n : ℕ) : ℝ) (a * z))
        (ascendingEigenvalues (gram M)).val y.val = c * spectralOrbitWeight hkn M y) :
    c = doubleBesselOrbitNormalization k n := by
  have h := doubleOrbitEvaluation_of_strict hkn c heq (0 : CMatrix k n)
    (ascendingEigenvalues (⟨0, Matrix.PosSemidef.zero⟩ : PSDMatrix n))
  rw [spectralOrbitWeight_zero, mul_one] at h
  rw [ascendingEigenvalues_zero_for_normalization,
    doubleAlternant_besselSeries_zero_right (Nat.cast_nonneg (k-n))] at h
  exact h.symm

end MatrixBMDrift.CompactHaarSchur
