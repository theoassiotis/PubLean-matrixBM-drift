module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

/-! Cumulative physical threshold transfers on the positive scalar carrier.
Tonelli gives composition before passing to the finite real kernels.
Local boundedness away from zero suffices for every positive starting point. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal

namespace MatrixBMDrift.AppendixB

/-- Positive scalar reference for the spatial BESQ array. -/
def besqSpatialVolume : Measure ℝ := volume.restrict (Ioi 0)

instance : SigmaFinite besqSpatialVolume := by unfold besqSpatialVolume; infer_instance

/-- The positive scalar part of an adjacent threshold step. -/
def spatialThresholdNN (w : ℝ → ℝ) (x y : ℝ) : ℝ≥0∞ :=
  if x ≤ y then ENNReal.ofReal (w x) else 0

/-- The cumulative positive physical scalar transfer. The index `k`
counts the internal steps after the first link. -/
def spatialChainNN (w : ℕ → ℝ → ℝ) (s : ℕ) : ℕ → ℝ → ℝ → ℝ≥0∞
  | 0 => spatialThresholdNN (w s)
  | k+1 => fun x y =>
      ∫⁻ z, spatialChainNN w s k x z * spatialThresholdNN (w (s+k+1)) z y
        ∂besqSpatialVolume

theorem measurable_uncurry_spatialThresholdNN {w : ℝ → ℝ} (hw : Measurable w) :
    Measurable (Function.uncurry (spatialThresholdNN w)) :=
  ((hw.comp measurable_fst).ennreal_ofReal).ite
    (measurableSet_le measurable_fst measurable_snd) measurable_const

/-- These scalar kernels are jointly Borel measurable along every finite path. -/
theorem measurable_uncurry_spatialChainNN (w : ℕ → ℝ → ℝ) (hw : ∀ i, Measurable (w i))
    (s k : ℕ) : Measurable (Function.uncurry (spatialChainNN w s k)) := by
  induction k with
  | zero => exact measurable_uncurry_spatialThresholdNN (hw s)
  | succ k ih =>
    apply Measurable.lintegral_prod_right
    exact (ih.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
      ((measurable_uncurry_spatialThresholdNN (hw (s+k+1))).comp
        (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))

/-- A finite path can only propagate from left to right in space. -/
theorem spatialChainNN_eq_zero_of_lt (w : ℕ → ℝ → ℝ) (s k : ℕ) {x y : ℝ}
    (h : y < x) : spatialChainNN w s k x y = 0 := by
  induction k generalizing y with
  | zero => exact ite_eq_right (not_le.mpr h)
  | succ k ih =>
    change (∫⁻ z, spatialChainNN w s k x z * spatialThresholdNN (w (s+k+1)) z y
      ∂besqSpatialVolume) = 0
    have he (z : ℝ) : spatialChainNN w s k x z * spatialThresholdNN (w (s+k+1)) z y = 0 := by
      by_cases hz : z ≤ y
      · rw [ih (hz.trans_lt h), zero_mul]
      · rw [spatialThresholdNN, ite_eq_right hz, mul_zero]
    simp [he]

/-- The cumulative kernel composes exactly, for all real spatial arguments.
No compactness or integrability hypothesis enters the nonnegative identity. -/
theorem spatialChainNN_chapman (w : ℕ → ℝ → ℝ) (hw : ∀ i, Measurable (w i))
    (s k l : ℕ) (x y : ℝ) :
    spatialChainNN w s (k+l+1) x y =
      ∫⁻ z, spatialChainNN w s k x z * spatialChainNN w (s+k+1) l z y
        ∂besqSpatialVolume := by
  induction l generalizing y with
  | zero => rfl
  | succ l ih =>
    let A := spatialChainNN w s k x
    let B := spatialChainNN w (s+k+1) l
    let C (z : ℝ) := spatialThresholdNN (w (s+k+l+2)) z y
    have hA : Measurable A :=
      (measurable_uncurry_spatialChainNN w hw s k).comp (measurable_const.prodMk measurable_id)
    have hB : Measurable (Function.uncurry B) :=
      measurable_uncurry_spatialChainNN w hw _ _
    have hC : Measurable C :=
      (measurable_uncurry_spatialThresholdNN (hw _)).comp (measurable_id.prodMk measurable_const)
    have hAB (v : ℝ) : Measurable (fun u => A u * B u v) :=
      hA.mul (hB.comp (measurable_id.prodMk measurable_const))
    have hBC (u : ℝ) : Measurable (fun v => B u v * C v) :=
      (hB.comp (measurable_const.prodMk measurable_id)).mul hC
    have hM : Measurable (fun p : ℝ × ℝ => (A p.1 * B p.1 p.2) * C p.2) :=
      ((hA.comp measurable_fst).mul hB).mul (hC.comp measurable_snd)
    have hs : s + (k + (l + 1)) + 1 = s + k + l + 2 := by omega
    have hs' : (s+k+1)+l+1 = s+k+l+2 := by omega
    have hLen : k+(l+1)+1 = (k+l+1)+1 := by omega
    rw [hLen]
    change (∫⁻ v, spatialChainNN w s (k+l+1) x v *
        spatialThresholdNN (w (s+(k+l+1)+1)) v y ∂besqSpatialVolume) =
      ∫⁻ u, A u * spatialChainNN w (s+k+1) (l+1) u y ∂besqSpatialVolume
    have hIdx : s+(k+l+1)+1 = s+k+l+2 := by omega
    rw [hIdx]
    simp_rw [ih]
    change (∫⁻ v, (∫⁻ u, A u * B u v ∂besqSpatialVolume) * C v ∂besqSpatialVolume) =
      ∫⁻ u, A u * (∫⁻ v, B u v * spatialThresholdNN (w ((s+k+1)+l+1)) v y
        ∂besqSpatialVolume) ∂besqSpatialVolume
    rw [hs']
    change _ = ∫⁻ u, A u * (∫⁻ v, B u v * C v ∂besqSpatialVolume) ∂besqSpatialVolume
    simp_rw [← lintegral_mul_const _ (hAB _), ← lintegral_const_mul _ (hBC _)]
    simp_rw [← mul_assoc]
    exact (lintegral_lintegral_swap hM.aemeasurable).symm

/-- A compact positive spatial interval bounds every fixed cumulative
kernel uniformly. Negative powers at the entrance need no global bound. -/
theorem spatialChainNN_bddOn (w : ℕ → ℝ → ℝ)
    (hw : ∀ i, ContinuousOn (w i) (Ioi (0:ℝ))) (s k : ℕ) {a b : ℝ} (ha : 0 < a) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, spatialChainNN w s k x y ≤ C := by
  have hwi (i : ℕ) : ∃ W : ℝ, ∀ z ∈ Icc a b, w i z ≤ W := by
    obtain ⟨W,hW⟩ := isCompact_Icc.bddAbove_image ((hw i).mono
      (fun z hz => ha.trans_le hz.1))
    exact ⟨W,fun z hz => hW (mem_image_of_mem (w i) hz)⟩
  induction k with
  | zero =>
    obtain ⟨W,hW⟩ := hwi s
    refine ⟨ENNReal.ofReal W, ENNReal.ofReal_lt_top, fun x hx y _ => ?_⟩
    change (if x ≤ y then ENNReal.ofReal (w s x) else 0) ≤ ENNReal.ofReal W
    split_ifs
    · exact ENNReal.ofReal_le_ofReal (hW x hx)
    · exact zero_le
  | succ k ih =>
    obtain ⟨C,hC,hB⟩ := ih
    obtain ⟨W,hW⟩ := hwi (s+k+1)
    have hVol : besqSpatialVolume (Icc a b) < ∞ :=
      ((Measure.restrict_le_self (μ := volume) (s := Ioi (0:ℝ))) (Icc a b)).trans_lt
        measure_Icc_lt_top
    refine ⟨(C * ENNReal.ofReal W) * besqSpatialVolume (Icc a b),
      ENNReal.mul_lt_top (ENNReal.mul_lt_top hC ENNReal.ofReal_lt_top) hVol, ?_⟩
    intro x hx y hy
    let F (z : ℝ) := spatialChainNN w s k x z * spatialThresholdNN (w (s+k+1)) z y
    have he : F = (Icc a b).indicator F := by
      funext z
      by_cases hz : z ∈ Icc a b
      · exact (indicator_of_mem hz _).symm
      · rw [indicator_of_notMem hz]
        by_cases hz' : z < a
        · unfold F
          rw [spatialChainNN_eq_zero_of_lt w s k (hz'.trans_le hx.1), zero_mul]
        · have hzb : b < z := by
            by_contra! hzLe
            exact hz ⟨le_of_not_gt hz',hzLe⟩
          unfold F
          rw [spatialThresholdNN, ite_eq_right (not_le.mpr (hy.2.trans_lt hzb)), mul_zero]
    change (∫⁻ z, F z ∂besqSpatialVolume) ≤ _
    rw [he, lintegral_indicator measurableSet_Icc]
    calc
      _ ≤ ∫⁻ z in Icc a b, C * ENNReal.ofReal W ∂besqSpatialVolume := by
        apply setLIntegral_mono measurable_const
        intro z hz
        apply mul_le_mul' (hB x hx z hz)
        unfold spatialThresholdNN
        split_ifs
        · exact ENNReal.ofReal_le_ofReal (hW z hz)
        · exact zero_le
      _ = _ := by rw [lintegral_const, Measure.restrict_apply_univ]

/-- Every actual positive-start/positive-end physical transfer is finite. -/
theorem spatialChainNN_ne_top (w : ℕ → ℝ → ℝ)
    (hw : ∀ i, ContinuousOn (w i) (Ioi (0:ℝ))) (s k : ℕ) {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) : spatialChainNN w s k x y ≠ ∞ := by
  obtain ⟨C,hC,hB⟩ := spatialChainNN_bddOn w hw s k (b := max x y) (lt_min hx hy)
  exact ((hB x ⟨min_le_left _ _,le_max_left _ _⟩ y ⟨min_le_right _ _,le_max_right _ _⟩).trans_lt hC).ne

/-- Real cumulative physical transfer on the positive carrier. -/
def spatialChain (w : ℕ → ℝ → ℝ) (s k : ℕ) (x y : ℝ) : ℝ :=
  if 0 < x ∧ 0 < y then (spatialChainNN w s k x y).toReal else 0

theorem measurable_uncurry_spatialChain (w : ℕ → ℝ → ℝ) (hw : ∀ i, Measurable (w i))
    (s k : ℕ) : Measurable (Function.uncurry (spatialChain w s k)) :=
  (measurable_uncurry_spatialChainNN w hw s k).ennreal_toReal.ite
    ((measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_const measurable_snd)) measurable_const

/-- Exact real Chapman--Kolmogorov along the spatial chain, with the
actual absolutely integrable scalar convolution at every positive start. -/
theorem spatialChain_chapman (w : ℕ → ℝ → ℝ) (hm : ∀ i, Measurable (w i))
    (hw : ∀ i, ContinuousOn (w i) (Ioi (0:ℝ))) (s k l : ℕ) {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) :
    Integrable (fun z => spatialChain w s k x z * spatialChain w (s+k+1) l z y)
      besqSpatialVolume ∧
    (∫ z, spatialChain w s k x z * spatialChain w (s+k+1) l z y ∂besqSpatialVolume) =
      spatialChain w s (k+l+1) x y := by
  let f (z : ℝ) := spatialChainNN w s k x z * spatialChainNN w (s+k+1) l z y
  let g (z : ℝ) := spatialChain w s k x z * spatialChain w (s+k+1) l z y
  have hfm : Measurable f :=
    ((measurable_uncurry_spatialChainNN w hm s k).comp (measurable_const.prodMk measurable_id)).mul
      ((measurable_uncurry_spatialChainNN w hm (s+k+1) l).comp
        (measurable_id.prodMk measurable_const))
  have hP : ∀ᵐ z ∂besqSpatialVolume, z ∈ Ioi (0:ℝ) := ae_restrict_mem measurableSet_Ioi
  have hEq : (fun z => (f z).toReal) =ᵐ[besqSpatialVolume] g := by
    filter_upwards [hP] with z hz
    change 0 < z at hz
    simp [f,g,spatialChain,hx,hy,hz,ENNReal.toReal_mul]
  have hi := integrable_toReal_of_lintegral_ne_top hfm.aemeasurable
    ((spatialChainNN_chapman w hm s k l x y) ▸ spatialChainNN_ne_top w hw s (k+l+1) hx hy)
  have hI := hi.congr hEq
  have hfFin : ∀ᵐ z ∂besqSpatialVolume, f z ≠ ∞ := by
    filter_upwards [hP] with z hz
    exact ENNReal.mul_ne_top (spatialChainNN_ne_top w hw s k hx hz)
      (spatialChainNN_ne_top w hw (s+k+1) l hz hy)
  refine ⟨hI, ?_⟩
  have hh : (fun z => ENNReal.ofReal ((f z).toReal)) =ᵐ[besqSpatialVolume] f :=
    hfFin.mono fun _ hz => ENNReal.ofReal_toReal hz
  change (∫ z, g z ∂besqSpatialVolume) = _
  rw [integral_congr_ae hEq.symm, integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) hi.aestronglyMeasurable,
    lintegral_congr_ae hh, ← spatialChainNN_chapman w hm]
  simp [spatialChain,hx,hy]

end MatrixBMDrift.AppendixB
