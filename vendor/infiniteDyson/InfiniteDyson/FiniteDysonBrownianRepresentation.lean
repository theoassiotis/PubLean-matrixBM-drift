module

public import InfiniteDyson.FiniteDysonGridDensity
public import InfiniteDyson.FiniteGaussianChamberChain

/-! The real Vandermonde-weighted version of the finite determinantal
martingale representation, Assiotis–Li v1, Theorem 4.5. -/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory Function
open InterlacingDiffusions
open scoped NNReal ENNReal ProbabilityTheory BigOperators

namespace InfiniteDyson

theorem measurePreserving_finiteRowChamberCoe (m n : ℕ) :
    MeasurePreserving (fun (y : Fin m → StrictY n) k => (y k).val)
      (Measure.pi fun _ : Fin m => chamberVolume n)
      ((volume : Measure (Fin m → Fin n → ℝ)).restrict (finiteRowStrictChamber m n)) := by
  have hι : Measurable (Subtype.val : StrictY n → Fin n → ℝ) := measurable_subtype_coe
  refine ⟨Measurable.of_eval fun k => hι.comp (measurable_pi_apply k), ?_⟩
  let : SigmaFinite ((chamberVolume n).map (Subtype.val : StrictY n → Fin n → ℝ)) := by
    rw [chamberVolume_map]
    infer_instance
  rw [Measure.pi_map_pi (fun _ : Fin m => hι.aemeasurable), volume_pi]
  simp_rw [chamberVolume_map]
  symm
  rw [show finiteRowStrictChamber m n = univ.pi (fun _ => strictChamber n) by
    ext y
    simp [finiteRowStrictChamber, strictChamber]]
  exact Measure.restrict_pi_pi (fun _ : Fin m => (volume : Measure (Fin n → ℝ)))
    (fun _ => strictChamber n)

/-- The Gaussian transitions integrate an arbitrary measurable grid test
against the actual killed chain on the joint strict chamber. -/
theorem HasGaussianDysonTransitions.integral_grid_eq_killed
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time mΩ} {n : ℕ} {Y : Time → Ω → StrictY n}
    (hY : Adapted F Y) (hK : HasGaussianDysonTransitions P F Y)
    (x : StrictY n) (h0 : ∀ᵐ ω ∂P, Y 0 ω = x)
    {m : ℕ} (t : Fin m → Time) (ht : StrictMono t) (hpos : ∀ i, 0 < t i)
    (G : (Fin m → Fin n → ℝ) → ℝ) (hG : Measurable G) :
    (∫ ω, G (fun k => (Y (t k) ω).val) ∂P) =
      ∫ y in finiteRowStrictChamber m n, G y * finiteKilledChainWeight
        (fun k a b => gaussianPDFReal a (finiteGridElapsed t k) b) x.val y / vandermonde x.val := by
  let Z (ω : Ω) (k : Fin m) := Y (t k) ω
  let ι (y : Fin m → StrictY n) (k : Fin m) := (y k).val
  have hZ : Measurable Z := Measurable.of_eval fun k => (hY (t k)).mono (F.le _) le_rfl
  have hι : Measurable ι := (measurePreserving_finiteRowChamberCoe m n).measurable
  have he := integral_map (μ:=P) hZ.aemeasurable (hG.comp hι).aestronglyMeasurable
  change (∫ y, G (ι y) ∂P.map Z) = _ at he
  change (∫ ω, (G ∘ ι) (Z ω) ∂P) = _
  rw [← he, hK.map_finiteGaussianDysonGrid hY x h0 m t ht hpos,
    integral_withDensity_eq_integral_toReal_smul (measurable_finiteGaussianDysonGridDensity x m t)]
  · simp_rw [finiteGaussianDysonGridDensity_toReal, smul_eq_mul, mul_comm (_ / _) (G _), ← mul_div_assoc]
    let W (y : Fin m → Fin n → ℝ) := G y * finiteKilledChainWeight
      (fun k a b => gaussianPDFReal a (finiteGridElapsed t k) b) x.val y / vandermonde x.val
    have hW : Measurable W := by
      apply (hG.mul (measurable_finiteKilledChainWeight _ _ ?_)).div_const
      intro k
      exact measurable_uncurry_gaussianPDFReal.comp
        (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
    have hh := integral_map (μ:=Measure.pi fun _ : Fin m => chamberVolume n)
      hι.aemeasurable hW.aestronglyMeasurable
    rw [show (Measure.pi fun _ : Fin m => chamberVolume n).map ι =
      _ from (measurePreserving_finiteRowChamberCoe m n).map_eq] at hh
    exact hh.symm
  · exact Eventually.of_forall fun y => (finiteGaussianDysonGridDensity_ne_top x m t y).lt_top

theorem strictMono_finiteGridWithZero {m : ℕ} {t : Fin m → Time}
    (ht : StrictMono t) (hpos : ∀ k, 0 < t k) :
    StrictMono (Fin.cons (α := fun _ : Fin (m+1) => Time) 0 t) := by
  intro i j hij
  revert hij
  refine Fin.cases ?_ (fun i' => ?_) i
  · refine Fin.cases ?_ (fun j' _ => hpos j') j
    exact fun h => (lt_irrefl _ h).elim
  · refine Fin.cases ?_ (fun j' h => ht (Fin.succ_lt_succ_iff.mp h)) j
    exact fun h => (Fin.not_lt_zero _ h).elim

theorem finiteGridElapsed_ne_zero {m : ℕ} {t : Fin m → Time}
    (ht : StrictMono t) (hpos : ∀ k, 0 < t k) (k : Fin m) : finiteGridElapsed t k ≠ 0 := by
  exact (tsub_pos_of_lt (strictMono_finiteGridWithZero ht hpos
    (show k.castSucc < k.succ from Fin.lt_def.mpr (Nat.lt_succ_self k.val)))).ne'

/-- On chronological positive times, the Dyson grid expectation of a
separately permutation-invariant bounded Borel test equals the independent
real Brownian grid expectation with the terminal Vandermonde ratio. -/
theorem HasGaussianDysonTransitions.integral_grid_eq_brownian_vandermonde
    {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} [mΩ' : MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'}
    {F : Filtration Time mΩ} {F' : Filtration Time mΩ'} {B : Particles Ω'}
    {n : ℕ} {Y : Time → Ω → StrictY n} (hY : Adapted F Y)
    (hK : HasGaussianDysonTransitions P F Y) (hB : BrownianFamily Q F' B)
    (x : StrictY n) (h0 : ∀ᵐ ω ∂P, Y 0 ω = x) (ℓ : Fin n → ℤ) (hℓ : Injective ℓ)
    {m : ℕ} (t : Fin m → Time) (ht : StrictMono t) (hpos : ∀ i, 0 < t i)
    (G : (Fin m → Fin n → ℝ) → ℝ) (hG : Measurable G)
    (C : ℝ) (hC : ∀ y, ‖G y‖ ≤ C)
    (hsym : ∀ σ y, G (finiteRowCoordinatePerm σ y) = G y) :
    let Z (ω : Ω') (k : Fin m) (i : Fin n) := x.val i + B (ℓ i) (t k) ω
    (∫ ω, G (fun k => (Y (t k) ω).val) ∂P) =
      ∫ ω, G (Z ω) * vandermonde (finiteChronologicalTerminalRow m x.val (Z ω)) /
        vandermonde x.val ∂Q := by
  let T := Fin.cons (α := fun _ : Fin (m+1) => Time) 0 t
  let Z (ω : Ω') (k : Fin m) (i : Fin n) := x.val i + B (ℓ i) (t k) ω
  let V (y : Fin m → Fin n → ℝ) := finiteChronologicalTerminalRow m x.val y
  let d := finiteGaussianChronologicalDensity x.val (finiteGridElapsed t)
  have hv := finiteGridElapsed_ne_zero ht hpos
  have hBrow : HasLaw Z ((volume : Measure (Fin m → Fin n → ℝ)).withDensity
      (fun y => ENNReal.ofReal (d y))) Q :=
    hB.hasLaw_grid_positions_density ℓ hℓ x.val T (strictMono_finiteGridWithZero ht hpos).monotone rfl hv
  let W (y : Fin m → Fin n → ℝ) := G y * vandermonde (V y) / vandermonde x.val
  have hV : Measurable V := by
    cases m
    · exact measurable_const
    · rw [show V = fun y => y (Fin.last _) from funext (finiteChronologicalTerminalRow_eq_last _)];
      exact measurable_pi_apply _
  have hW : Measurable W := (hG.mul (continuous_vandermonde.measurable.comp hV)).div_const _
  have htest := integral_map (μ:=Q) hBrow.aemeasurable hW.aestronglyMeasurable
  rw [hBrow.map_eq] at htest
  change _ = ∫ ω, W (Z ω) ∂Q
  rw [← htest, hK.integral_grid_eq_killed hY x h0 t ht hpos G hG,
    integral_withDensity_eq_integral_toReal_smul
      (measurable_finiteGaussianChronologicalDensity x.val (finiteGridElapsed t)).ennreal_ofReal]
  · have he := integral_finiteGaussian_chamber_ratio_bounded_symmetric
      x.val (finiteGridElapsed t) hv G hG C hC hsym
    simp only [mul_assoc] at he
    simp_rw [finiteKilledChainWeight_eq_prod]
    rw [← he]
    apply integral_congr_ae
    exact Eventually.of_forall fun y => by
      dsimp only
      rw [ENNReal.toReal_ofReal (finiteGaussianChronologicalDensity_nonneg _ _ _)]
      unfold W V finiteGaussianChronologicalDensity
      rw [smul_eq_mul]
      ring
  · exact Eventually.of_forall fun y => ENNReal.ofReal_lt_top

end InfiniteDyson
