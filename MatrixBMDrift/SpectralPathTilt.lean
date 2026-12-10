module

public import MatrixBMDrift.GramPathTilt
public import MatrixBMDrift.SpectralSemigroup
public import MatrixBMDrift.UnitaryHaar

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Matrix
open scoped BigOperators ENNReal Matrix NNReal Topology ComplexOrder

namespace MatrixBMDrift
noncomputable section

/-- Right-Haar averaging of the Gram orbital weight on a closed spectral row. -/
def spectralOrbitWeight {k n : ℕ} (hkn : n ≤ k) (M : CMatrix k n) (x : ClosedChamber n) : ℝ :=
  ∫ V, gramOrbitWeight hkn M (spectralConjugate V (spectralDiagonal x)) ∂unitaryHaar n

private theorem continuous_gramOrbitWeight_conjugate {k n : ℕ} (hkn : n ≤ k) (M : CMatrix k n) :
    Continuous (fun p : PSDMatrix n × Matrix.unitaryGroup (Fin n) ℂ =>
      gramOrbitWeight hkn M (spectralConjugate p.2 p.1)) :=
  (continuous_gramOrbitWeight hkn M).comp ((continuous_spectralConjugate n).comp continuous_swap)

private theorem integrable_gramOrbitWeight_conjugate {k n : ℕ}
    (hkn : n ≤ k) (M : CMatrix k n) (X : PSDMatrix n) :
    Integrable (fun V => gramOrbitWeight hkn M (spectralConjugate V X)) (unitaryHaar n) := by
  have hp : Continuous (fun V : Matrix.unitaryGroup (Fin n) ℂ => (X, V)) :=
    continuous_const.prodMk continuous_id
  have hc : Continuous (fun V => gramOrbitWeight hkn M (spectralConjugate V X)) := by
    simpa only [Function.comp_def] using (continuous_gramOrbitWeight_conjugate hkn M).comp hp
  simpa only [IntegrableOn, Measure.restrict_univ] using
    (hc.continuousOn.integrableOn_compact isCompact_univ :
      IntegrableOn (fun V => gramOrbitWeight hkn M (spectralConjugate V X)) Set.univ (unitaryHaar n))

theorem continuous_spectralOrbitWeight {k n : ℕ} (hkn : n ≤ k) (M : CMatrix k n) :
    Continuous (spectralOrbitWeight hkn M) := by
  have hc : IsClosed (closedChamber n) := by
    have hn : IsClosed {x : Row n | ∀ i, 0 ≤ x i} := by
      simp only [ofPred_forall]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    exact hn.inter isClosed_monotone
  let _ : LocallyCompactSpace (ClosedChamber n) := hc.locallyCompactSpace
  have hp : Continuous (fun p : ClosedChamber n × Matrix.unitaryGroup (Fin n) ℂ =>
      (spectralDiagonal p.1, p.2)) :=
    ((continuous_spectralDiagonal n).comp continuous_fst).prodMk continuous_snd
  have hj : Continuous (Function.uncurry (fun x V =>
      gramOrbitWeight hkn M (spectralConjugate V (spectralDiagonal x)))) := by
    unfold Function.uncurry
    simpa only [Function.comp_def] using
      (continuous_gramOrbitWeight_conjugate hkn M).comp hp
  change Continuous (fun x => ∫ V, gramOrbitWeight hkn M
    (spectralConjugate V (spectralDiagonal x)) ∂unitaryHaar n)
  simpa only [Measure.restrict_univ] using
    (continuous_parametric_integral_of_continuous (μ := unitaryHaar n) hj isCompact_univ)

@[fun_prop] theorem measurable_spectralOrbitWeight {k n : ℕ} (hkn : n ≤ k) (M : CMatrix k n) :
    Measurable (spectralOrbitWeight hkn M) := (continuous_spectralOrbitWeight hkn M).measurable

theorem spectralOrbitWeight_pos {k n : ℕ} (hkn : n ≤ k) (M : CMatrix k n) (x : ClosedChamber n) :
    0 < spectralOrbitWeight hkn M x := by
  apply (integral_pos_iff_support_of_nonneg
    (fun V => (gramOrbitWeight_pos hkn M _).le)
    (integrable_gramOrbitWeight_conjugate hkn M (spectralDiagonal x))).mpr
  have hs : Function.support (fun V => gramOrbitWeight hkn M
      (spectralConjugate V (spectralDiagonal x))) = Set.univ := by
    ext V
    simp only [Function.mem_support, Set.mem_univ, iff_true]
    exact (gramOrbitWeight_pos hkn M _).ne'
  rw [hs, measure_univ]
  exact zero_lt_one

/-- Composition of the concrete unitary conjugation action. -/
theorem spectralConjugate_mul {n : ℕ} (U V : Matrix.unitaryGroup (Fin n) ℂ) (X : PSDMatrix n) :
    spectralConjugate (U * V) X = spectralConjugate U (spectralConjugate V X) := by
  apply Subtype.ext
  simp only [spectralConjugate, Submonoid.coe_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- Haar averaging depends only on the actual ordered spectrum. -/
theorem integral_gramOrbitWeight_conjugate_eq_of_spectrum_eq {k n : ℕ}
    (hkn : n ≤ k) (M : CMatrix k n) {X Y : PSDMatrix n}
    (h : ascendingEigenvalues X = ascendingEigenvalues Y) :
    (∫ V, gramOrbitWeight hkn M (spectralConjugate V X) ∂unitaryHaar n) =
      ∫ V, gramOrbitWeight hkn M (spectralConjugate V Y) ∂unitaryHaar n := by
  obtain ⟨R, hR⟩ := (ascendingEigenvalues_eq_iff_unitary_conjugate X Y).mp h
  rw [← hR]
  simp_rw [← spectralConjugate_mul]
  exact (integral_unitaryHaar_mul_right n R
    (fun V => gramOrbitWeight hkn M (spectralConjugate V X))).symm

/-- Any PSD representative can be used in the spectral orbital integral. -/
theorem spectralOrbitWeight_ascendingEigenvalues {k n : ℕ}
    (hkn : n ≤ k) (M : CMatrix k n) (X : PSDMatrix n) :
    spectralOrbitWeight hkn M (ascendingEigenvalues X) =
      ∫ V, gramOrbitWeight hkn M (spectralConjugate V X) ∂unitaryHaar n := by
  exact integral_gramOrbitWeight_conjugate_eq_of_spectrum_eq hkn M
    (ascendingEigenvalues_spectralDiagonal (ascendingEigenvalues X))

@[simp] theorem spectralOrbitWeight_zero {k n : ℕ} (hkn : n ≤ k) (M : CMatrix k n) :
    spectralOrbitWeight hkn M (ascendingEigenvalues ⟨0, Matrix.PosSemidef.zero⟩) = 1 := by
  rw [spectralOrbitWeight_ascendingEigenvalues]
  have hz (V : Matrix.unitaryGroup (Fin n) ℂ) :
      spectralConjugate V (⟨0, Matrix.PosSemidef.zero⟩ : PSDMatrix n) =
        ⟨0, Matrix.PosSemidef.zero⟩ := by
    apply Subtype.ext
    simp [spectralConjugate]
  simp_rw [hz, gramOrbitWeight_zero]
  simp

/-- The positive Bochner orbital average equals its nonnegative integral. -/
theorem ofReal_spectralOrbitWeight_ascendingEigenvalues {k n : ℕ}
    (hkn : n ≤ k) (M : CMatrix k n) (X : PSDMatrix n) :
    ENNReal.ofReal (spectralOrbitWeight hkn M (ascendingEigenvalues X)) =
      ∫⁻ V, ENNReal.ofReal (gramOrbitWeight hkn M (spectralConjugate V X)) ∂unitaryHaar n := by
  rw [spectralOrbitWeight_ascendingEigenvalues]
  exact ofReal_integral_eq_lintegral_ofReal (integrable_gramOrbitWeight_conjugate hkn M X)
    (Eventually.of_forall fun _ => (gramOrbitWeight_pos hkn M _).le)

/-- Centered Gram paths are invariant under simultaneous conjugation at every time. -/
theorem IsComplexMatrixBrownian.map_gramPath_conjugate
    {Ω : Type*} [MeasurableSpace Ω] {k n : ℕ} {P : Measure Ω}
    {B : Time → Ω → CMatrix k n} (h : IsComplexMatrixBrownian P B)
    (T : Time) (V : Matrix.unitaryGroup (Fin n) ℂ) :
    P.map (fun ω (s : Set.Iic T) => spectralConjugate V (gram (B s ω))) =
      P.map (fun ω (s : Set.Iic T) => gram (B s ω)) := by
  let G : (Set.Iic T → CMatrix k n) → Set.Iic T → PSDMatrix n := fun w s => gram (w s)
  have hG : Measurable G := measurable_gramPath T
  have hpath : Measurable (fun ω (s : Set.Iic T) => B s ω) := Measurable.of_eval fun s => h.2.1 s
  have hrot : Measurable (fun ω (s : Set.Iic T) => B s ω * (V.val)ᴴ) :=
    Measurable.of_eval fun s =>
      ((continuous_id.matrix_mul continuous_const).measurable :
        Measurable (fun Z : CMatrix k n => Z * (V.val)ᴴ)).comp (h.2.1 s)
  have hm : P.map (fun ω (s : Set.Iic T) => B s ω * (V.val)ᴴ) =
      P.map (fun ω (s : Set.Iic T) => B s ω) := by
    simpa only [Matrix.UnitaryGroup.one_val, Matrix.one_mul, Matrix.UnitaryGroup.inv_val,
      star_eq_conjTranspose] using
      h.map_path_unitary T (1 : Matrix.unitaryGroup (Fin k) ℂ) V⁻¹
  have hg := congrArg (fun μ : Measure (Set.Iic T → CMatrix k n) => μ.map G) hm
  rw [Measure.map_map hG hrot, Measure.map_map hG hpath] at hg
  simpa only [G, Function.comp_def, gram_mul_unitary_adjoint] using hg

attribute [local irreducible] gramOrbitWeight spectralOrbitWeight ascendingEigenvalues spectralConjugate gram

/-- Right-Haar averaging gives the exact full-horizon likelihood for the
ordered eigenvalue path of the drifted matrix Gram process. -/
theorem IsComplexMatrixBrownian.map_spectralPath_drift
    {Ω : Type*} [MeasurableSpace Ω] {k n : ℕ} {P : Measure Ω}
    {B : Time → Ω → CMatrix k n} (h : IsComplexMatrixBrownian P B)
    (hkn : n ≤ k) (M : CMatrix k n) (T : Time) :
    P.map (fun ω (s : Set.Iic T) => ascendingEigenvalues (driftedGram B M s ω)) =
      (P.map (fun ω (s : Set.Iic T) => ascendingEigenvalues (gram (B s ω)))).withDensity
        (fun w : Set.Iic T → ClosedChamber n => ENNReal.ofReal
          (Real.exp (-driftEnergy M * (T : ℝ) / 2) * spectralOrbitWeight hkn M (w ⟨T, le_rfl⟩))) := by
  let _ : IsProbabilityMeasure P := h.1
  let τ : Set.Iic T := ⟨T, le_rfl⟩
  let c : ℝ := Real.exp (-driftEnergy M * (T : ℝ) / 2)
  have hc : 0 ≤ c := Real.exp_nonneg _
  let path : Ω → Set.Iic T → PSDMatrix n := fun ω s => gram (B s ω)
  let μ : Measure (Set.Iic T → PSDMatrix n) := P.map path
  let G : (Set.Iic T → PSDMatrix n) → Set.Iic T → ClosedChamber n :=
    fun w s => ascendingEigenvalues (w s)
  let A : Matrix.unitaryGroup (Fin n) ℂ → (Set.Iic T → PSDMatrix n) →
      Set.Iic T → PSDMatrix n := fun V w s => spectralConjugate V (w s)
  let L : (Set.Iic T → PSDMatrix n) → ℝ≥0∞ :=
    fun w => ENNReal.ofReal (c * gramOrbitWeight hkn M (w τ))
  let K : (Set.Iic T → ClosedChamber n) → ℝ≥0∞ :=
    fun w => ENNReal.ofReal (c * spectralOrbitWeight hkn M (w τ))
  have hpath : Measurable path := Measurable.of_eval fun s => measurable_gram.comp (h.2.1 s)
  have hG : Measurable G := Measurable.of_eval fun s =>
    (measurable_ascendingEigenvalues n).comp (measurable_pi_apply s)
  have hAm (V : Matrix.unitaryGroup (Fin n) ℂ) : Measurable (A V) :=
    Measurable.of_eval fun s => (measurable_spectralConjugate_fixed V).comp (measurable_pi_apply s)
  have hm : Measurable (fun X : PSDMatrix n => ENNReal.ofReal (c * gramOrbitWeight hkn M X)) :=
    ((measurable_gramOrbitWeight hkn M).const_mul c).ennreal_ofReal
  have hLm : Measurable L := by
    simpa only [L, Function.comp_def] using hm.comp (measurable_pi_apply τ)
  have hKm : Measurable K :=
    (((measurable_spectralOrbitWeight hkn M).comp (measurable_pi_apply τ)).const_mul c).ennreal_ofReal
  have hμ (V : Matrix.unitaryGroup (Fin n) ℂ) : μ.map (A V) = μ := by
    change (P.map path).map (A V) = P.map path
    rw [Measure.map_map (hAm V) hpath]
    simpa only [A, path, Function.comp_def] using h.map_gramPath_conjugate T V
  have hGA (V : Matrix.unitaryGroup (Fin n) ℂ) (w : Set.Iic T → PSDMatrix n) :
      G (A V w) = G w := by
    funext s
    exact ascendingEigenvalues_spectralConjugate V (w s)
  have hj : Measurable (Function.uncurry (fun V w => L (A V w))) :=
    hm.comp ((continuous_spectralConjugate n).measurable.comp
      (measurable_fst.prodMk ((measurable_pi_apply τ).comp measurable_snd)))
  have havg : ∀ w : Set.Iic T → PSDMatrix n,
      (∫⁻ V, L (A V w) ∂unitaryHaar n) = K (G w) := by
    intro w
    change (∫⁻ V, ENNReal.ofReal (c * gramOrbitWeight hkn M
      (spectralConjugate V (w τ))) ∂unitaryHaar n) =
      ENNReal.ofReal (c * spectralOrbitWeight hkn M (ascendingEigenvalues (w τ)))
    simp_rw [ENNReal.ofReal_mul hc]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← ofReal_spectralOrbitWeight_ascendingEigenvalues hkn M (w τ)]
  have hfixed (V : Matrix.unitaryGroup (Fin n) ℂ) :
      (μ.withDensity (fun w => L (A V w))).map G = (μ.withDensity L).map G :=
    map_withDensity_eq_of_invariant μ (A V) G L (hAm V) hG hLm (hμ V) (hGA V)
  have haverage := map_withDensity_average μ (unitaryHaar n) G hG
    (fun V w => L (A V w)) hj ((μ.withDensity L).map G) hfixed
  simp_rw [havg] at haverage
  rw [map_withDensity_comp μ G hG K hKm] at haverage
  have hshift : Measurable (fun ω (s : Set.Iic T) => driftedGram B M s ω) :=
    Measurable.of_eval fun s => measurable_gram.comp ((h.2.1 s).add measurable_const)
  have hd := congrArg (fun ν : Measure (Set.Iic T → PSDMatrix n) => ν.map G)
    (h.map_gramPath_drift hkn M T)
  rw [Measure.map_map hG hshift] at hd
  change P.map (fun ω (s : Set.Iic T) => ascendingEigenvalues (driftedGram B M s ω)) =
    (μ.withDensity L).map G at hd
  dsimp only [μ] at haverage
  rw [Measure.map_map hG hpath] at haverage
  simpa only [G, path, K, c, τ, Function.comp_def] using hd.trans haverage.symm

end
end MatrixBMDrift
