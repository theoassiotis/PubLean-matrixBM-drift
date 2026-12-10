module

public import InfiniteDyson.DenseWegnerModelCorrespondenceCore
public import InfiniteDyson.DenseWegnerGUEInvertibility

/-! Actual normalized GUE models at every strict finite source, with
physical scale sqrt(n*t) and no supplied invertibility premise. -/

@[expose] public section
open Set Filter MeasureTheory Matrix Polynomial ProbabilityTheory
open InterlacingDiffusions
open scoped Topology BigOperators ENNReal NNReal
namespace InfiniteDyson
noncomputable section

def denseWegnerGUEPhysical {n : ℕ} (y : Fin n → ℝ) (t : ℝ)
    (V : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal (fun i => (y i:ℂ))+(Real.sqrt ((n:ℝ)*t):ℂ) • V

theorem measurable_denseWegnerGUEPhysical {n : ℕ} (y : Fin n → ℝ) (t : ℝ) :
    Measurable (denseWegnerGUEPhysical y t) := by
  exact (show Continuous (denseWegnerGUEPhysical y t) by unfold denseWegnerGUEPhysical; fun_prop).measurable

private theorem denseWegner_diagonal_hermitian {n : ℕ} (y : Fin n → ℝ) :
    (Matrix.diagonal (fun i => (y i:ℂ))).IsHermitian :=
  Matrix.isHermitian_diagonal_iff.mpr fun i => Complex.conj_ofReal (y i)

private theorem denseWegner_real_smul_hermitian {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (r : ℝ) : ((r:ℂ) • A).IsHermitian :=
  hA.smul (by simp [IsSelfAdjoint])

theorem denseWegnerGUEPhysical_hermitian {n : ℕ} (y : Fin n → ℝ) (t : ℝ)
    {V : Matrix (Fin n) (Fin n) ℂ} (hV : V.IsHermitian) :
    (denseWegnerGUEPhysical y t V).IsHermitian :=
  (denseWegner_diagonal_hermitian y).add
    (denseWegner_real_smul_hermitian hV (Real.sqrt ((n:ℝ)*t)))

/-- Exact normalization of the physical deformed GUE into the fixed-energy
shift covered by the checked GUE invertibility theorem. -/
theorem denseWegnerGUEPhysical_normalizedShift {n : ℕ} (hn : 0 < n)
    (y : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (E : ℝ) (V : Matrix (Fin n) (Fin n) ℂ) :
    denseWegnerNormalizedShift n t E (denseWegnerGUEPhysical y t) V=
      ((Real.sqrt ((n:ℝ)*t))⁻¹:ℂ) • Matrix.diagonal (fun i => (y i:ℂ))+V-
        ((E/Real.sqrt ((n:ℝ)*t):ℝ):ℂ) • 1 := by
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  have hs : (Real.sqrt ((n:ℝ)*t):ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (mul_pos hnR ht)))
  unfold denseWegnerNormalizedShift denseWegnerGUEPhysical
  simp only [smul_sub,smul_add,smul_smul,Complex.ofReal_inv,inv_mul_cancel₀ hs,one_smul]
  congr 1
  congr 1
  push_cast
  ring

/-- The actual source-normalized model exists at every finite size,
including size zero, from the constructed GUE and its proved invertibility. -/
def denseWegnerGUEModel {n : ℕ} (y : Fin n → ℝ) (t : ℝ) (ht : 0 < t) :
    DenseWegnerNormalizedMatrixModel (Configuration.ofTuple y) t where
  size := n
  mass_eq_size := Configuration.hasCardinality_ofTuple y
  law := denseGUELaw n
  probability := inferInstance
  physical := denseWegnerGUEPhysical y t
  measurable_physical := measurable_denseWegnerGUEPhysical y t
  hermitian := by
    intro E
    filter_upwards [denseGUELaw_ae_hermitian n] with V hV
    unfold denseWegnerNormalizedShift
    simpa only [Complex.ofReal_inv] using denseWegner_real_smul_hermitian
      ((denseWegnerGUEPhysical_hermitian y t hV).sub
        (denseWegner_real_smul_hermitian Matrix.isHermitian_one E))
      ((Real.sqrt ((n:ℝ)*t))⁻¹)
  invertible := by
    intro E
    by_cases hn : n=0
    · subst n
      exact Eventually.of_forall fun V => by simp [Matrix.det_isEmpty]
    · let A : Matrix (Fin n) (Fin n) ℂ :=
        ((Real.sqrt ((n:ℝ)*t))⁻¹:ℂ) • Matrix.diagonal (fun i => (y i:ℂ))
      have hA : A.IsHermitian := by
        dsimp [A]
        simpa only [Complex.ofReal_inv] using
          denseWegner_real_smul_hermitian (denseWegner_diagonal_hermitian y)
            ((Real.sqrt ((n:ℝ)*t))⁻¹)
      filter_upwards [denseGUELaw_ae_isUnit_det_deformed n A hA (E/Real.sqrt ((n:ℝ)*t))] with V hV
      rw [denseWegnerGUEPhysical_normalizedShift (Nat.pos_of_ne_zero hn) y ht]
      exact hV

/-- A canonical intrinsic Hermitian representative of the physical matrix.
The projection only changes the raw null set outside the GUE Hermitian support. -/
def denseWegnerGUEIntrinsicPhysical {n : ℕ} (y : Fin n → ℝ) (t : ℝ)
    (V : Matrix (Fin n) (Fin n) ℂ) : CauchyMoments.HermitianMatrix n :=
  selfAdjointPart ℝ (denseWegnerGUEPhysical y t V)

theorem measurable_denseWegnerGUEIntrinsicPhysical {n : ℕ} (y : Fin n → ℝ) (t : ℝ) :
    Measurable (denseWegnerGUEIntrinsicPhysical y t) := by
  have hc : Continuous (denseWegnerGUEIntrinsicPhysical y t) := by
    apply continuous_induced_rng.mpr
    change Continuous (fun V : Matrix (Fin n) (Fin n) ℂ =>
      (selfAdjointPart ℝ (denseWegnerGUEPhysical y t V) : Matrix (Fin n) (Fin n) ℂ))
    simp only [selfAdjointPart_apply_coe]
    unfold denseWegnerGUEPhysical
    fun_prop
  exact hc.measurable

theorem denseWegnerGUEIntrinsicPhysical_ae_coe {n : ℕ} (y : Fin n → ℝ) (t : ℝ) :
    ∀ᵐ V ∂denseGUELaw n, (denseWegnerGUEIntrinsicPhysical y t V : Matrix (Fin n) (Fin n) ℂ)=
      denseWegnerGUEPhysical y t V := by
  filter_upwards [denseGUELaw_ae_hermitian n] with V hV
  exact (denseWegnerGUEPhysical_hermitian y t hV).isSelfAdjoint.coe_selfAdjointPart_apply ℝ

/-- The intrinsic physical law used by the native one-time spectral image. -/
def denseWegnerGUEPhysicalLaw {n : ℕ} (y : Fin n → ℝ) (t : ℝ) :
    Measure (CauchyMoments.HermitianMatrix n) :=
  (denseGUELaw n).map (denseWegnerGUEIntrinsicPhysical y t)


instance denseWegnerGUEPhysicalLaw_probability {n : ℕ} (y : Fin n → ℝ) (t : ℝ) :
    IsProbabilityMeasure (denseWegnerGUEPhysicalLaw y t) := by
  unfold denseWegnerGUEPhysicalLaw
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_denseWegnerGUEIntrinsicPhysical y t).aemeasurable).mpr inferInstance

end
end InfiniteDyson
