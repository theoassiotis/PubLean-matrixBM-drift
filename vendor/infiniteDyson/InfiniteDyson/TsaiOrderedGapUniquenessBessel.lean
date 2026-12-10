module

public import InfiniteDyson.TsaiDensityPropagationDrift
public import InfiniteDyson.BesselBlockProbabilities

/-! The compact-time Bessel displacement estimate used for the right
annulus in Tsai arXiv:1405.6692v3, Lemma 4.3 and (4.17). -/

@[expose] public section
open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal Topology

namespace InfiniteDyson

noncomputable section

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The backward coordinate displacement on a sufficiently short time
interval has a small average over every sufficiently large right annulus.
The interval starts at a deterministic time in the original noise. -/
theorem LowerDensityGapSolution.ae_tsaiOrdered_annulus_displacement
    {F : Filtration Time m} {B Y : Particles Ω} {β ρ₀ a : ℝ} {x : ℤ → ℝ}
    (hY : LowerDensityGapSolution P F B Y β ρ₀ x) (hB : BrownianFamily P F B)
    (hβ : 1 ≤ β) {s T h : Time} (hsT : s ≤ T) (hTh : T - s ≤ h)
    (hsmall : 4 * brownianPrefixMeanConstant * Real.sqrt (h : ℝ) +
      Real.sqrt (2 * β * (h : ℝ)) < a) :
    ∀ᵐ ω ∂P, ∃ K : ℕ, ∀ n ≥ K,
      (∑ i ∈ Finset.Ico (n : ℤ) (3 * n),
        (Y i T ω - gapPrefixInf (fun v => Y i v ω) s T)) ≤ a * (2 * (n : ℝ)) := by
  classical
  have hβ₀ : 0 ≤ β := by linarith
  let hBs := hB.deterministicShift s
  choose Q hQa hQ using fun i => exists_zero_bessel_gap hBs β hβ i
  let Z : ℤ → Ω → ℝ := fun i ω => besselPrefixSup (fun t => Q i t ω) 0 h
  obtain ⟨hind, hlaw⟩ := hBs.bessel_prefix_parity β hβ₀ Q
    (fun i => (hQ i).mono (fun _ hh => hh.1)) h
  have hInt (i : ℤ) (t : ℝ) : Integrable (fun ω => Real.exp (t * Z i ω)) P := by
    apply (hBs.integrable_exp_besselPrefix hβ₀ i (Q i) (hQa i) (hQ i) h t).congr
    filter_upwards [hQ i] with ω hq
    dsimp only [Z]
    rw [besselPrefixSup_zero_eq_compactPrefixAbs hq.1.2.1 h]
  have hmean : (∫ ω, Z 0 ω ∂P) < a := by
    have he : Z 0 =ᵐ[P] fun ω => compactPrefixAbs (fun t => Q 0 t ω) h := by
      filter_upwards [hQ 0] with ω hq
      exact besselPrefixSup_zero_eq_compactPrefixAbs hq.1.2.1 h
    rw [integral_congr_ae he]
    exact (hBs.integral_besselPrefix_le hβ₀ 0 (Q 0) (hQa 0) (hQ 0) h).2.trans_lt hsmall
  let A : ℕ → Unit → Finset ℤ := fun n _ => Finset.Ico (n : ℤ) (3 * n)
  have hcard (n : ℕ) (u : Unit) : ((A n u).card : ℝ) = 2 * (n : ℝ) := by
    have hh := Int.card_Ico_of_le (n : ℤ) (3 * n) (by omega)
    change ((Finset.Ico (n : ℤ) (3 * n)).card : ℝ) = _
    exact_mod_cast (show ((Finset.Ico (n : ℤ) (3 * n)).card : ℤ) = 2 * (n : ℤ) by omega)
  have hsum (c : ℝ) (hc : 0 < c) : Summable (fun ku : ℕ × Unit =>
      Real.exp (-c * (A ku.1 ku.2).card)) := by
    have hs := Real.summable_exp_nat_mul_iff.mpr (show -c * 2 < 0 by linarith)
    apply (hs.comp_injective (i := (Prod.fst : ℕ × Unit → ℕ)) (fun x y hxy =>
      Prod.ext hxy (Subsingleton.elim _ _))).congr
    intro ku
    simp only [Function.comp_apply, hcard]
    congr 1
    ring
  have hprob := ae_eventually_parity_block_sums_le (X := Z) hind (fun i => hlaw i 0)
    hInt A hsum hmean
  have hcomp := hY.ae_elapsed_bessel_bounds hβ₀ s T h hsT hTh Q hQ
  filter_upwards [hprob, hcomp] with ω hprob hcomp
  obtain ⟨K, hK⟩ := hprob
  refine ⟨K, fun n hn => ?_⟩
  calc
    _ ≤ ∑ i ∈ A n (), Z i ω := Finset.sum_le_sum fun i _ => (hcomp i).2
    _ ≤ a * (2 * (n : ℝ)) := by simpa only [hcard] using hK n hn ()

end
end InfiniteDyson
