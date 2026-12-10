module

public import InfiniteDyson.TsaiPaddedLimitPositivitySource
public import InfiniteDyson.TsaiPaddedLimitPositivityGrid

/-! Literal deterministic restart and row-tail adapters for the local
positivity theorem. These preserve the actual gap equations and limits. -/

@[expose] public section
open Set Filter MeasureTheory
open scoped BigOperators NNReal Topology
namespace InfiniteDyson
noncomputable section

/-- Subtracting the equation at zero removes an arbitrary initial value
of the common driver. -/
theorem TsaiForcedGapEquation.normalized
    {β a : ℝ} {W X : Time → ℝ} {C : ℝ → Time → ℝ}
    (hX : TsaiForcedGapEquation β a W X C) (T : Time) :
    X T = X 0 + W T - W 0 + β * ∫ r in (0:ℝ)..(T:ℝ),
      (X r.toNNReal)⁻¹ - C (X r.toNNReal) r.toNNReal := by
  have hz := hX 0
  simp only [NNReal.coe_zero, intervalIntegral.integral_same, mul_zero, add_zero] at hz
  rw [hX T, hz]
  ring

/-- Restart the actual forced scalar equation at a deterministic time.
The force and driver are translated together. -/
theorem TsaiForcedGapEquation.shift
    {β a : ℝ} {W X : Time → ℝ} {C : ℝ → Time → ℝ}
    (hX : TsaiForcedGapEquation β a W X C)
    (hf : Continuous (fun t => (X t)⁻¹ - C (X t) t)) (s : Time) :
    TsaiForcedGapEquation β (X s) (fun t => W (s+t)-W s)
      (fun t => X (s+t)) (fun y t => C y (s+t)) := by
  let f := fun t => (X t)⁻¹ - C (X t) t
  have hi : Continuous (fun r : ℝ => f r.toNNReal) := hf.comp continuous_real_toNNReal
  intro T
  have htranslate : (∫ r in (0:ℝ)..(T:ℝ), f (s+r.toNNReal)) =
      ∫ r in (s:ℝ)..((s+T:Time):ℝ), f r.toNNReal := by
    calc
      _ = ∫ r in (0:ℝ)..(T:ℝ), f (r+(s:ℝ)).toNNReal := by
        apply intervalIntegral.integral_congr
        intro r hr
        rw [uIcc_of_le T.coe_nonneg] at hr
        have he : s+r.toNNReal = (r+(s:ℝ)).toNNReal := by
          apply NNReal.coe_injective
          rw [NNReal.coe_add, Real.coe_toNNReal r hr.1,
            Real.coe_toNNReal (r+(s:ℝ)) (by linarith [hr.1,s.coe_nonneg])]
          ring
        change f (s+r.toNNReal) = f (r+(s:ℝ)).toNNReal
        rw [he]
      _ = _ := by
        convert! intervalIntegral.integral_comp_add_right
          (fun r : ℝ => f r.toNNReal) (s:ℝ) (a:=0) (b:=(T:ℝ)) using 1
        simp only [zero_add,NNReal.coe_add]
        rw [add_comm (T:ℝ) (s:ℝ)]
  have hcancel : X (s+T) = X s + (W (s+T)-W s) + β *
      ((∫ r in (0:ℝ)..((s+T:Time):ℝ), f r.toNNReal) -
        ∫ r in (0:ℝ)..(s:ℝ), f r.toNNReal) := by
    rw [hX (s+T),hX s]
    dsimp [f]
    ring
  rw [intervalIntegral.integral_interval_sub_left (hi.intervalIntegrable _ _) (hi.intervalIntegrable _ _),
    ← htranslate] at hcancel
  exact hcancel

/-- The uniform compact-time lower density is preserved by deterministic
forward time translation. -/
theorem UniformGapLowerDensity.shift {ρ : ℝ} {z : Time → ℤ → ℝ}
    (hD : UniformGapLowerDensity ρ z) (s : Time) :
    UniformGapLowerDensity ρ (fun t i => z (s+t) i) := by
  intro T ε hε
  obtain ⟨M,hM⟩ := hD (s+T) ε hε
  exact ⟨M,fun m hm hm0 t ht => hM m hm hm0 (s+t) (add_le_add le_rfl ht)⟩

/-- Removing finitely many initial rows of a positive decreasing sequence
leaves its infimum unchanged. This permits treating the free zeroth iterate
separately from the lagged forced equations for all subsequent iterates. -/
theorem tsaiGapArrayLimit_nat_add
    {Q : ℕ → ℤ → Time → ℝ} (hQp : ∀ n i t, 0 < Q n i t)
    (hanti : ∀ i t, Antitone (fun n => Q n i t)) (k : ℕ) (i : ℤ) (t : Time) :
    tsaiGapArrayLimit (fun n => Q (n+k)) i t = tsaiGapArrayLimit Q i t := by
  apply tendsto_nhds_unique
    (tendsto_tsaiGapArrayLimit (fun n => hQp (n+k)) (fun i t =>
      (hanti i t).comp_monotone (fun _ _ h => Nat.add_le_add_right h k)) i t)
  exact (tendsto_tsaiGapArrayLimit hQp hanti i t).comp (tendsto_add_atTop_nat k)

end
end InfiniteDyson
