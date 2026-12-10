module

public import MatrixBMDrift.Section4LocalTimeDrivers
public import MatrixBMDrift.ReflectedItoCompatibility
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianRestartVector
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ScalarTimeShiftPrefix

/-! Literal deterministic-time restart operations on the original space,
and transport of the receiving paper's actual uniform Itô sums. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw
open LaguerreGeneral.Internal MatrixBougerol.CanonicalItoTimeShift
open MatrixBougerol.CanonicalItoLeftSum
namespace MatrixBMDrift

/-- The original path observed after the deterministic restart time. -/
def besqArrayRestartPath {Ω : Type*} {n : ℕ}
    (X : Time → Ω → HalfArray n) (s : Time) : Time → Ω → HalfArray n :=
  fun t ω => X (s+t) ω

/-- Actual recentered original drivers, without replacing the sample space. -/
def besqArrayRestartDriver {Ω : Type*} {n : ℕ}
    (W : Time → Ω → HalfArray n) (s : Time) : Time → Ω → HalfArray n :=
  fun t ω => W (s+t) ω-W s ω

/-- The actual increments of each original wall push. -/
def besqArrayRestartPush {Ω : Type*} {n : ℕ}
    (L : Time → Ω → HalfArray n) (s : Time) : Time → Ω → HalfArray n :=
  fun t ω => L (s+t) ω-L s ω

@[simp] theorem besqArrayRestartPath_zero {Ω : Type*} {n : ℕ}
    (X : Time → Ω → HalfArray n) (s : Time) : besqArrayRestartPath X s 0=X s := by
  funext ω
  exact congrArg (fun t => X t ω) (add_zero s)

/-- Recentered regulators preserve the original wall-contact condition. -/
theorem IsWallRegulator.deterministicRestart
    {x K : Time → ℝ} {wall : Option (Time → ℝ)}
    (h : IsWallRegulator x wall K) (s : Time) :
    IsWallRegulator (fun t => x (s+t))
      (wall.map fun w t => w (s+t)) (fun t => K (s+t)-K s) := by
  refine ⟨by simp,h.2.1.comp (continuous_const.add continuous_id) |>.sub continuous_const,
    fun u v huv => by simpa only [add_comm] using
      sub_le_sub_right (h.2.2.1 (add_le_add_right huv s)) (K s),?_,?_⟩
  · intro hNone t
    have hn : wall=none := by simpa using hNone
    dsimp only
    rw [h.2.2.2.1 hn (s+t),h.2.2.2.1 hn s,sub_self]
  · intro w hw u v huv hAway
    obtain ⟨w₀,hw₀,rfl⟩ := Option.mem_map.mp hw
    have he := h.2.2.2.2 w₀ hw₀ (s+u) (s+v) (by gcongr) (by
      intro z hz
      have hs : s ≤ z := (le_add_of_nonneg_right (zero_le : 0 ≤ u)).trans hz.1
      have he : s+(z-s)=z := add_tsub_cancel_of_le hs
      have hlu : u ≤ z-s := by
        apply le_of_add_le_add_left (a := s)
        simpa only [he] using hz.1
      have hrv : z-s ≤ v := by
        have hh := tsub_le_tsub_right hz.2 s
        simpa only [add_tsub_cancel_left] using hh
      simpa only [he] using hAway (z-s) ⟨hlu,hrv⟩)
    exact congrArg (·-K s) he

 theorem IsRegulator.deterministicRestart
    {n : ℕ} {j : Particle n} {neighbor : Option (ℕ × ℕ)}
    {X : Time → HalfArray n} {K : Time → ℝ}
    (h : IsRegulator j neighbor X K) (s : Time) :
    IsRegulator j neighbor (fun t => X (s+t)) (fun t => K (s+t)-K s) := by
  simpa only [IsRegulator,Option.map_map,Function.comp_def] using IsWallRegulator.deterministicRestart h s

/-- Genuine deterministic Itô transport. The shifted uniform sums converge
to the increment of the actual continuous compensator on the same probability
space and the literally shifted original filtration. -/
theorem itoSum_deterministicRestart_of_limit
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B K D : Time → Ω → ℝ}
    (hB : IsBrownianReal B P) (ℱ : Filtration Time mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P)
    (hKa : StronglyAdapted ℱ K)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω))
    (hDc : ∀ᵐ ω ∂P, Continuous (fun t => D t ω))
    (hD : ∀ t, TendstoInMeasure P (itoSum K B t) atTop (D t))
    (s t : Time) :
    TendstoInMeasure P
      (itoSum (fun u ω => K (s+u) ω) (fun u ω => B (s+u) ω-B s ω) t)
      atTop (fun ω => D (s+t) ω-D s ω) := by
  have hEq := ae_eq_continuousLocalIto_of_itoSum hB ℱ hBa hind hKa hKc hDc hD
  have hShift := continuousLocalIto_timeShift hB ℱ hBa hind K hKa hKc s
  have hIto := continuousLocalIto_leftSum_tendstoInMeasure
    (shiftedBrownian_isBrownian hB s) (shiftedFiltration ℱ s)
    (shiftedBrownian_adapted ℱ B hBa s) (shiftedBrownian_increment_indep ℱ B hind s)
    (shiftedIntegrand K s) (shiftedIntegrand_adapted ℱ K hKa s)
    (shiftedIntegrand_continuous K hKc s) t
  rw [← itoSum_eq_randomLeftSum] at hIto
  apply TendstoInMeasure.congr_right _ hIto
  filter_upwards [hEq,hShift] with ω he hs
  rw [← hs t,← he (s+t),← he s]

end MatrixBMDrift
