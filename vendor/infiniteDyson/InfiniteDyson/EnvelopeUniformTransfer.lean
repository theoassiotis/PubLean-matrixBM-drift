module

public import InfiniteDyson.UpperEnvelopeLimit
public import Mathlib.Topology.UniformSpace.Dini

/-! Compact uniform convergence and the squeeze transfer in Assiotis–Li,
arXiv:2609.26386v1, Proposition 8.15 and Corollary 8.16. Continuity and
identification of the infinite envelope limit are explicit inputs to Dini;
this module does not assume those steps were proved by pointwise convergence. -/

@[expose] public section
open Set Filter MeasureTheory
open scoped BigOperators ENNReal NNReal Topology
namespace InfiniteDyson
noncomputable section

/-- Deleting finitely many terms does not change compact uniform convergence. -/
theorem tendstoUniformlyOn_of_nat_shift {α : Type*} {s : Set α}
    {f : ℕ → α → ℝ} {g : α → ℝ} (N₀ : ℕ)
    (h : TendstoUniformlyOn (fun N => f (N+N₀)) g atTop s) :
    TendstoUniformlyOn f g atTop s := by
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  intro ε hε
  obtain ⟨M, hM⟩ := eventually_atTop.1 (h ε hε)
  refine eventually_atTop.2 ⟨M+N₀, ?_⟩
  intro N hN t ht
  have hh := hM (N-N₀) (by omega) t ht
  simpa only [Nat.sub_add_cancel (by omega : N₀ ≤ N)] using hh

/-- The exact uniform squeeze used to transfer the two envelope limits
to the original finite gap processes in Corollary 8.16. -/
theorem tendstoUniformlyOn_of_gap_envelopes {α : Type*} {s : Set α}
    {l u f : ℕ → α → ℝ} {g : α → ℝ}
    (hl : TendstoUniformlyOn l g atTop s) (hu : TendstoUniformlyOn u g atTop s)
    (horder : ∀ᶠ N in atTop, ∀ t ∈ s, l N t ≤ f N t ∧ f N t ≤ u N t) :
    TendstoUniformlyOn f g atTop s := by
  rw [Metric.tendstoUniformlyOn_iff] at hl hu ⊢
  intro ε hε
  filter_upwards [hl ε hε, hu ε hε, horder] with N hN₁ hN₂ ho t ht
  have hl' : |l N t-g t| < ε := by simpa only [Real.dist_eq, abs_sub_comm] using hN₁ t ht
  have hu' : |u N t-g t| < ε := by simpa only [Real.dist_eq, abs_sub_comm] using hN₂ t ht
  have hlow := (abs_lt.mp hl').1
  have hupp := (abs_lt.mp hu').2
  obtain ⟨h₁, h₂⟩ := ho t ht
  rw [Real.dist_eq]
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- Once the finite upper limit has been proved continuous, Dini upgrades
the already checked actual monotone pointwise limit to compact uniform
convergence. Early inactive coordinates are removed using support exhaustion. -/
theorem ae_upperEnvelopeGapLimit_uniform_of_continuous
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration Time m}
    {B : Particles Ω} {a : ℕ → FiniteRow} {x : ℤ → ℝ} {C β : ℝ} {U : ℕ → Particles Ω}
    (hcap : ∀ n i, (a n).HasGap i → realGaps (a n).positions i ≤ C) (hβ : 0 ≤ β)
    (hU : ∀ N, FiniteDysonSolution P F B β (upperEnvelopeRow a C hcap N).labels
      (upperEnvelopeRow a C hcap N).positions (U N))
    (hlim : ∀ i, Tendsto (fun N => (a N).padded i) atTop (𝓝 (x i : EReal)))
    (hcontinuous : ∀ᵐ ω ∂P, ∀ i, Continuous (fun t => (upperEnvelopeGapLimit a C hcap U i t ω).toReal)) :
    ∀ᵐ ω ∂P, ∀ i T, TendstoUniformlyOn
      (fun N t => realGaps (fun j => U N j t ω) i)
      (fun t => (upperEnvelopeGapLimit a C hcap U i t ω).toReal) atTop (Iic T) := by
  classical
  filter_upwards [upper_envelope_solution_gaps_antitone hcap hβ hU,
    ae_all_iff.mpr (fun N => (hU N).2), ae_upperEnvelopeGapLimit_toReal_tendsto hcap hβ hU hlim,
    hcontinuous] with ω hc hu ht hcont
  intro i T
  obtain ⟨N₀, hi⟩ := (eventually_mem_supGapSupport hlim i).exists
  have hiN (N : ℕ) : (upperEnvelopeRow a C hcap (N+N₀)).HasGap i :=
    (upperEnvelopeRow_hasGap_iff hcap _ i).mpr (supGapSupport_mono a (by omega) hi)
  have hFn (N : ℕ) : Continuous (fun t => realGaps (fun j => U (N+N₀) j t ω) i) :=
    (hu (N+N₀)).1 (i+1) (hiN N).2 |>.sub ((hu (N+N₀)).1 i (hiN N).1)
  have hpoint (t : Time) : Tendsto (fun N => realGaps (fun j => U (N+N₀) j t ω) i)
      atTop (𝓝 (upperEnvelopeGapLimit a C hcap U i t ω).toReal) := by
    have hh := (ht i t).comp (tendsto_add_atTop_nat N₀)
    convert hh using 1
    funext N
    change realGaps (fun j => U (N+N₀) j t ω) i =
      (if (upperEnvelopeRow a C hcap (N+N₀)).HasGap i then
        ENNReal.ofReal (realGaps (fun j => U (N+N₀) j t ω) i) else ⊤).toReal
    rw [ite_eq_left (hiN N), ENNReal.toReal_ofReal]
    exact (sub_pos.mpr ((hu (N+N₀)).2.1 t i (i+1) (hiN N).1 (hiN N).2 (by omega))).le
  have hs : IsCompact (Iic T : Set Time) := by
    have he : (Iic T : Set Time) = Icc 0 T := by
      ext t
      simp only [mem_Iic, mem_Icc]
      exact ⟨fun h => ⟨zero_le, h⟩, fun h => h.2⟩
    rw [he]
    exact isCompact_Icc
  apply tendstoUniformlyOn_of_nat_shift N₀
  apply Antitone.tendstoUniformlyOn_of_forall_tendsto hs
    (fun N => (hFn N).continuousOn) _ (hcont i).continuousOn (fun t _ => hpoint t)
  intro t _ N M hNM
  exact hc (N+N₀) (M+N₀) (by omega) ⟨i, supGapSupport_mono a (by omega) hi⟩
    t i (supGapSupport_mono a (by omega) hi)

/-- Dini for the increasing lower envelope after its deterministic regular
index. Identification with a continuous limit remains explicit. -/
theorem lower_gap_envelope_uniform_of_pointwise
    {L : ℕ → Time → ℝ} {g : Time → ℝ} (N₀ : ℕ)
    (hcont : ∀ N, Continuous (L (N+N₀)))
    (hmono : ∀ t, Monotone (fun N => L (N+N₀) t)) (hg : Continuous g)
    (hpoint : ∀ t, Tendsto (fun N => L (N+N₀) t) atTop (𝓝 (g t))) (T : Time) :
    TendstoUniformlyOn L g atTop (Iic T) := by
  have hs : IsCompact (Iic T : Set Time) := by
    have he : (Iic T : Set Time) = Icc 0 T := by
      ext t
      simp only [mem_Iic, mem_Icc]
      exact ⟨fun h => ⟨zero_le, h⟩, fun h => h.2⟩
    rw [he]
    exact isCompact_Icc
  apply tendstoUniformlyOn_of_nat_shift N₀
  exact Monotone.tendstoUniformlyOn_of_forall_tendsto hs
    (fun N => (hcont N).continuousOn) (fun t _ => hmono t) hg.continuousOn (fun t _ => hpoint t)

/-- Actual original finite-gap convergence follows from lower-envelope
uniform convergence and identification of the actual upper limit.
The upper finite comparisons and their Dini argument are discharged here;
only the infinite envelope limit identification and lower convergence
remain as explicit inputs. This is the transfer in Corollary 8.16. -/
theorem ae_original_gap_uniform_of_envelope_limits
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration Time m}
    {B Y : Particles Ω} {a : ℕ → FiniteRow} {x : ℤ → ℝ} {C β : ℝ}
    {U X L : ℕ → Particles Ω}
    (hcap : ∀ n i, (a n).HasGap i → realGaps (a n).positions i ≤ C) (hβ : 0 ≤ β)
    (hU : ∀ N, FiniteDysonSolution P F B β (upperEnvelopeRow a C hcap N).labels
      (upperEnvelopeRow a C hcap N).positions (U N))
    (hX : ∀ N, FiniteDysonSolution P F B β (a N).labels (a N).positions (X N))
    (hlim : ∀ i, Tendsto (fun N => (a N).padded i) atTop (𝓝 (x i : EReal)))
    (hcontinuous : ∀ᵐ ω ∂P, ∀ i, Continuous (fun t => (upperEnvelopeGapLimit a C hcap U i t ω).toReal))
    (hidentify : ∀ᵐ ω ∂P, ∀ i t, (upperEnvelopeGapLimit a C hcap U i t ω).toReal =
      realGaps (fun j => Y j t ω) i)
    (hlower : ∀ᵐ ω ∂P, ∀ i T, TendstoUniformlyOn
      (fun N t => realGaps (fun j => L N j t ω) i) (fun t => realGaps (fun j => Y j t ω) i) atTop (Iic T))
    (hbelow : ∀ᵐ ω ∂P, ∀ i, ∀ᶠ N in atTop, ∀ t,
      realGaps (fun j => L N j t ω) i ≤ realGaps (fun j => X N j t ω) i) :
    ∀ᵐ ω ∂P, ∀ i T, TendstoUniformlyOn
      (fun N t => realGaps (fun j => X N j t ω) i) (fun t => realGaps (fun j => Y j t ω) i) atTop (Iic T) := by
  filter_upwards [ae_upperEnvelopeGapLimit_uniform_of_continuous hcap hβ hU hlim hcontinuous,
    upper_envelope_solution_dominates_original_gaps hcap hβ hU hX, hidentify, hlower, hbelow]
    with ω hu hc hi hl hb
  intro i T
  have hu' : TendstoUniformlyOn (fun N t => realGaps (fun j => U N j t ω) i)
      (fun t => realGaps (fun j => Y j t ω) i) atTop (Iic T) := by
    simpa only [hi] using hu i T
  apply tendstoUniformlyOn_of_gap_envelopes (hl i T) hu'
  filter_upwards [hb i, eventually_mem_supGapSupport hlim i] with N hN hs t _
  exact ⟨hN t, hc N N le_rfl ⟨i, hs⟩ t i hs⟩

end
end InfiniteDyson
