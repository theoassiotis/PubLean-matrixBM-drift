module
public import MatrixBMDrift.AppendixAGlobalConditionedCoordinateProducts
public import MatrixBMDrift.AppendixAGlobalArbitraryUniquenessGlobal

/-! # Explicit compact-exit localization of the actual conditioned law -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators
namespace MatrixBMDrift

/-- The actual row history has an explicit increasing sequence of bounded
compact-chart stopping times. -/
def appendixConditionedLocalizationClock (n k : ℕ) : EnsemblePath n → Time :=
  appendixCompactExit (appendixCompactChart n k) observe ((k : Time)+1)

theorem appendixConditionedLocalizationClock_isStoppingTime (n k : ℕ) :
    IsStoppingTime (appendixObservationFiltration n)
      (fun w => (appendixConditionedLocalizationClock n k w : WithTop Time)) :=
  appendixCompactExit_isStoppingTime _ _

theorem monotone_appendixConditionedLocalizationClock {n : ℕ} (hn : 0<n) (w : EnsemblePath n) :
    Monotone (fun k => appendixConditionedLocalizationClock n k w) := by
  intro k l hkl
  exact appendixCompactExit_mono _ _ (monotone_appendixCompactChart n hkl)
    (appendixCompactChart_compl_nonempty hn l) observe _ _ (by exact_mod_cast Nat.add_le_add_right hkl 1) w

/-- A continuous noncolliding chamber path has every fixed finite prefix
strictly inside all sufficiently large explicit charts, so the capped exits
are eventually exactly their deterministic cap. -/
theorem appendixCompactExit_eventually_eq_cap_of_noCollision {n : ℕ} (hn : 0<n)
    (w : EnsemblePath n) (hw : w ∈ noCollision (Ioi 0)) (T : Time) :
    ∀ᶠ k : ℕ in atTop, appendixCompactExit (appendixCompactChart n k) observe T w = T := by
  have hc : Continuous (fun t => observe t w) := continuous_pi (fun i => (w i).property)
  let C := (fun t => observe t w) '' Icc (0 : Time) T
  have hC : IsCompact C := isCompact_Icc.image hc
  have hCP : C ⊆ positiveChamber n := by
    rintro y ⟨t,_,rfl⟩
    exact hw t
  obtain ⟨N,hN⟩ := appendixCompactChart_eventually_contains_compact hC hCP
  apply eventually_atTop.mpr
  refine ⟨N,fun k hk => ?_⟩
  apply appendixCompactExit_eq_cap_of_prefix_interior _ (appendixCompactChart_compl_nonempty hn k) observe T w hc
  intro t ht
  exact hN k hk ⟨t,⟨bot_le,ht⟩,rfl⟩

theorem appendixConditionedLocalizationClock_tendsto_of_noCollision {n : ℕ} (hn : 0<n)
    (w : EnsemblePath n) (hw : w ∈ noCollision (Ioi 0)) :
    Tendsto (fun k => appendixConditionedLocalizationClock n k w) atTop atTop := by
  apply tendsto_atTop.mpr
  intro T
  obtain ⟨N,hN⟩ := eventually_atTop.mp (appendixCompactExit_eventually_eq_cap_of_noCollision hn w hw T)
  apply eventually_atTop.mpr
  refine ⟨max N ⌈(T : ℝ)⌉₊,fun k hk => ?_⟩
  have hTk : T ≤ (k : Time)+1 := by
    have hceil : (⌈(T : ℝ)⌉₊ : ℝ) ≤ k := by exact_mod_cast (le_max_right N ⌈(T : ℝ)⌉₊).trans hk
    exact_mod_cast (show (T : ℝ) ≤ (k : ℝ)+1 from (Nat.le_ceil (T : ℝ)).trans (hceil.trans (by linarith)))
  have hh := appendixCompactExit_mono (appendixCompactChart n k) (appendixCompactChart n k) (Subset.refl _)
    (appendixCompactChart_compl_nonempty hn k) observe T ((k : Time)+1) hTk w
  rw [hN k ((le_max_left N ⌈(T : ℝ)⌉₊).trans hk)] at hh
  exact hh

/-- Actual eternal conditioning already guarantees compact-exit exhaustion
pathwise on one probability-one event. No singular SDE law identification or
nonexplosion assumption is used for this canonical path-law statement. -/
theorem appendixConditioned_localization_clocks_exhaust {n : ℕ} (hn : 0<n)
    (P : Measure (EnsemblePath n)) :
    ∀ᵐ w ∂ProbabilityTheory.cond P (noCollision (Ioi 0)),
      (∀ T : Time, ∀ᶠ k : ℕ in atTop, appendixCompactExit (appendixCompactChart n k) observe T w = T) ∧
      Tendsto (fun k => appendixConditionedLocalizationClock n k w) atTop atTop := by
  filter_upwards [ProbabilityTheory.ae_cond_mem (measurableSet_noCollision isOpen_Ioi)] with w hw
  exact ⟨fun T => appendixCompactExit_eventually_eq_cap_of_noCollision hn w hw T,
    appendixConditionedLocalizationClock_tendsto_of_noCollision hn w hw⟩

/-- Section 3's actual positive survival determinant discharges regularity
throughout the ordered chamber, without extra boundary classification hypotheses. -/
theorem DiffusionFamily.IsAdmissible.orderedIn_subset_appendixRegularDomain
    {D : DiffusionFamily} (hD : D.IsAdmissible) (hAO : D.AsymptoticallyOrdered)
    {n : ℕ} (rate : Row n) (horder : StrictMono rate) (hr : ∀ i, 0 ≤ rate i) :
    orderedIn D.interval n ⊆ appendixRegularDomain D rate := by
  obtain ⟨Q,hQ,_⟩ := section3 n D rate hD hAO horder hr
  intro y hy
  exact ⟨hy.1,(hQ y hy).1.ne'⟩

/-- On the paper's positive half-line, the explicit chart clocks localize the
actual conditioned tensor martingale problem and increase to infinity a.s. -/
theorem DiffusionFamily.IsAdmissible.appendixConditioned_localSmooth_tensor_exhaustion
    {D : DiffusionFamily} (hD : D.IsAdmissible) (hAO : D.AsymptoticallyOrdered)
    (hI : D.interval = Ioi 0) {n : ℕ} (hn : 0<n)
    (rate : Row n) (horder : StrictMono rate) (hr : ∀ i, 0 ≤ rate i)
    (x : Row n) (hx : x ∈ positiveChamber n)
    (f : Fin n → ℝ → ℝ) (hf : ∀ i, ContDiffOn ℝ ((⊤:ℕ∞):WithTop ℕ∞) (f i) D.interval) :
    let Q := ProbabilityTheory.cond (independentLaw (fun i => D.paths (rate i)) x) (noCollision D.interval)
    (∀ᶠ k : ℕ in atTop,
      Martingale (appendixCanonicalStoppedTensorCompensator D rate x f (appendixCompactChart n k) ((k : Time)+1))
        (appendixObservationFiltration n) Q ∧
      (∀ w, Continuous (fun t => appendixCanonicalStoppedTensorCompensator D rate x f (appendixCompactChart n k) ((k : Time)+1) t w)) ∧
      (∀ᵐ w ∂Q, ∀ t, appendixCanonicalStoppedTensorCompensator D rate x f (appendixCompactChart n k) ((k : Time)+1) t w =
        appendixStoppedSingularTensorCompensator D rate x f (appendixCompactChart n k) ((k : Time)+1) t w)) ∧
      (∀ᵐ w ∂Q, Tendsto (fun k => appendixConditionedLocalizationClock n k w) atTop atTop) := by
  dsimp only
  have hch (k) : appendixCompactChart n k ⊆ orderedIn D.interval n := by
    intro y hy
    have hp := appendixCompactChart_subset_positiveChamber n k hy
    exact ⟨fun i => by rw [hI]; exact hp.1 i,hp.2⟩
  refine ⟨?_,?_⟩
  · filter_upwards [eventually_mem_appendixCompactChart x hx] with k hk
    let l : Row n := fun _ => 1/((k : ℝ)+1)
    let u : Row n := fun _ => (k : ℝ)+1
    have hlu (i : Fin n) : l i ≤ u i := (hk.1 i).1.trans (hk.1 i).2
    have hseg (i : Fin n) : Icc (l i) (u i) ⊆ D.interval := by
      intro z hz
      rw [hI]
      exact (by positivity : 0 < 1/((k : ℝ)+1)).trans_le hz.1
    exact hD.appendixConditioned_stopped_localSmooth_tensor_martingale hAO rate horder hr x l u hlu hseg
      (appendixCompactChart n k) (isCompact_appendixCompactChart n k) hk (fun y hy i => hy.1 i)
      ((hch k).trans (hD.orderedIn_subset_appendixRegularDomain hAO rate horder hr)) (hch k) f hf ((k : Time)+1)
  · have hh := appendixConditioned_localization_clocks_exhaust hn (independentLaw (fun i => D.paths (rate i)) x)
    simpa only [hI] using hh.mono (fun _ hw => hw.2)

/-- The exact finite-prefix cap equality for Section 3's actual conditioned
independent law on the paper's positive half-line. -/
theorem appendixConditioned_actual_chart_exits_eventually_eq_cap
    (D : DiffusionFamily) (hI : D.interval = Ioi 0) {n : ℕ} (hn : 0<n) (rate x : Row n) :
    ∀ᵐ w ∂ProbabilityTheory.cond (independentLaw (fun i => D.paths (rate i)) x) (noCollision D.interval),
      ∀ T : Time, ∀ᶠ k : ℕ in atTop, appendixCompactExit (appendixCompactChart n k) observe T w = T := by
  have hh := appendixConditioned_localization_clocks_exhaust hn (independentLaw (fun i => D.paths (rate i)) x)
  simpa only [hI] using hh.mono (fun _ hw => hw.1)

/-- On every finite prefix the concrete stopped compensators eventually equal
the unrestricted literal generator compensator at every time simultaneously.
This is pathwise localization on the actual law, with no global martingale or
uniform-integrability claim. -/
theorem DiffusionFamily.IsAdmissible.appendixConditioned_tensor_compensators_eventually_unstopped
    {D : DiffusionFamily} (hD : D.IsAdmissible) (hI : D.interval = Ioi 0)
    {n : ℕ} (hn : 0<n) (rate x : Row n) (hr : ∀ i, 0 ≤ rate i)
    (hx : ∀ i, x i ∈ D.interval) (f : Fin n → ℝ → ℝ) :
    ∀ᵐ w ∂ProbabilityTheory.cond (independentLaw (fun i => D.paths (rate i)) x) (noCollision D.interval),
      ∀ T : Time, ∀ᶠ k : ℕ in atTop, ∀ t ≤ T,
        appendixCanonicalStoppedTensorCompensator D rate x f (appendixCompactChart n k) ((k : Time)+1) t w =
          appendixRowTestCompensator (appendixTensorTest f) (appendixSingularTensorGenerator D rate f) x t w := by
  let Q := ProbabilityTheory.cond (independentLaw (fun i => D.paths (rate i)) x) (noCollision D.interval)
  have hstart : ∀ᵐ w ∂Q, observe 0 w = x :=
    (independentLaw_ae_start hD hr hx).filter_mono ProbabilityTheory.cond_absolutelyContinuous.ae_le
  have hclock : ∀ᵐ w ∂Q, Tendsto (fun k => appendixConditionedLocalizationClock n k w) atTop atTop := by
    simpa only [Q,hI] using
      (appendixConditioned_localization_clocks_exhaust hn (independentLaw (fun i => D.paths (rate i)) x)).mono (fun _ hw => hw.2)
  filter_upwards [hstart,hclock] with w hw hq T
  filter_upwards [(tendsto_atTop.mp hq) T] with k hk t ht
  have he : w ∈ {w : EnsemblePath n | observe 0 w = x} := hw
  simp only [appendixCanonicalStoppedTensorCompensator,indicator_of_mem he,
    appendixStoppedSingularTensorCompensator,appendixStoppedRowTestCompensator]
  dsimp only [appendixConditionedLocalizationClock] at hk
  rw [min_eq_left (ht.trans hk)]

end MatrixBMDrift
