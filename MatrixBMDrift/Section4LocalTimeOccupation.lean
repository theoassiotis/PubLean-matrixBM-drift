module

public import MatrixBMDrift.Section4GeneralScalarRegularity
public import MatrixBMDrift.AdjacentGibbsKernels
public import MatrixBMDrift.Section4InitialAdjacent
public import MatrixBMDrift.MarkovHistory
public import InterlacingDiffusions.Stochastic.LinearTraceOccupationFubini

/-! Deterministic-time adjacent Gibbs links avoid all cross-level contact
hyperplanes. Their continuous process versions therefore have zero Lebesgue
contact occupation. This does not assert nullity for regulator measures. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.LinearTraceOccupation

namespace MatrixBMDrift

/-- A real density on any measurable row region gives zero mass to an
individual coordinate hyperplane. No positivity or normalization is required. -/
theorem densityOn_ae_row_coordinate_ne {n : ℕ} (I : Set (Row n)) (f : Row n → ℝ)
    (i : Fin n) (c : ℝ) :
    ∀ᵐ x ∂densityOn volume I f, x i ≠ c := by
  have hReal : ∀ᵐ y : ℝ ∂volume, y ≠ c := by
    rw [ae_iff]
    simp
  have hPi := (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin n => (volume : Measure ℝ))
    (i := i)).eventually hReal
  have hVolume : ∀ᵐ x : Row n ∂volume, x i ≠ c := by
    simpa only [volume_pi] using hPi
  exact (ae_restrict_of_ae hVolume).filter_mono (withDensity_absolutelyContinuous _ _).ae_le

/-- A measurable version of a lower-link kernel transfers its pointwise
contact avoidance to the actual lower/upper two-level law. -/
theorem twoLevelLaw_ae_coordinate_ne {m n : ℕ} {M : Measure (Row m)}
    {S : Set (Row m)} {link : Row m → Measure (Row n)}
    (K : Kernel (Row m) (Row n)) [IsSFiniteKernel K]
    (hSupport : ∀ᵐ y ∂M, y ∈ S) (hK : ∀ y ∈ S, K y = link y)
    (i : Fin n) (j : Fin m)
    (hAvoid : ∀ y ∈ S, ∀ᵐ x ∂link y, x i ≠ y j) :
    ∀ᵐ p ∂twoLevelLaw M link, p.1 i ≠ p.2 j := by
  let G := ((Kernel.id ×ₖ K).map Prod.swap)
  have hGraph (y : Row m) : G y = (K y).map (fun x => (x,y)) := by
    ext A hA
    have hm : Measurable (fun x : Row n => (x,y)) := measurable_id.prodMk measurable_const
    rw [Kernel.map_apply' _ measurable_swap _ hA,
      Kernel.id_prod_apply' _ _ (measurable_swap hA),Measure.map_apply hm hA]
    rfl
  have hLaw : twoLevelLaw M link = M.bind G := by
    apply Measure.bind_congr_right
    filter_upwards [hSupport] with y hy
    exact (hGraph y).trans (congrArg (fun μ : Measure (Row n) => μ.map (fun x => (x,y)))
      (hK y hy)) |>.symm
  have hBad : MeasurableSet {p : Row n × Row m | p.1 i = p.2 j} :=
    measurableSet_eq_fun ((measurable_pi_apply i).comp measurable_fst)
      ((measurable_pi_apply j).comp measurable_snd)
  rw [ae_iff]
  simp only [not_not]
  rw [hLaw,Measure.bind_apply hBad G.measurable.aemeasurable]
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [hSupport] with y hy
  have hxy : Measurable (fun x : Row n => (x,y)) := measurable_id.prodMk measurable_const
  rw [hGraph y,hK y hy,Measure.map_apply hxy hBad]
  simpa only [not_not,preimage_ofPred_eq,Pi.zero_apply] using ae_iff.mp (hAvoid y hy)

namespace commonTwoLevelAssumptions
variable {n : ℕ} {D : DiffusionFamily} {rate : Row n} {θ : ℝ}
  {dualP : Time → ℝ → ℝ → ℝ} (h : commonTwoLevelAssumptions D rate θ dualP)

include h

/-- All specified lower/upper coordinates are distinct under the equal
Gibbs link law, even though its support permits contact geometrically. -/
theorem equal_twoLevelLaw_ae_coordinate_ne (M : Measure (Row n))
    (hM : M (positiveChamber n)ᶜ = 0) (i j : Fin n) :
    ∀ᵐ p ∂twoLevelLaw M (equalLevelLink D rate θ), p.1 i ≠ p.2 j := by
  let _ := equalLevelKernel_isMarkovKernel h.1 h.2.1 h.2.2.1 h.2.2.2.1
    h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1
  apply twoLevelLaw_ae_coordinate_ne (equalLevelKernel D rate θ) (ae_iff.mpr hM)
    (fun _ hy => equalLevelKernel_apply h.1 h.2.1 h.2.2.2.2.1
      h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 hy) i j
  intro y _
  exact densityOn_ae_row_coordinate_ne _ _ i (y j)

/-- The unequal Gibbs link likewise charges no specified adjacent
coordinate contact, for every strictly positive upper initial law. -/
theorem unequal_twoLevelLaw_ae_coordinate_ne (M : Measure (Row (n+1)))
    (hM : M (positiveChamber (n+1))ᶜ = 0) (i : Fin n) (j : Fin (n+1)) :
    ∀ᵐ p ∂twoLevelLaw M (unequalLevelLink D rate θ), p.1 i ≠ p.2 j := by
  let _ := unequalLevelKernel_isMarkovKernel h.1 h.2.1 h.2.2.1 h.2.2.2.1
    h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1
  apply twoLevelLaw_ae_coordinate_ne (unequalLevelKernel D rate θ) (ae_iff.mpr hM)
    (fun _ hy => unequalLevelKernel_apply h.1 h.2.1 h.2.2.2.2.1
      h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 hy) i j
  intro y _
  exact densityOn_ae_row_coordinate_ne _ _ i (y j)

end commonTwoLevelAssumptions

/-- Deterministic-time avoidance of a continuous measurable process gives
pathwise zero contact occupation, using a genuine jointly measurable
continuous modification and Fubini. -/
theorem ae_zero_occupation_of_fixedTime_avoidance
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    (Z : Time → Ω → ℝ) (hm : ∀ t, StronglyMeasurable (Z t))
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω))
    (hAvoid : ∀ t > 0, ∀ᵐ ω ∂P, Z t ω ≠ 0) :
    ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), Z r.toNNReal ω ≠ 0 := by
  obtain ⟨W,hWc,hWm,hEq⟩ := exists_joint_measurable_continuous_modification Z hm hc
  have hMeas : Measurable (fun p : ℝ × Ω => W p.1.toNNReal p.2) :=
    hWm.measurable.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)
  have hFixed : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), ∀ᵐ ω ∂P, W r.toNNReal ω ≠ 0 := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with r hr
    filter_upwards [hAvoid r.toNNReal (Real.toNNReal_pos.mpr hr),hEq] with ω hω heq
    rwa [heq]
  have hPaths := (Measure.ae_ae_comm (measurableSet_eq_fun hMeas measurable_const).compl).mp hFixed
  filter_upwards [hPaths,hEq] with ω hω heq
  simpa only [heq] using hω

/-- The actual evolved two-level law turns static link contact avoidance
into avoidance at every fixed observation time. -/
theorem HasTwoLevelProjection.ae_coordinate_ne_at_time
    {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ} {P : Measure Ω}
    {X : Time → Ω → Row n} {Y : Time → Ω → Row m}
    {M : Measure (Row m)} {link : Row m → Measure (Row n)}
    {d : Time → Row m → Row m → ℝ}
    (h : HasTwoLevelProjection P X Y M link d) (hXm : ∀ t, Measurable (X t))
    (i : Fin n) (j : Fin m)
    (hAvoid : ∀ N : Measure (Row m), N (positiveChamber m)ᶜ = 0 →
      ∀ᵐ p ∂twoLevelLaw N link, p.1 i ≠ p.2 j) (t : Time) :
    ∀ᵐ ω ∂P, X t ω i ≠ Y t ω j := by
  obtain ⟨Q,_,hMarkov,hInit,hPos,hLaw⟩ := h
  have hMarginal := hMarkov.map_eq_bind_initial t
  rw [hInit] at hMarginal
  have hSupport : (M.bind (Q.kernel t)) (positiveChamber m)ᶜ = 0 := by
    have hAe : ∀ᵐ y ∂P.map (Y t), y ∈ positiveChamber m :=
      (ae_map_iff (hMarkov.2.1 t).aemeasurable (measurableSet_positiveChamber m)).mpr
        (hPos.mono fun _ hp => hp t)
    have hs := ae_iff.mp hAe
    rwa [hMarginal] at hs
  have hNo := hAvoid (M.bind (Q.kernel t)) hSupport
  rw [← hLaw t] at hNo
  exact ae_of_ae_map ((hXm t).prodMk (hMarkov.2.1 t)).aemeasurable hNo

/-- Genuine pathwise zero contact occupation for a continuous two-level
projection with a density link. This uses the exact evolved laws, and makes
no assertion about occupation measured by another regulator. -/
theorem HasTwoLevelProjection.ae_zero_contact_occupation
    {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ} {P : Measure Ω}
    {X : Time → Ω → Row n} {Y : Time → Ω → Row m}
    {M : Measure (Row m)} {link : Row m → Measure (Row n)}
    {d : Time → Row m → Row m → ℝ}
    (h : HasTwoLevelProjection P X Y M link d) (hXm : ∀ t, Measurable (X t))
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (i : Fin n) (j : Fin m)
    (hAvoid : ∀ N : Measure (Row m), N (positiveChamber m)ᶜ = 0 →
      ∀ᵐ p ∂twoLevelLaw N link, p.1 i ≠ p.2 j) :
    ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)),
      X r.toNNReal ω i ≠ Y r.toNNReal ω j := by
  have hMarkov := h.choose_spec.2.1
  let : IsProbabilityMeasure P := hMarkov.1
  have hZ := ae_zero_occupation_of_fixedTime_avoidance
    (fun t ω => X t ω i-Y t ω j)
    (fun t => (((measurable_pi_apply i).comp (hXm t)).sub
      ((measurable_pi_apply j).comp (hMarkov.2.1 t))).stronglyMeasurable)
    (by
      filter_upwards [hXc,hYc] with ω hX hY
      exact ((continuous_apply i).comp hX).sub ((continuous_apply j).comp hY))
    (fun t _ => (h.ae_coordinate_ne_at_time hXm i j hAvoid t).mono
      fun _ he => sub_ne_zero.mpr he)
  simpa only [sub_ne_zero] using hZ

namespace commonTwoLevelAssumptions
variable {n : ℕ} {D : DiffusionFamily} {rate : Row n} {θ : ℝ}
  {dualP : Time → ℝ → ℝ → ℝ} (h : commonTwoLevelAssumptions D rate θ dualP)

include h

/-- The proved equal projection has zero Lebesgue contact occupation,
for arbitrary strict Gibbs initialization. -/
theorem equalProjection_ae_zero_contact_occupation
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Time → Ω → Row n} {M : Measure (Row n)}
    {d : Time → Row n → Row n → ℝ}
    (hProj : HasTwoLevelProjection P X Y M (equalLevelLink D rate θ) d)
    (hXm : ∀ t, Measurable (X t))
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω)) (i j : Fin n) :
    ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), X r.toNNReal ω i ≠ Y r.toNNReal ω j :=
  hProj.ae_zero_contact_occupation hXm hXc hYc i j
    (fun N hN => h.equal_twoLevelLaw_ae_coordinate_ne N hN i j)

/-- The unequal projection has the same pathwise zero occupation for
every specified pair of coordinates on its adjacent levels. -/
theorem unequalProjection_ae_zero_contact_occupation
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Time → Ω → Row n} {Y : Time → Ω → Row (n+1)} {M : Measure (Row (n+1))}
    {d : Time → Row (n+1) → Row (n+1) → ℝ}
    (hProj : HasTwoLevelProjection P X Y M (unequalLevelLink D rate θ) d)
    (hXm : ∀ t, Measurable (X t))
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω)) (i : Fin n) (j : Fin (n+1)) :
    ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), X r.toNNReal ω i ≠ Y r.toNNReal ω j :=
  hProj.ae_zero_contact_occupation hXm hXc hYc i j
    (fun N hN => h.unequal_twoLevelLaw_ae_coordinate_ne N hN i j)

end commonTwoLevelAssumptions

end MatrixBMDrift
