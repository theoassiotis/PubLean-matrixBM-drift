module

public import InfiniteDyson.TsaiGapDisplacement
public import InfiniteDyson.RegularReciprocal

/-! Exact label and spatial reflection for the negative side of Lemma 8.17.
Particle labels reflect by i ↦ −i; gap labels reflect by i ↦ −i−1. -/

@[expose] public section
open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal Topology

namespace InfiniteDyson
noncomputable section

/-- Spatial sign change with integer particle-label reflection. -/
def particleReflection {Ω : Type*} (X : Particles Ω) : Particles Ω :=
  fun i t ω => -X (-i) t ω

/-- Reflection of a deterministic initial row. -/
def rowReflection (x : ℤ → ℝ) : ℤ → ℝ := fun i => -x (-i)

/-- The induced half-integer gap-label reflection. -/
def gapReflection (l : ℤ → ℝ) : ℤ → ℝ := fun i => l (-i-1)

@[simp] theorem particleReflection_apply {Ω : Type*} (X : Particles Ω) (i : ℤ) (t : Time) (ω : Ω) :
    particleReflection X i t ω = -X (-i) t ω := rfl

@[simp] theorem rowReflection_apply (x : ℤ → ℝ) (i : ℤ) : rowReflection x i = -x (-i) := rfl

@[simp] theorem realGaps_rowReflection (x : ℤ → ℝ) (i : ℤ) :
    realGaps (rowReflection x) i = realGaps x (-i-1) := by
  simp only [realGaps, rowReflection]
  rw [show -(i+1) = -i-1 by omega, show (-i-1)+1 = -i by omega]
  ring

/-- Reflection preserves the supplied Brownian family and its common past. -/
theorem BrownianFamily.reflection
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration Time m} {B : Particles Ω} (hB : BrownianFamily P F B) :
    BrownianFamily P F (particleReflection B) := by
  refine ⟨fun i => ⟨(hB.1 (-i)).1.neg, (hB.1 (-i)).2.neg⟩, ?_, ?_⟩
  · exact (hB.2.1.precomp (show Function.Injective (fun i : ℤ => -i) from neg_injective)).comp
      (fun _ (f : Time → ℝ) => fun t => -f t)
      (fun _ => measurable_pi_iff.mpr (fun t => (measurable_pi_apply t).neg))
  · intro s t hst
    apply indep_of_indep_of_le_right (hB.2.2 s t hst)
    apply MeasurableSpace.comap_le_comap_of_eq_comp
      (fun f : ℤ → ℝ => fun i => -f (-i))
      (measurable_pi_iff.mpr (fun i => (measurable_pi_apply (-i)).neg))
    funext ω i
    dsimp only [particleReflection, Function.comp_def]
    ring

/-- Negated integer labels as an actual finite set. -/
def reflectedLabels (I : Finset ℤ) : Finset ℤ := I.image (fun i => -i)

@[simp] theorem mem_reflectedLabels (I : Finset ℤ) (i : ℤ) :
    i ∈ reflectedLabels I ↔ -i ∈ I := by
  simp only [reflectedLabels, Finset.mem_image, neg_eq_iff_eq_neg]
  simp

theorem reflectedLabels_Icc (L U : ℤ) : reflectedLabels (Finset.Icc L U) = Finset.Icc (-U) (-L) := by
  ext i
  simp only [mem_reflectedLabels, Finset.mem_Icc]
  omega

/-- The reflected drift has exactly the opposite spatial sign. -/
theorem finiteDrift_reflection (I : Finset ℤ) (x : ℤ → ℝ) (i : ℤ) :
    finiteDrift (reflectedLabels I) (rowReflection x) i = -finiteDrift I x (-i) := by
  classical
  unfold finiteDrift
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_equiv (Equiv.neg ℤ)
  · intro j
    simp only [Finset.mem_erase, mem_reflectedLabels, Equiv.neg_apply]
    constructor <;> rintro ⟨h, hm⟩ <;> refine ⟨?_, hm⟩ <;> omega
  · intro j hj
    change (-x (-i) - -x (-j))⁻¹ = -(x (-i) - x (-j))⁻¹
    rw [show -x (-i) - -x (-j) = -(x (-i) - x (-j)) by ring, inv_neg]

/-- Reflection of an actual finite solution, with the same inverse temperature
and the same filtration. -/
theorem FiniteDysonSolution.reflection
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration Time m} {B X : Particles Ω} {β : ℝ} {I : Finset ℤ} {x : ℤ → ℝ}
    (hX : FiniteDysonSolution P F B β I x X) :
    FiniteDysonSolution P F (particleReflection B) β (reflectedLabels I)
      (rowReflection x) (particleReflection X) := by
  refine ⟨fun i hi => (hX.1 (-i) ((mem_reflectedLabels I i).mp hi)).neg, ?_⟩
  filter_upwards [hX.2] with ω hω
  refine ⟨fun i hi => (hω.1 (-i) ((mem_reflectedLabels I i).mp hi)).neg, ?_, ?_⟩
  · intro t i j hi hj hij
    exact neg_lt_neg (hω.2.1 t (-j) (-i)
      ((mem_reflectedLabels I j).mp hj) ((mem_reflectedLabels I i).mp hi) (by omega))
  · intro i hi t
    obtain ⟨hint, he⟩ := hω.2.2 (-i) ((mem_reflectedLabels I i).mp hi) t
    have hd (r : ℝ) : finiteDrift (reflectedLabels I)
        (fun j => particleReflection X j (Real.toNNReal r) ω) i =
        -finiteDrift I (fun j => X j (Real.toNNReal r) ω) (-i) :=
      finiteDrift_reflection I (fun j => X j (Real.toNNReal r) ω) i
    simp_rw [hd]
    refine ⟨hint.neg, ?_⟩
    rw [intervalIntegral.integral_neg]
    dsimp only [particleReflection, rowReflection]
    linarith

/-- The source finite interval becomes exactly `[-U,-L]`. -/
theorem FiniteDysonSolution.reflection_Icc
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration Time m} {B X : Particles Ω} {β : ℝ} {L U : ℤ} {x : ℤ → ℝ}
    (hX : FiniteDysonSolution P F B β (Finset.Icc L U) x X) :
    FiniteDysonSolution P F (particleReflection B) β (Finset.Icc (-U) (-L))
      (rowReflection x) (particleReflection X) := by
  simpa only [reflectedLabels_Icc] using hX.reflection

/-- The reflected finite initial row, retaining its actual interval endpoints. -/
def FiniteRow.reflection (a : FiniteRow) : FiniteRow where
  left := -a.right
  right := -a.left
  positions := rowReflection a.positions
  ordered := by
    intro i hi j hj hij
    exact neg_lt_neg (a.ordered (by rcases hj with ⟨h1,h2⟩; constructor <;> omega)
      (by rcases hi with ⟨h1,h2⟩; constructor <;> omega) (by omega))

@[simp] theorem FiniteRow.reflection_labels (a : FiniteRow) :
    a.reflection.labels = reflectedLabels a.labels := (reflectedLabels_Icc a.left a.right).symm

@[simp] theorem FiniteRow.reflection_gap (a : FiniteRow) (i : ℤ) :
    realGaps a.reflection.positions i = realGaps a.positions (-i-1) :=
  realGaps_rowReflection a.positions i

/-- Reflection preserves padded coordinate convergence. Only eventual active
membership is used, so no global nonempty-interval hypothesis is introduced. -/
theorem padded_tendsto_reflection {a : ℕ → FiniteRow} {x : ℤ → ℝ}
    (h : ∀ i, Tendsto (fun N => (a N).padded i) atTop (𝓝 (x i : EReal))) (i : ℤ) :
    Tendsto (fun N => (a N).reflection.padded i) atTop (𝓝 (rowReflection x i : EReal)) := by
  have ht := (h (-i)).neg
  apply ht.congr'
  filter_upwards [eventually_mem_labels_of_padded_tendsto (h (-i))] with N hN
  have hNr : i ∈ (a N).reflection.labels := by
    rw [FiniteRow.reflection_labels]
    exact (mem_reflectedLabels (a N).labels i).mpr hN
  rw [FiniteRow.padded_eq_coe hN, FiniteRow.padded_eq_coe hNr]
  rfl

/-- Exact finite gap-sum relabelling under the half-integer reflection. -/
theorem sum_Ico_gap_reflection {A : Type*} [AddCommMonoid A]
    (f : ℤ → A) (a b : ℤ) :
    (∑ i ∈ Finset.Ico a b, f (-i-1)) = ∑ j ∈ Finset.Ico (-b) (-a), f j := by
  classical
  let e : ℤ ≃ ℤ := ⟨fun i => -i-1, fun i => -i-1, by intro i; dsimp; omega, by intro i; dsimp; omega⟩
  apply Finset.sum_equiv e
  · intro i
    change i ∈ Finset.Ico a b ↔ -i-1 ∈ Finset.Ico (-b) (-a)
    simp only [Finset.mem_Ico]
    omega
  · intro i hi
    rfl

/-- A positive clipped reflected displacement is exactly the negative clipped
original displacement. The clipping endpoint is the original left boundary. -/
theorem sum_reflected_clipped_positive (f : ℤ → ℝ) (L target : ℤ) :
    (∑ i ∈ Finset.Ico 0 (min target (-L)), f (-i-1)) =
      ∑ j ∈ Finset.Ico (max (-target) L) 0, f j := by
  rw [sum_Ico_gap_reflection]
  congr 1
  ext i
  simp only [Finset.mem_Ico]
  omega

/-- The lower-gap comparison transfers with exactly the reflected gap labels. -/
theorem reflected_gap_lower_bound {Ω : Type*} (X : Particles Ω)
    (ell : ℤ → Time → Ω → ℝ) {L U : ℤ} (t : Time) (ω : Ω)
    (h : ∀ i ∈ Finset.Ico L U, ell i t ω ≤ realGaps (fun j => X j t ω) i) :
    ∀ i ∈ Finset.Ico (-U) (-L), ell (-i-1) t ω ≤
      realGaps (fun j => particleReflection X j t ω) i := by
  intro i hi
  change ell (-i-1) t ω ≤ realGaps (rowReflection (fun j => X j t ω)) i
  rw [realGaps_rowReflection]
  apply h
  simp only [Finset.mem_Ico] at hi ⊢
  omega

/-- Initial gap caps transfer without any change in the constant. -/
theorem reflected_initial_gap_bound (x : ℤ → ℝ) {L U : ℤ} {C : ℝ}
    (h : ∀ i ∈ Finset.Ico L U, realGaps x i ≤ C) :
    ∀ i ∈ Finset.Ico (-U) (-L), realGaps (rowReflection x) i ≤ C := by
  intro i hi
  rw [realGaps_rowReflection]
  apply h
  simp only [Finset.mem_Ico] at hi ⊢
  omega

/-- Reflection commutes with deterministic Brownian restarts. -/
theorem brownianShift_reflection {Ω : Type*} (B : Particles Ω) (s t : Time) (i : ℤ) (ω : Ω) :
    brownianShift (particleReflection B) s i t ω = -brownianShift B s (-i) t ω := by
  dsimp only [brownianShift, particleReflection]
  ring

/-- The reflected adjacent driver is the original adjacent driver at the
reflected gap label, with no further sign change. -/
theorem reflected_adjacent_brownianShift {Ω : Type*} (B : Particles Ω)
    (s t : Time) (i : ℤ) (ω : Ω) :
    brownianShift (particleReflection B) s (i+1) t ω -
      brownianShift (particleReflection B) s i t ω =
    brownianShift B s ((-i-1)+1) t ω - brownianShift B s (-i-1) t ω := by
  rw [brownianShift_reflection, brownianShift_reflection,
    show -(i+1) = -i-1 by omega, show (-i-1)+1 = -i by omega]
  ring

/-- Odd block boundaries identify the mirror block by b ↦ −b−1. -/
theorem tsaiBlockBoundary_reflection {θ : ℝ} (hθ : 1 < θ) (k : ℕ) (b : ℤ) :
    tsaiBlockBoundary θ k (-b-1) = -tsaiBlockBoundary θ k (b+1) := by
  rw [show -b-1 = -(b+1) by omega, tsaiBlockBoundary_neg hθ]

theorem sum_tsaiGapBlock_reflection {A : Type*} [AddCommMonoid A]
    {θ : ℝ} (hθ : 1 < θ) (k : ℕ) (b : ℤ) (f : ℤ → A) :
    (∑ i ∈ tsaiGapBlock θ k b, f (-i-1)) =
      ∑ i ∈ tsaiGapBlock θ k (-b-1), f i := by
  rw [tsaiGapBlock, sum_Ico_gap_reflection]
  congr 1
  rw [tsaiGapBlock, tsaiBlockBoundary_reflection hθ,
    show -b-1+1 = -b by omega, tsaiBlockBoundary_neg hθ]

theorem tsaiGapBlock_card_reflection {θ : ℝ} (hθ : 1 < θ) (k : ℕ) (b : ℤ) :
    (tsaiGapBlock θ k b).card = (tsaiGapBlock θ k (-b-1)).card := by
  simpa using sum_tsaiGapBlock_reflection hθ k b (fun _ => (1 : ℕ))

/-- Absolute Brownian prefix maxima ignore a spatial sign change. -/
theorem compactPrefixAbs_neg (f : Time → ℝ) (T : Time) :
    compactPrefixAbs (fun t => -f t) T = compactPrefixAbs f T := by
  simp only [compactPrefixAbs, abs_neg]

/-- Gap-index reflection of an entire lower-gap field. -/
def gapFieldReflection {Ω : Type*} (L : ℤ → Time → Ω → ℝ) : ℤ → Time → Ω → ℝ :=
  fun i t ω => L (-i-1) t ω

/-- Gap-index reflection of every constructed elapsed Bessel comparison. -/
def besselGapReflection {Ω : Type*} {n : ℕ}
    (Q : Fin (n+1) → ℤ → Time → Ω → ℝ) : Fin (n+1) → ℤ → Time → Ω → ℝ :=
  fun j i t ω => Q j (-i-1) t ω

@[simp] theorem tsaiIntervalInf_gapFieldReflection {Ω : Type*}
    (L : ℤ → Time → Ω → ℝ) (T : Time) (n : ℕ) (j : Fin n) (i : ℤ) (ω : Ω) :
    tsaiIntervalInf T n (gapFieldReflection L) j i ω = tsaiIntervalInf T n L j (-i-1) ω := rfl

/-- The complete common event mirrors exactly, with the same scale and
constants. The two directed anchors exchange sides. -/
theorem TsaiCommonBlockBounds.reflection
    {Ω : Type*} {κ ρ β : ℝ} {T : Time} {n k : ℕ}
    {Q : Fin (n+1) → ℤ → Time → Ω → ℝ} {L : ℤ → Time → Ω → ℝ}
    {B : Particles Ω} {ω : Ω} (hθ : 1 < 1/κ)
    (h : TsaiCommonBlockBounds κ ρ β T n Q L B k ω) :
    TsaiCommonBlockBounds κ ρ β T n (besselGapReflection Q) (gapFieldReflection L)
      (particleReflection B) k ω := by
  rcases h with ⟨h1,h2,h3,h4,h5,h6,h7⟩
  have hm (f : ℤ → ℝ) (b : ℤ) :
      intervalGapMass (fun i => f (-i-1)) (tsaiBlockBoundary (1/κ) (k+2) b)
        (tsaiBlockBoundary (1/κ) (k+2) (b+1)) =
      intervalGapMass f (tsaiBlockBoundary (1/κ) (k+2) (-b-1))
        (tsaiBlockBoundary (1/κ) (k+2) (-b-1+1)) :=
    sum_tsaiGapBlock_reflection hθ (k+2) b f
  have hc (b : ℤ) := tsaiGapBlock_card_reflection hθ (k+2) b
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro b t ht
    change (3*ρ/4)*(tsaiGapBlock (1/κ) (k+2) b).card ≤
      intervalGapMass (fun i => L (-i-1) t ω) _ _
    rw [hm (fun i => L i t ω) b, hc b]
    exact h1 (-b-1) t ht
  · intro b j
    change (∑ i ∈ tsaiGapBlock (1/κ) (k+2) b,
      besselPrefixSup (fun t => Q j.castSucc (-i-1) t ω) 0 (T/(n : Time))) ≤ _
    rw [sum_tsaiGapBlock_reflection hθ (k+2) b
      (fun i => besselPrefixSup (fun t => Q j.castSucc i t ω) 0 (T/(n : Time))), hc b]
    exact h2 (-b-1) j
  · intro b
    change (∑ i ∈ tsaiGapBlock (1/κ) (k+2) b,
      besselPrefixSup (fun t => Q 0 (-i-1) t ω) 0 T) ≤ _
    rw [sum_tsaiGapBlock_reflection hθ (k+2) b
      (fun i => besselPrefixSup (fun t => Q 0 i t ω) 0 T), hc b]
    exact h3 (-b-1)
  · intro b i hi
    have hi' : -i ∈ Finset.Icc (tsaiBlockBoundary (1/κ) (k+2) (-b-1))
        (tsaiBlockBoundary (1/κ) (k+2) (-b-1+1)) := by
      rw [tsaiBlockBoundary_reflection hθ, show -b-1+1 = -b by omega,
        tsaiBlockBoundary_neg hθ]
      simp only [Finset.mem_Icc] at hi ⊢
      omega
    change compactPrefixAbs (fun t => -B (-i) t ω) T ≤ _
    rw [compactPrefixAbs_neg, hc b]
    exact h4 (-b-1) (-i) hi'
  · intro b j
    change (ρ/2)*(tsaiGapBlock (1/κ) (k+2) b).card ≤
      intervalGapMass (fun i => tsaiIntervalInf T n L j (-i-1) ω) _ _
    rw [hm (fun i => tsaiIntervalInf T n L j i ω) b, hc b]
    exact h5 (-b-1) j
  · intro b j
    obtain ⟨⟨a,ha,hr⟩,⟨c,hc',hl⟩⟩ := h6 (-b-1) j
    refine ⟨⟨-c,?_,?_⟩,⟨-a,?_,?_⟩⟩
    · rw [tsaiBlockBoundary_reflection hθ, show -b-1+1 = -b by omega,
        tsaiBlockBoundary_neg hθ] at hc'
      simp only [Finset.mem_Ioc, Finset.mem_Ico] at hc' ⊢
      omega
    · intro r hrc
      have hh := hl (-r) (by omega)
      change (ρ/(4*(1+(2 : ℝ)^(1/κ+2))))*(r-(-c) : ℤ) ≤
        intervalGapMass (fun i => tsaiIntervalInf T n L j (-i-1) ω) (-c) r
      rw [intervalGapMass, sum_Ico_gap_reflection (fun i => tsaiIntervalInf T n L j i ω), neg_neg,
        show r-(-c) = c-(-r) by omega]
      exact hh
    · rw [tsaiBlockBoundary_reflection hθ, show -b-1+1 = -b by omega,
        tsaiBlockBoundary_neg hθ] at ha
      simp only [Finset.mem_Ioc, Finset.mem_Ico] at ha ⊢
      omega
    · intro r hra
      have hh := hr (-r) (by omega)
      change (ρ/(4*(1+(2 : ℝ)^(1/κ+2))))*((-a)-r : ℤ) ≤
        intervalGapMass (fun i => tsaiIntervalInf T n L j (-i-1) ω) r (-a)
      rw [intervalGapMass, sum_Ico_gap_reflection (fun i => tsaiIntervalInf T n L j i ω), neg_neg,
        show (-a)-r = (-r)-a by omega]
      exact hh
  · intro j i
    exact h7 j (-i-1)

/-- Finite-row form of the exact finite solution reflection. -/
theorem FiniteDysonSolution.reflection_row
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration Time m} {B X : Particles Ω} {β : ℝ} {a : FiniteRow}
    (hX : FiniteDysonSolution P F B β a.labels a.positions X) :
    FiniteDysonSolution P F (particleReflection B) β a.reflection.labels
      a.reflection.positions (particleReflection X) := by
  rw [FiniteRow.reflection_labels]
  change FiniteDysonSolution P F (particleReflection B) β (reflectedLabels a.labels)
    (rowReflection a.positions) (particleReflection X)
  exact hX.reflection

/-- Every supplied constructed Bessel gap path retains its exact path equation
under reflection of the adjacent Brownian driver. -/
theorem reflected_bessel_gap_paths
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : Particles Ω}
    {β : ℝ} {T : Time} {n : ℕ}
    {Q : Fin (n+1) → ℤ → Time → Ω → ℝ}
    (hQ : ∀ j i, ∀ᵐ ω ∂P, NonnegativeReciprocalPath β
      (fun t => brownianShift B (tsaiTimeGrid T n j) (i+1) t ω-
        brownianShift B (tsaiTimeGrid T n j) i t ω) (fun t => Q j i t ω) ∧
        ∀ t, 0 < t → 0 < Q j i t ω) :
    ∀ j i, ∀ᵐ ω ∂P, NonnegativeReciprocalPath β
      (fun t => brownianShift (particleReflection B) (tsaiTimeGrid T n j) (i+1) t ω-
        brownianShift (particleReflection B) (tsaiTimeGrid T n j) i t ω)
      (fun t => besselGapReflection Q j i t ω) ∧
        ∀ t, 0 < t → 0 < besselGapReflection Q j i t ω := by
  intro j i
  filter_upwards [hQ j (-i-1)] with ω hω
  simpa only [besselGapReflection, reflected_adjacent_brownianShift] using hω

/-- The original common event supplies its mirrored common event, with no
new probabilistic or regularity premise. -/
theorem ae_tsai_common_block_event_reflection
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {κ ρ β : ℝ} {T : Time} {n : ℕ}
    {Q : Fin (n+1) → ℤ → Time → Ω → ℝ} {L : ℤ → Time → Ω → ℝ}
    {B : Particles Ω} (hθ : 1 < 1/κ)
    (h : ∀ᵐ ω ∂P, ∃ K : ℕ, ∀ k ≥ K, TsaiCommonBlockBounds κ ρ β T n Q L B k ω) :
    ∀ᵐ ω ∂P, ∃ K : ℕ, ∀ k ≥ K, TsaiCommonBlockBounds κ ρ β T n
      (besselGapReflection Q) (gapFieldReflection L) (particleReflection B) k ω := by
  filter_upwards [h] with ω hω
  obtain ⟨K,hK⟩ := hω
  exact ⟨K, fun k hk => (hK k hk).reflection hθ⟩

/-- The same lower comparison is valid for every reflected approximating row. -/
theorem ae_reflected_gap_lower_bound
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {XN : ℕ → Particles Ω} {a : ℕ → FiniteRow} {ell : ℤ → Time → Ω → ℝ} {T : Time}
    (h : ∀ᵐ ω ∂P, ∀ N t, t ≤ T → ∀ i ∈ Finset.Ico (a N).left (a N).right,
      ell i t ω ≤ realGaps (fun j => XN N j t ω) i) :
    ∀ᵐ ω ∂P, ∀ N t, t ≤ T → ∀ i ∈ Finset.Ico (a N).reflection.left (a N).reflection.right,
      gapFieldReflection ell i t ω ≤ realGaps (fun j => particleReflection (XN N) j t ω) i := by
  filter_upwards [h] with ω hω
  intro N t ht
  exact reflected_gap_lower_bound (XN N) ell t ω (hω N t ht)

/-- Reflection preserves the cardinality of every oriented integer interval. -/
theorem card_Ico_reflection (a b : ℤ) :
    (Finset.Ico a b).card = (Finset.Ico (-b) (-a)).card := by
  simpa using sum_Ico_gap_reflection (fun _ => (1 : ℕ)) a b

/-- Anchored gap averages mirror the sign of their terminal label exactly. -/
theorem gapAverage_gapReflection (l : ℤ → ℝ) (r : ℝ) (m : ℤ) :
    gapAverage (gapReflection l) r m = gapAverage l r (-m) := by
  have hlo : -max 0 m = min 0 (-m) := by omega
  have hhi : -min 0 m = max 0 (-m) := by omega
  unfold gapAverage gapBlock gapReflection
  rw [sum_Ico_gap_reflection (fun i => Real.rpow (l i) r),
    card_Ico_reflection (min 0 m) (max 0 m), hlo, hhi]

/-- All original uniform gap-control constants are preserved. -/
theorem GapControls.reflection {κ ρ p D M : ℝ} {l : ℤ → ℝ}
    (h : GapControls κ ρ p l D M) : GapControls κ ρ p (gapReflection l) D M := by
  intro m hm
  have hh := h (-m) (by omega)
  simpa only [gapAverage_gapReflection, Int.cast_neg, abs_neg] using hh

/-- Positivity and the original regular-gap bounds mirror without loss. -/
theorem RegularGaps.reflection {κ ρ p : ℝ} {l : ℤ → ℝ}
    (h : RegularGaps κ ρ p l) : RegularGaps κ ρ p (gapReflection l) := by
  obtain ⟨hp,D,M,hDM⟩ := h
  exact ⟨fun i => hp (-i-1), D, M, hDM.reflection⟩

/-- The complete regular gap-path predicate is invariant under particle
reflection, including common compact-time control constants. -/
theorem RegularGapPath.reflection {κ ρ p : ℝ} {x : Time → ℤ → ℝ}
    (h : RegularGapPath κ ρ p x) :
    RegularGapPath κ ρ p (fun t => rowReflection (x t)) := by
  rcases h with ⟨hp,hc,hbound⟩
  refine ⟨?_,?_,?_⟩
  · intro t i
    rw [realGaps_rowReflection]
    exact hp t (-i-1)
  · intro i
    simpa only [realGaps_rowReflection] using hc (-i-1)
  · intro T
    obtain ⟨D,M,hDM⟩ := hbound T
    refine ⟨D,M,?_⟩
    intro t ht
    rw [show realGaps (rowReflection (x t)) = gapReflection (realGaps (x t)) from
      funext (fun i => realGaps_rowReflection (x t) i)]
    exact (hDM t ht).reflection

end
end InfiniteDyson
