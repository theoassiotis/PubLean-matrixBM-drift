module

public import InfiniteDyson.DenseSaddleFixedPhaseActual
public import InfiniteDyson.DenseSaddleSeparatedChart
public import InfiniteDyson.DenseSaddleCoreContoursCuts
public import InfiniteDyson.DenseSaddleSourceGeometry

/-! Joint absolute integrability of fixed-carrier vertical charts for
both choices of the optional origin atom. -/

@[expose] public section
open Set Filter MeasureTheory
open scoped Topology BigOperators
namespace InfiniteDyson
noncomputable section

/-- A fixed-chart phase gain retains its full exponential suppression.
Real separation is one and the optional-origin correction uses only the
uniform positive distance of the fixed carrier from zero. -/
theorem denseVerticalChart_fixed_decay_bound
    {a : ℕ → ℝ} {N : ℕ} (ha : ∀ j < N, a (j+1) ≠ 0)
    {t x u v c U d L p : ℝ} (ht : 0 < t) (hv : 0 < v) (hc : 0 < c) (hd : 0 < d)
    (hu : U+1 ≤ u)
    (hcritical : t*denseSaddleResolvent a N 2 u v=1)
    (hcount : c*v^2 ≤ (densePairRoots a N (Icc (u-v) (u+v))).toReal)
    {A : Set ℝ} (hA : MeasurableSet A) {Z g : ℝ → ℂ}
    (hZ : Measurable Z) (hg : Measurable g) (hgi : IntegrableOn g A)
    (hL : (∫ r in A, ‖g r‖) ≤ L)
    (hQ : ∀ r ∈ A, denseSaddlePairedPolynomial a N (Z r) ≠ 0)
    (hReal : ∀ r ∈ A, (Z r).re ≤ U) (hNorm : ∀ r ∈ A, d ≤ ‖Z r‖)
    (hgap : ∀ r ∈ A, p ≤ denseSaddleRealPhase a N t x (Z r)-
      denseSaddleVerticalPhase a N t u x v) (ε : Bool) :
    IntegrableOn (denseVerticalChartIntegrand a N ε t x Z g u) (A ×ˢ (univ : Set ℝ)) ∧
      (∫ y in A ×ˢ (univ : Set ℝ), ‖denseVerticalChartIntegrand a N ε t x Z g u y‖) ≤
        ((1+d⁻¹)*(L*Real.exp (-p)))*(2*Real.sqrt (Real.pi/(c/24))) := by
  have hPole : ∀ r ∈ A, ∀ s : ℝ, ‖denseVerticalLinePoint u s-Z r‖⁻¹ ≤ 1 := by
    intro r hr s
    have hs : 1 ≤ |u-(Z r).re| := by
      rw [abs_of_nonneg (by linarith [hReal r hr])]
      linarith [hReal r hr]
    simpa only [inv_one] using inv_norm_le_of_real_separation zero_lt_one hs s
  have hOrigin : ∀ r ∈ A, ‖Z r‖⁻¹ ≤ d⁻¹ :=
    fun r hr => inv_anti₀ hd (hNorm r hr)
  have hZ₀ : ∀ r ∈ A, Z r ≠ 0 := by
    intro r hr hz
    have hh := hNorm r hr
    rw [hz,norm_zero] at hh
    linarith
  obtain ⟨hweight,hW⟩ := denseSaddle_weight_bound_of_constant hgi hL (p := p)
  exact denseVerticalChart_separated_bound ha ht hv hc zero_le_one (inv_nonneg.mpr hd.le)
    hcritical hcount hA hZ hg measurable_const hQ hZ₀ hgap hweight hW hPole hOrigin ε

/-- A nonnegative fixed-carrier phase gain gives a uniform joint L1
bound, with no residual dependence on x, u, v, or the finite row index. -/
theorem denseVerticalChart_fixed_bound
    {a : ℕ → ℝ} {N : ℕ} (ha : ∀ j < N, a (j+1) ≠ 0)
    {t x u v c U d L p : ℝ} (ht : 0 < t) (hv : 0 < v) (hc : 0 < c) (hd : 0 < d)
    (hu : U+1 ≤ u) (hp : 0 ≤ p)
    (hcritical : t*denseSaddleResolvent a N 2 u v=1)
    (hcount : c*v^2 ≤ (densePairRoots a N (Icc (u-v) (u+v))).toReal)
    {A : Set ℝ} (hA : MeasurableSet A) {Z g : ℝ → ℂ}
    (hZ : Measurable Z) (hg : Measurable g) (hgi : IntegrableOn g A)
    (hL : (∫ r in A, ‖g r‖) ≤ L)
    (hQ : ∀ r ∈ A, denseSaddlePairedPolynomial a N (Z r) ≠ 0)
    (hReal : ∀ r ∈ A, (Z r).re ≤ U) (hNorm : ∀ r ∈ A, d ≤ ‖Z r‖)
    (hgap : ∀ r ∈ A, p ≤ denseSaddleRealPhase a N t x (Z r)-
      denseSaddleVerticalPhase a N t u x v) (ε : Bool) :
    IntegrableOn (denseVerticalChartIntegrand a N ε t x Z g u) (A ×ˢ (univ : Set ℝ)) ∧
      (∫ y in A ×ˢ (univ : Set ℝ), ‖denseVerticalChartIntegrand a N ε t x Z g u y‖) ≤
        ((1+d⁻¹)*L)*(2*Real.sqrt (Real.pi/(c/24))) := by
  obtain ⟨hi,hb⟩ := denseVerticalChart_fixed_decay_bound ha ht hv hc hd hu hcritical hcount
    hA hZ hg hgi hL hQ hReal hNorm hgap ε
  have hL₀ : 0 ≤ L := (integral_nonneg fun _ => norm_nonneg _).trans hL
  have he : Real.exp (-p) ≤ 1 := by simpa using Real.exp_le_exp.mpr (neg_nonpos.mpr hp)
  refine ⟨hi,hb.trans ?_⟩
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by nlinarith : L*Real.exp (-p) ≤ L) (by positivity)) (by positivity)

/-- A single compact carrier provides the common reciprocal-origin
constant used by every fixed graph and chord chart. -/
theorem exists_pos_lower_norm_on_fixed_carrier {K : Set ℂ} (hK : IsCompact K)
    (hK₀ : ∀ z ∈ K, z ≠ 0) : ∃ d : ℝ, 0 < d ∧ ∀ z ∈ K, d ≤ ‖z‖ :=
  hK.exists_forall_le' continuous_norm.continuousOn (fun z hz => norm_pos_iff.mpr (hK₀ z hz))

/-- The full fixed core carrier lies between its literal real cuts. -/
theorem denseCoreCompactCarrier_abs_re_le
    {a : ℕ → ℝ} {m : ℕ} {δ U M : ℝ} (hU : 0 ≤ U) (hδ : 0 ≤ δ)
    (hinside : ∀ c ∈ denseCoreCenters a m, |c|+δ < U) :
    ∀ z ∈ denseCoreCompactCarrier a m δ U M, |z.re| ≤ U := by
  intro z hz
  rcases hz with (hz | ⟨y,hy,rfl⟩) | ⟨y,hy,rfl⟩
  · obtain ⟨c,hc,hz⟩ := mem_iUnion₂.mp hz
    rcases hz with (⟨r,hr,rfl⟩ | ⟨r,hr,rfl⟩) | ⟨r,hr,rfl⟩
    · have hi := denseCore_interval_subset_between_cuts (hinside c hc) hr
      simpa [denseCoreGraph,denseSaddleGraphPoint,abs_le] using
        (show -U ≤ r ∧ r ≤ U from ⟨hi.1.le,hi.2.le⟩)
    · have hi := denseCore_interval_subset_between_cuts (hinside c hc) hr
      simpa [denseCoreGraph,denseSaddleGraphPoint,abs_le] using
        (show -U ≤ r ∧ r ≤ U from ⟨hi.1.le,hi.2.le⟩)
    · rw [denseCoreChord_formula]
      simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,
        Complex.ofReal_im,Complex.I_im,zero_mul,mul_zero,sub_self,add_zero]
      rw [abs_le]
      have hh := hinside c hc
      constructor <;> linarith [neg_abs_le c,le_abs_self c]
  · simpa [denseCoreCutPoint,abs_of_nonneg hU]
  · simpa [denseCoreCutPoint,abs_neg,abs_of_nonneg hU]


/-- Constant literal tangents on a finite interval are a direct instance
of the fixed-chart estimate. Carrier inclusion supplies every spatial bound. -/
theorem denseVerticalChart_constant_fixed_carrier_bound
    {a : ℕ → ℝ} {N : ℕ} (ha : ∀ j < N, a (j+1) ≠ 0)
    {t x u v c U d L p l r : ℝ} (ht : 0 < t) (hv : 0 < v) (hc : 0 < c) (hd : 0 < d)
    (hu : U+1 ≤ u) (hp : 0 ≤ p) (hlr : l ≤ r)
    (hcritical : t*denseSaddleResolvent a N 2 u v=1)
    (hcount : c*v^2 ≤ (densePairRoots a N (Icc (u-v) (u+v))).toReal)
    {K : Set ℂ} (hReal : ∀ z ∈ K, z.re ≤ U) (hNorm : ∀ z ∈ K, d ≤ ‖z‖)
    (hQ : ∀ z ∈ K, denseSaddlePairedPolynomial a N z ≠ 0)
    (hgap : ∀ z ∈ K, p ≤ denseSaddleRealPhase a N t x z-
      denseSaddleVerticalPhase a N t u x v)
    {Z : ℝ → ℂ} (hZ : Measurable Z) (hCarrier : ∀ y ∈ Icc l r, Z y ∈ K)
    (g : ℂ) (hLength : (r-l)*‖g‖ ≤ L) (ε : Bool) :
    IntegrableOn (denseVerticalChartIntegrand a N ε t x Z (fun _ => g) u)
      (Icc l r ×ˢ (univ : Set ℝ)) ∧
      (∫ y in Icc l r ×ˢ (univ : Set ℝ),
        ‖denseVerticalChartIntegrand a N ε t x Z (fun _ => g) u y‖) ≤
        ((1+d⁻¹)*L)*(2*Real.sqrt (Real.pi/(c/24))) := by
  apply denseVerticalChart_fixed_bound ha ht hv hc hd hu hp hcritical hcount
    measurableSet_Icc hZ measurable_const (integrableOn_const isCompact_Icc.measure_ne_top)
  · rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hlr,
      intervalIntegral.integral_const,smul_eq_mul]
    exact hLength
  · exact fun y hy => hQ _ (hCarrier y hy)
  · exact fun y hy => hReal _ (hCarrier y hy)
  · exact fun y hy => hNorm _ (hCarrier y hy)
  · exact fun y hy => hgap _ (hCarrier y hy)

/-- Both signs of every literal central graph, including the graph at
center zero, satisfy the joint fixed-carrier bound with length `4δ`. -/
theorem denseCoreGraph_fixed_chart_bound
    {a : ℕ → ℝ} {N m : ℕ} (ha : ∀ j < N, a (j+1) ≠ 0)
    {t x u v c U d p δ M center sign : ℝ}
    (ht : 0 < t) (hv : 0 < v) (hc : 0 < c) (hd : 0 < d)
    (hu : U+1 ≤ u) (hp : 0 ≤ p) (hδ : 0 ≤ δ)
    (hcritical : t*denseSaddleResolvent a N 2 u v=1)
    (hcount : c*v^2 ≤ (densePairRoots a N (Icc (u-v) (u+v))).toReal)
    (hReal : ∀ z ∈ denseCoreCompactCarrier a m δ U M, z.re ≤ U)
    (hNorm : ∀ z ∈ denseCoreCompactCarrier a m δ U M, d ≤ ‖z‖)
    (hQ : ∀ z ∈ denseCoreCompactCarrier a m δ U M, denseSaddlePairedPolynomial a N z ≠ 0)
    (hgap : ∀ z ∈ denseCoreCompactCarrier a m δ U M, p ≤ denseSaddleRealPhase a N t x z-
      denseSaddleVerticalPhase a N t u x v)
    (hcenter : center ∈ denseCoreCenters a m) (hsign : sign=1 ∨ sign= -1) (ε : Bool) :
    IntegrableOn (denseVerticalChartIntegrand a N ε t x (denseCoreGraph center δ sign)
      (fun _ => denseCoreGraphTangent sign) u) (Icc (center-δ) (center+δ) ×ˢ (univ : Set ℝ)) ∧
      (∫ y in Icc (center-δ) (center+δ) ×ˢ (univ : Set ℝ),
        ‖denseVerticalChartIntegrand a N ε t x (denseCoreGraph center δ sign)
          (fun _ => denseCoreGraphTangent sign) u y‖) ≤
        ((1+d⁻¹)*(4*δ))*(2*Real.sqrt (Real.pi/(c/24))) := by
  apply denseVerticalChart_constant_fixed_carrier_bound ha ht hv hc hd hu hp (by linarith)
    hcritical hcount hReal hNorm hQ hgap (continuous_denseCoreGraph center δ sign).measurable
    (fun y hy => denseCoreGraph_mem_carrier a m δ U M hcenter hsign hy) (denseCoreGraphTangent sign) _ ε
  have hs : |sign| ≤ 1 := by rcases hsign with rfl | rfl <;> norm_num
  have hh := norm_denseCoreGraphTangent_le hs
  nlinarith

/-- Literal central closing chords have the same `4δ` length bound. -/
theorem denseCoreChord_fixed_chart_bound
    {a : ℕ → ℝ} {N m : ℕ} (ha : ∀ j < N, a (j+1) ≠ 0)
    {t x u v c U d p δ M center : ℝ}
    (ht : 0 < t) (hv : 0 < v) (hc : 0 < c) (hd : 0 < d)
    (hu : U+1 ≤ u) (hp : 0 ≤ p) (hδ : 0 ≤ δ)
    (hcritical : t*denseSaddleResolvent a N 2 u v=1)
    (hcount : c*v^2 ≤ (densePairRoots a N (Icc (u-v) (u+v))).toReal)
    (hReal : ∀ z ∈ denseCoreCompactCarrier a m δ U M, z.re ≤ U)
    (hNorm : ∀ z ∈ denseCoreCompactCarrier a m δ U M, d ≤ ‖z‖)
    (hQ : ∀ z ∈ denseCoreCompactCarrier a m δ U M, denseSaddlePairedPolynomial a N z ≠ 0)
    (hgap : ∀ z ∈ denseCoreCompactCarrier a m δ U M, p ≤ denseSaddleRealPhase a N t x z-
      denseSaddleVerticalPhase a N t u x v)
    (hcenter : center ∈ denseCoreCenters a m) (ε : Bool) :
    IntegrableOn (denseVerticalChartIntegrand a N ε t x (denseCoreChord center δ)
      (fun _ => denseCoreChordTangent δ) u) (Icc (0:ℝ) 1 ×ˢ (univ : Set ℝ)) ∧
      (∫ y in Icc (0:ℝ) 1 ×ˢ (univ : Set ℝ),
        ‖denseVerticalChartIntegrand a N ε t x (denseCoreChord center δ)
          (fun _ => denseCoreChordTangent δ) u y‖) ≤
        ((1+d⁻¹)*(4*δ))*(2*Real.sqrt (Real.pi/(c/24))) := by
  apply denseVerticalChart_constant_fixed_carrier_bound ha ht hv hc hd hu hp zero_le_one
    hcritical hcount hReal hNorm hQ hgap (continuous_denseCoreChord center δ).measurable
    (fun y hy => denseCoreChord_mem_carrier a m δ U M hcenter hy) (denseCoreChordTangent δ) _ ε
  rw [norm_denseCoreChordTangent hδ]
  ring_nf
  exact le_rfl

/-- Both literal cut chords, at `±U` and any height at most `M`, satisfy
one joint bound independent of their row-dependent height. -/
theorem denseCoreCutChord_fixed_chart_bound
    {a : ℕ → ℝ} {N m : ℕ} (ha : ∀ j < N, a (j+1) ≠ 0)
    {t x u v c U d p δ M cut h : ℝ}
    (ht : 0 < t) (hv : 0 < v) (hc : 0 < c) (hd : 0 < d)
    (hu : U+1 ≤ u) (hp : 0 ≤ p) (hh : 0 ≤ h) (hM : h ≤ M)
    (hcritical : t*denseSaddleResolvent a N 2 u v=1)
    (hcount : c*v^2 ≤ (densePairRoots a N (Icc (u-v) (u+v))).toReal)
    (hReal : ∀ z ∈ denseCoreCompactCarrier a m δ U M, z.re ≤ U)
    (hNorm : ∀ z ∈ denseCoreCompactCarrier a m δ U M, d ≤ ‖z‖)
    (hQ : ∀ z ∈ denseCoreCompactCarrier a m δ U M, denseSaddlePairedPolynomial a N z ≠ 0)
    (hgap : ∀ z ∈ denseCoreCompactCarrier a m δ U M, p ≤ denseSaddleRealPhase a N t x z-
      denseSaddleVerticalPhase a N t u x v)
    (hcut : cut=U ∨ cut= -U) (ε : Bool) :
    IntegrableOn (denseVerticalChartIntegrand a N ε t x (denseCoreCutChord cut h)
      (fun _ => denseCoreCutChordTangent h) u) (Icc (0:ℝ) 1 ×ˢ (univ : Set ℝ)) ∧
      (∫ y in Icc (0:ℝ) 1 ×ˢ (univ : Set ℝ),
        ‖denseVerticalChartIntegrand a N ε t x (denseCoreCutChord cut h)
          (fun _ => denseCoreCutChordTangent h) u y‖) ≤
        ((1+d⁻¹)*(2*M))*(2*Real.sqrt (Real.pi/(c/24))) := by
  apply denseVerticalChart_constant_fixed_carrier_bound ha ht hv hc hd hu hp zero_le_one
    hcritical hcount hReal hNorm hQ hgap (continuous_denseCoreCutChord cut h).measurable
    (fun y hy => denseCoreCutChord_mem_carrier a m δ U M hcut hh hM hy) (denseCoreCutChordTangent h) _ ε
  rw [norm_denseCoreCutChordTangent hh]
  nlinarith


/-- One positive carrier-distance constant is chosen before all row indices
and spatial points in the source geometry. -/
def DenseSaddleSourceGeometry.fixedCarrierLower
    {a : ℕ → ℝ} {q t : ℝ} (G : DenseSaddleSourceGeometry a q t) : ℝ :=
  Classical.choose (exists_pos_lower_norm_on_fixed_carrier G.carrier_compact
    (fun z hz => (G.carrier_avoid z hz).1))

theorem DenseSaddleSourceGeometry.fixedCarrierLower_pos
    {a : ℕ → ℝ} {q t : ℝ} (G : DenseSaddleSourceGeometry a q t) :
    0 < G.fixedCarrierLower :=
  (Classical.choose_spec (exists_pos_lower_norm_on_fixed_carrier G.carrier_compact
    (fun z hz => (G.carrier_avoid z hz).1))).1

theorem DenseSaddleSourceGeometry.fixedCarrierLower_le
    {a : ℕ → ℝ} {q t : ℝ} (G : DenseSaddleSourceGeometry a q t) :
    ∀ z ∈ denseCoreCompactCarrier a G.m G.δ G.U G.M, G.fixedCarrierLower ≤ ‖z‖ :=
  (Classical.choose_spec (exists_pos_lower_norm_on_fixed_carrier G.carrier_compact
    (fun z hz => (G.carrier_avoid z hz).1))).2

theorem DenseSaddleSourceGeometry.carrier_real_le
    {a : ℕ → ℝ} {q t : ℝ} (G : DenseSaddleSourceGeometry a q t) :
    ∀ z ∈ denseCoreCompactCarrier a G.m G.δ G.U G.M, z.re ≤ G.U := by
  intro z hz
  exact (le_abs_self z.re).trans (denseCoreCompactCarrier_abs_re_le
    (zero_le_one.trans G.U_one) G.δ_pos.le G.core_inside z hz)

theorem DenseSaddleSourceGeometry.pairedPolynomial_ne_zero_on_carrier
    {a : ℕ → ℝ} {q t : ℝ} (G : DenseSaddleSourceGeometry a q t) (N : ℕ) :
    ∀ z ∈ denseCoreCompactCarrier a G.m G.δ G.U G.M,
      denseSaddlePairedPolynomial a N z ≠ 0 := by
  intro z hz
  exact Finset.prod_ne_zero_iff.mpr fun j _ => (G.carrier_avoid z hz).2 j

/-- Every measurable finite chart inside the actual fixed carrier has
joint absolute integrability and one uniform L1 bound. All source phase,
count, separation, polynomial, and optional-origin bounds are derived. -/
theorem DenseSaddleSourceGeometry.fixed_chart_bound
    {a : ℕ → ℝ} {q t : ℝ} (G : DenseSaddleSourceGeometry a q t)
    (ha : PositiveRootSequence a) (ht : 0 < t) {N : ℕ} {x : ℝ}
    (hN : 1 ≤ N) (P : G.Point N x)
    {A : Set ℝ} (hA : MeasurableSet A) {Z g : ℝ → ℂ}
    (hZ : Measurable Z) (hg : Measurable g) (hgi : IntegrableOn g A)
    (hCarrier : ∀ r ∈ A, Z r ∈ denseCoreCompactCarrier a G.m G.δ G.U G.M)
    {L : ℝ} (hLength : (∫ r in A, ‖g r‖) ≤ L) (ε : Bool) :
    IntegrableOn (denseVerticalChartIntegrand a N ε t x Z g P.u) (A ×ˢ (univ : Set ℝ)) ∧
      (∫ y in A ×ˢ (univ : Set ℝ), ‖denseVerticalChartIntegrand a N ε t x Z g P.u y‖) ≤
        ((1+G.fixedCarrierLower⁻¹)*L)*(2*Real.sqrt (Real.pi/(G.c/24))) := by
  exact denseVerticalChart_fixed_bound (fun j _ => (ha.1 (j+1) (by omega)).ne')
    ht P.height_pos G.c_pos G.fixedCarrierLower_pos (G.point_u_ge_cut_add_one P)
    (show 0 ≤ x^2/(16*t) by positivity) P.critical (G.point_local_bounds hN P).2.1
    hA hZ hg hgi hLength
    (fun r hr => G.pairedPolynomial_ne_zero_on_carrier N _ (hCarrier r hr))
    (fun r hr => G.carrier_real_le _ (hCarrier r hr))
    (fun r hr => G.fixedCarrierLower_le _ (hCarrier r hr))
    (fun r hr => P.fixed_gap _ (hCarrier r hr)) ε


/-- Actual source-geometry instance for either central graph sign. -/
theorem DenseSaddleSourceGeometry.core_graph_fixed_bound
    {a : ℕ → ℝ} {q t : ℝ} (G : DenseSaddleSourceGeometry a q t)
    (ha : PositiveRootSequence a) (ht : 0 < t) {N : ℕ} {x : ℝ}
    (hN : 1 ≤ N) (P : G.Point N x) {center sign : ℝ}
    (hcenter : center ∈ denseCoreCenters a G.m) (hsign : sign=1 ∨ sign= -1) (ε : Bool) :
    IntegrableOn (denseVerticalChartIntegrand a N ε t x (denseCoreGraph center G.δ sign)
      (fun _ => denseCoreGraphTangent sign) P.u) (Icc (center-G.δ) (center+G.δ) ×ˢ (univ : Set ℝ)) ∧
      (∫ y in Icc (center-G.δ) (center+G.δ) ×ˢ (univ : Set ℝ),
        ‖denseVerticalChartIntegrand a N ε t x (denseCoreGraph center G.δ sign)
          (fun _ => denseCoreGraphTangent sign) P.u y‖) ≤
        ((1+G.fixedCarrierLower⁻¹)*(4*G.δ))*(2*Real.sqrt (Real.pi/(G.c/24))) := by
  exact denseCoreGraph_fixed_chart_bound (fun j _ => (ha.1 (j+1) (by omega)).ne')
    ht P.height_pos G.c_pos G.fixedCarrierLower_pos (G.point_u_ge_cut_add_one P)
    (show 0 ≤ x^2/(16*t) by positivity) G.δ_pos.le P.critical (G.point_local_bounds hN P).2.1
    G.carrier_real_le G.fixedCarrierLower_le (G.pairedPolynomial_ne_zero_on_carrier N)
    P.fixed_gap hcenter hsign ε

/-- Actual source-geometry instance for each central closing chord. -/
theorem DenseSaddleSourceGeometry.core_chord_fixed_bound
    {a : ℕ → ℝ} {q t : ℝ} (G : DenseSaddleSourceGeometry a q t)
    (ha : PositiveRootSequence a) (ht : 0 < t) {N : ℕ} {x : ℝ}
    (hN : 1 ≤ N) (P : G.Point N x) {center : ℝ}
    (hcenter : center ∈ denseCoreCenters a G.m) (ε : Bool) :
    IntegrableOn (denseVerticalChartIntegrand a N ε t x (denseCoreChord center G.δ)
      (fun _ => denseCoreChordTangent G.δ) P.u) (Icc (0:ℝ) 1 ×ˢ (univ : Set ℝ)) ∧
      (∫ y in Icc (0:ℝ) 1 ×ˢ (univ : Set ℝ),
        ‖denseVerticalChartIntegrand a N ε t x (denseCoreChord center G.δ)
          (fun _ => denseCoreChordTangent G.δ) P.u y‖) ≤
        ((1+G.fixedCarrierLower⁻¹)*(4*G.δ))*(2*Real.sqrt (Real.pi/(G.c/24))) := by
  exact denseCoreChord_fixed_chart_bound (fun j _ => (ha.1 (j+1) (by omega)).ne')
    ht P.height_pos G.c_pos G.fixedCarrierLower_pos (G.point_u_ge_cut_add_one P)
    (show 0 ≤ x^2/(16*t) by positivity) G.δ_pos.le P.critical (G.point_local_bounds hN P).2.1
    G.carrier_real_le G.fixedCarrierLower_le (G.pairedPolynomial_ne_zero_on_carrier N)
    P.fixed_gap hcenter ε

/-- Actual source-geometry instance for both variable-height cut chords. -/
theorem DenseSaddleSourceGeometry.cut_chord_fixed_bound
    {a : ℕ → ℝ} {q t : ℝ} (G : DenseSaddleSourceGeometry a q t)
    (ha : PositiveRootSequence a) (ht : 0 < t) {N : ℕ} {x : ℝ}
    (hN : 1 ≤ N) (P : G.Point N x) {cut h : ℝ}
    (hcut : cut=G.U ∨ cut= -G.U) (hh : 0 ≤ h) (hM : h ≤ G.M) (ε : Bool) :
    IntegrableOn (denseVerticalChartIntegrand a N ε t x (denseCoreCutChord cut h)
      (fun _ => denseCoreCutChordTangent h) P.u) (Icc (0:ℝ) 1 ×ˢ (univ : Set ℝ)) ∧
      (∫ y in Icc (0:ℝ) 1 ×ˢ (univ : Set ℝ),
        ‖denseVerticalChartIntegrand a N ε t x (denseCoreCutChord cut h)
          (fun _ => denseCoreCutChordTangent h) P.u y‖) ≤
        ((1+G.fixedCarrierLower⁻¹)*(2*G.M))*(2*Real.sqrt (Real.pi/(G.c/24))) := by
  exact denseCoreCutChord_fixed_chart_bound (fun j _ => (ha.1 (j+1) (by omega)).ne')
    ht P.height_pos G.c_pos G.fixedCarrierLower_pos (G.point_u_ge_cut_add_one P)
    (show 0 ≤ x^2/(16*t) by positivity) hh hM P.critical (G.point_local_bounds hN P).2.1
    G.carrier_real_le G.fixedCarrierLower_le (G.pairedPolynomial_ne_zero_on_carrier N)
    P.fixed_gap hcut ε

end
end InfiniteDyson
