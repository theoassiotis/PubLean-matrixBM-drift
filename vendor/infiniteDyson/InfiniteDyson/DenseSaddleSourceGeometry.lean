module

public import InfiniteDyson.DenseSaddleLocalGeometry
public import InfiniteDyson.DenseSaddleCutHeight
public import InfiniteDyson.DenseSaddleCoreContoursCuts
public import InfiniteDyson.DenseSaddleFixedPhaseSource

/-! Uniform choices and the actual per-row saddle for Assiotis–Li
arXiv:2609.26386v1, §5, Proposition 5.12. Every fixed scale is chosen
before the row index and spatial point; original UC/LC are the only
counting hypotheses. The fixed-carrier gap concerns the same saddle
that supplies the local graph estimates. -/

@[expose] public section
open Set Filter MeasureTheory
open scoped Topology
namespace InfiniteDyson
noncomputable section

/-- Actual geometry at one admissible original row and spatial point. -/
structure DenseSaddleSourcePoint (a : ℕ → ℝ) (q t : ℝ) (m : ℕ)
    (U δ M c L c₁ C₁ : ℝ) (N : ℕ) (x : ℝ) where
  tail_index : m+1 ≤ N
  u : ℝ
  u_mem : u ∈ Icc U (a N/8)
  u_separated : 2*U ≤ u
  map_eq : denseSaddleCurveMap a N t u = x
  x_lower : x/2 ≤ u
  x_upper : u ≤ 2*x
  height_pos : 0 < denseSaddleHeight a N t u
  height_lower : c₁*x^(q-1) ≤ denseSaddleHeight a N t u
  height_upper : denseSaddleHeight a N t u ≤ C₁*x^(q-1)
  critical : t*denseSaddleResolvent a N 2 u (denseSaddleHeight a N t u)=1
  rightEdge : ℝ
  rightEdge_gt : a N < rightEdge
  rightEdge_eq : t*denseSaddleResolvent a N 2 rightEdge 0=1
  tail_domain : denseSaddlePositiveDomain a N t ∩ Ici U = Ico U rightEdge
  local_gap : ∀ r ∈ Icc U (a N/4),
    |denseSaddleHeight a N t r-denseSaddleHeight a N t u| ≤ L*|r-u| ∧
      (c/24)*(r-u)^2 ≤ denseSaddleBoundaryPhase a N t x r-denseSaddleBoundaryPhase a N t x u
  fixed_gap : ∀ z ∈ denseCoreCompactCarrier a m δ U M,
    x^2/(16*t) ≤ denseSaddleRealPhase a N t x z-
      denseSaddleVerticalPhase a N t u x (denseSaddleHeight a N t u)

/-- All deterministic scales and row-uniform controls in the source
interior region, including actual per-point saddle witnesses. -/
structure DenseSaddleSourceGeometry (a : ℕ → ℝ) (q t : ℝ) where
  m : ℕ
  m_pos : 1 ≤ m
  U : ℝ
  U_one : 1 ≤ U
  cut_left : a m < U
  cut_right : U < a (m+1)
  δ : ℝ
  δ_pos : 0 < δ
  δ_one : δ ≤ 1
  core_inside : ∀ c ∈ denseCoreCenters a m, |c|+δ < U
  core_separated : ∀ c ∈ denseCoreCenters a m, ∀ d ∈ denseCoreCenters a m,
    c ≠ d → 2*δ < |c-d|
  M : ℝ
  M_two : 2 ≤ M
  cut_height : ∀ N : ℕ, denseSaddleHeight a N t U ≤ M
  l : ℝ
  r : ℝ
  K : ℝ
  c : ℝ
  L : ℝ
  l_pos : 0 < l
  l_lt_r : l < r
  K_pos : 0 < K
  c_pos : 0 < c
  L_pos : 0 < L
  c₁ : ℝ
  C₁ : ℝ
  c₁_pos : 0 < c₁
  C₁_pos : 0 < C₁
  Rₜ : ℝ
  Rₜ_one : 1 ≤ Rₜ
  Rₜ_cut : 4*U ≤ Rₜ
  carrier_compact : IsCompact (denseCoreCompactCarrier a m δ U M)
  carrier_avoid : ∀ z ∈ denseCoreCompactCarrier a m δ U M, z ≠ 0 ∧
    ∀ j : ℕ, 1-z^2/(a (j+1):ℂ)^2 ≠ 0
  local_control : ∀ N : ℕ, 1 ≤ N → ∀ u ∈ Icc U (a N/4),
    let H := denseSaddleHeight a N t
    0 < H u ∧ l*u^(q-1) ≤ H u ∧ H u ≤ r*u^(q-1) ∧ H u ≤ u ∧
    |denseSaddleCurveMap a N t u-u| ≤ K*u^(q-1)*Real.log (2+u) ∧
    c*H u^2 ≤ (densePairRoots a N (Icc (u-H u) (u+H u))).toReal ∧ |deriv H u| ≤ L
  small_gaps : ∀ n ≥ m, a (n+1)-a n < 2*Real.sqrt (t/2)
  tail_control : ∀ N ≥ m+1, ∃ R : ℝ, a N < R ∧ t*denseSaddleResolvent a N 2 R 0=1 ∧
    denseSaddlePositiveDomain a N t ∩ Ici U = Ico U R
  interior : ∀ N : ℕ, 1 ≤ N → ∀ x : ℝ, Rₜ ≤ x → x ≤ a N/16 →
    Nonempty (DenseSaddleSourcePoint a q t m U δ M c L c₁ C₁ N x)

/-- Readable type of the actual point witnesses belonging to fixed source geometry. -/
abbrev DenseSaddleSourceGeometry.Point {a : ℕ → ℝ} {q t : ℝ}
    (G : DenseSaddleSourceGeometry a q t) (N : ℕ) (x : ℝ) :=
  DenseSaddleSourcePoint a q t G.m G.U G.δ G.M G.c G.L G.c₁ G.C₁ N x

theorem DenseSaddleSourceGeometry.point_u_ge_cut_add_one
    {a : ℕ → ℝ} {q t : ℝ} (G : DenseSaddleSourceGeometry a q t)
    {N : ℕ} {x : ℝ} (P : G.Point N x) : G.U+1 ≤ P.u := by
  linarith [P.u_separated,G.U_one]

theorem DenseSaddleSourceGeometry.point_local_bounds
    {a : ℕ → ℝ} {q t : ℝ} (G : DenseSaddleSourceGeometry a q t)
    {N : ℕ} {x : ℝ} (hN : 1 ≤ N) (P : G.Point N x) :
    denseSaddleHeight a N t P.u ≤ P.u ∧
      G.c*denseSaddleHeight a N t P.u^2 ≤
        (densePairRoots a N (Icc (P.u-denseSaddleHeight a N t P.u)
          (P.u+denseSaddleHeight a N t P.u))).toReal ∧
      |deriv (denseSaddleHeight a N t) P.u| ≤ G.L := by
  have hu : P.u ∈ Icc G.U (a N/4) :=
    ⟨P.u_mem.1,by linarith [P.u_mem.1,P.u_mem.2,G.U_one]⟩
  have h := G.local_control N hN P.u hu
  exact ⟨h.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2⟩

/-- Original UC/LC construct the complete uniform geometry. In particular,
there is no independent saddle, compact product, slope, phase-gap or
finite-row cutoff premise. -/
theorem exists_denseSaddleSourceGeometry
    {ξ : Configuration} {a : ℕ → ℝ} {origin : Bool} {q C C₀ c₀ U₀ t : ℝ}
    (ha : PositiveRootSequence a) (hξ : ξ.mass = symmetricRootMeasure origin a)
    (hq : 1 < q) (hq₂ : q < 2) (hC : 0 < C) (hC₀ : 0 < C₀)
    (hc₀ : 0 < c₀) (ht : 0 < t)
    (hUpper : ∀ u s : ℝ, 0 ≤ u → 0 < s → (ξ.mass (Icc (u-s) (u+s))).toReal ≤
      C*(1+s*(1+u)^(q-1)+s^q))
    (hLower : ∀ u s : ℝ, U₀ ≤ u → C₀*u^(1-q) ≤ s → s ≤ u/4 →
      c₀*s*u^(q-1) ≤ (ξ.mass (Icc (u-s) (u+s) ∩ Ioi 0)).toReal) :
    Nonempty (DenseSaddleSourceGeometry a q t) := by
  obtain ⟨V,l,r,K,c,L,hV,hl,hlr,hK,hc,hL,hControl⟩ :=
    exists_denseSaddle_regular_graph_control ha hξ hq hq₂ hC hc₀ ht hUpper hLower
  obtain ⟨W,Ri,c₁,C₁,hW,hRi,hc₁,hC₁,_,hCritical,hInv⟩ :=
    exists_denseSaddle_inversion ha hξ hq hq₂ hC hc₀ ht hUpper hLower
  obtain ⟨m,U,hm,hAm,hLeft,hRight,hCut,hGaps,hTail⟩ :=
    exists_denseSaddleTailDomain ha hξ hq hC₀ hc₀ ht (max V W) hLower
  have hVU : V ≤ U := (le_max_left V W).trans (hAm.trans hLeft.le)
  have hWU : W ≤ U := (le_max_right V W).trans (hAm.trans hLeft.le)
  have hUone : 1 ≤ U := hV.trans hVU
  have hUpos : 0 < U := zero_lt_one.trans_le hUone
  obtain ⟨M₀,hM₀,hHeight⟩ := exists_denseSaddleCutHeight_bound hξ hq hq₂ hC ht hUpos.le hUpper
  let M := max M₀ 2
  have hMtwo : 2 ≤ M := le_max_right _ _
  have hCutHeight (N : ℕ) : denseSaddleHeight a N t U ≤ M :=
    (hHeight N).trans (le_max_left _ _)
  obtain ⟨δ,hδ,hδone,hInside,hSeparated,hCompact,hAvoid⟩ :=
    exists_denseCoreCompactCarrier ha hm hLeft hRight M
  have hLocal (N : ℕ) (hN : 1 ≤ N) (u : ℝ) (hu : u ∈ Icc U (a N/4)) :=
    hControl N hN u ⟨hVU.trans hu.1,hu.2⟩
  have hAvoidRoots : ∀ z ∈ denseCoreCompactCarrier a m δ U M, ∀ j : ℕ,
      z ≠ (a (j+1):ℂ) ∧ z ≠ -(a (j+1):ℂ) := by
    intro z hz j
    have hh := denseCoreCompactCarrier_ne_source ha hm hLeft hRight hδ hInside hSeparated z hz
    refine ⟨hh (a (j+1)) (Or.inr ⟨j+1,by omega,Or.inl rfl⟩),?_⟩
    simpa only [Complex.ofReal_neg] using hh (-a (j+1)) (Or.inr ⟨j+1,by omega,Or.inr rfl⟩)
  obtain ⟨Rg,hRg,hGap⟩ := exists_denseSaddleFixed_carrier_gap_of_upper_counts
    ha hξ hq hq₂ hC hl ht hUpper hCompact hAvoidRoots
  let Rₜ := max 1 (max Ri (max Rg (4*U)))
  have hRone : 1 ≤ Rₜ := le_max_left _ _
  have hRRi : Ri ≤ Rₜ := (le_max_left _ _).trans (le_max_right _ _)
  have hRRg : Rg ≤ Rₜ := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hRcut : 4*U ≤ Rₜ := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨{
    m := m
    m_pos := hm
    U := U
    U_one := hUone
    cut_left := hLeft
    cut_right := hRight
    δ := δ
    δ_pos := hδ
    δ_one := hδone
    core_inside := hInside
    core_separated := hSeparated
    M := M
    M_two := hMtwo
    cut_height := hCutHeight
    l := l
    r := r
    K := K
    c := c
    L := L
    l_pos := hl
    l_lt_r := hlr
    K_pos := hK
    c_pos := hc
    L_pos := hL
    c₁ := c₁
    C₁ := C₁
    c₁_pos := hc₁
    C₁_pos := hC₁
    Rₜ := Rₜ
    Rₜ_one := hRone
    Rₜ_cut := hRcut
    carrier_compact := hCompact
    carrier_avoid := hAvoid
    local_control := hLocal
    small_gaps := hGaps
    tail_control := hTail
    interior := ?_ }⟩
  intro N hN x hx hxN
  have hxcut : 4*U ≤ x := hRcut.trans hx
  have hNm : m+1 ≤ N := by
    by_contra h
    have hNm : N ≤ m := by omega
    have hAN := ha.2.1.monotoneOn hN hm hNm
    linarith
  obtain ⟨u,hu,hEq,hlu,hhu,hlo,hhi,hUnique⟩ := hInv N hN x (hRRi.trans hx) hxN
  have hUu : 2*U ≤ u := by linarith
  have huI : u ∈ Icc U (a N/4) := ⟨by linarith,hu.2⟩
  have hu8 : u ∈ Icc U (a N/8) := ⟨huI.1,by linarith⟩
  obtain ⟨hv,hLow,hHigh,hHU,hDisp,hCount,hSlope⟩ := hLocal N hN u huI
  have hCrit : t*denseSaddleResolvent a N 2 u (denseSaddleHeight a N t u)=1 :=
    denseSaddleHeight_spec a N t u hv
  obtain ⟨R,hR,hREq,hDomain⟩ := hTail N hNm
  refine ⟨{
    tail_index := hNm
    u := u
    u_mem := hu8
    u_separated := hUu
    map_eq := hEq
    x_lower := hlu
    x_upper := hhu
    height_pos := hv
    height_lower := hlo
    height_upper := hhi
    critical := hCrit
    rightEdge := R
    rightEdge_gt := hR
    rightEdge_eq := hREq
    tail_domain := hDomain
    local_gap := ?_
    fixed_gap := ?_ }⟩
  · apply denseSaddle_regular_graph_gap_and_shear
      (fun j _ => (ha.1 (j+1) (by omega)).ne') hN ht hc huI
      (fun r hr => (hLocal N hN r hr).1)
      (fun r hr => (hLocal N hN r hr).2.2.2.2.2.1)
      (fun r hr => (hLocal N hN r hr).2.2.2.2.2.2) hEq
  · intro z hz
    exact hGap N u (denseSaddleHeight a N t u) x z (hRRg.trans hx)
      (hUone.trans huI.1) hv hHU hLow hlu hhu hEq hz

end
end InfiniteDyson
