module

public import MatrixBMDrift.BesselAnalysis
public import InterlacingDiffusions.Analysis.ExponentialDeterminant
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Topology.Order.DenselyOrdered

/-! Positive generalized power minors and finite positive Bessel-series truncations. -/

@[expose] public section
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable





namespace MatrixBMDrift.BesqFiniteCauchyBinet
abbrev Increasing (N M : ℕ) := {f : Fin N → Fin M // StrictMono f}
abbrev InjectiveTuple (N M : ℕ) := {f : Fin N → Fin M // Function.Injective f}

/-- An injective tuple is uniquely an increasing tuple followed by a permutation. -/
def permuteIncreasing {N M : ℕ} (p : Increasing N M × Equiv.Perm (Fin N)) :
    InjectiveTuple N M := ⟨p.1.val ∘ p.2, p.1.property.injective.comp p.2.injective⟩

theorem permuteIncreasing_bijective (N M : ℕ) :
    Function.Bijective (@permuteIncreasing N M) := by
  constructor
  · rintro ⟨g, σ⟩ ⟨h, τ⟩ heq
    have heq : g.val ∘ σ = h.val ∘ τ := congrArg Subtype.val heq
    have hg : (g.val ∘ σ) ∘ σ.symm = g.val := by ext i; simp
    have hh : (g.val ∘ σ) ∘ τ.symm = h.val := by rw [heq]; ext i; simp
    have hm₁ : Monotone ((g.val ∘ σ) ∘ σ.symm) := hg.symm ▸ g.property.monotone
    have hm₂ : Monotone ((g.val ∘ σ) ∘ τ.symm) := hh.symm ▸ h.property.monotone
    have hgh : g.val = h.val := hg.symm.trans ((Tuple.unique_monotone hm₁ hm₂).trans hh)
    have hστ : σ = τ := by
      apply Equiv.ext
      intro i
      apply g.property.injective
      exact (congrFun heq i).trans (congrFun hgh (τ i)).symm
    exact Prod.ext (Subtype.ext hgh) hστ
  · intro f
    let σ := Tuple.sort f.val
    have hg : StrictMono (f.val ∘ σ) :=
      (Tuple.monotone_sort f.val).strictMono_of_injective (f.property.comp σ.injective)
    refine ⟨(⟨f.val ∘ σ, hg⟩, σ.symm), ?_⟩
    apply Subtype.ext
    funext i
    simp [permuteIncreasing]

/-- Splitting the finite sum over injective tuples into sorted tuples and permutations. -/
theorem sum_injective {N M : ℕ} (F : InjectiveTuple N M → ℝ) :
    (∑ f, F f) = ∑ g : Increasing N M, ∑ σ : Equiv.Perm (Fin N),
      F (permuteIncreasing (g, σ)) := by
  simpa only [Fintype.sum_prod_type] using
    (Fintype.sum_bijective permuteIncreasing (permuteIncreasing_bijective N M)
      (fun p => F (permuteIncreasing p)) F (fun _ => rfl)).symm

/-- Multilinear expansion of the rows of a rectangular matrix product. -/
theorem det_product_expand {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℝ)
    (B : Matrix (Fin M) (Fin N) ℝ) :
    (Matrix.of fun i j => ∑ k, A i k * B k j).det =
      ∑ f : Fin N → Fin M, (∏ i, A i (f i)) *
        (Matrix.of fun i j => B (f i) j).det := by
  let D := (Matrix.detRowAlternating : (Fin N → ℝ) [⋀^Fin N]→ₗ[ℝ] ℝ).toMultilinearMap
  have hrows : (Matrix.of fun i j => ∑ k, A i k * B k j) =
      (fun i => ∑ k, A i k • (fun j => B k j)) := by
    ext i j
    simp [Finset.sum_apply]
  rw [hrows]
  change D (fun i => ∑ k, A i k • (fun j => B k j)) = _
  rw [D.map_sum]
  apply Finset.sum_congr rfl
  intro f _
  exact D.map_smul_univ (fun i => A i (f i)) (fun i j => B (f i) j)

theorem det_rows_zero_of_not_injective {N M : ℕ}
    (B : Matrix (Fin M) (Fin N) ℝ) (f : Fin N → Fin M)
    (hf : ¬ Function.Injective f) : (Matrix.of fun i j => B (f i) j).det = 0 := by
  unfold Function.Injective at hf
  push Not at hf
  obtain ⟨i, j, hij, hne⟩ := hf
  apply Matrix.det_zero_of_row_eq hne
  funext k
  simp [hij]

/-- Finite Cauchy--Binet with no factorials or ordering conventions left implicit. -/
theorem determinant_comp {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℝ)
    (B : Matrix (Fin M) (Fin N) ℝ) :
    (Matrix.of fun i j => ∑ k, A i k * B k j).det =
      ∑ g : Increasing N M, (Matrix.of fun i j => A i (g.val j)).det *
        (Matrix.of fun i j => B (g.val i) j).det := by
  rw [det_product_expand]
  let F : (Fin N → Fin M) → ℝ := fun f =>
    (∏ i, A i (f i)) * (Matrix.of fun i j => B (f i) j).det
  have hfilter : (∑ f : InjectiveTuple N M, F f.val) = ∑ f, F f := by
    apply Fintype.sum_of_injective Subtype.val Subtype.val_injective
    · intro f hf
      have hn : ¬ Function.Injective f := fun h => hf ⟨⟨f, h⟩, rfl⟩
      simp only [F, det_rows_zero_of_not_injective B f hn, mul_zero]
    · intro f
      rfl
  change (∑ f, F f) = _
  rw [← hfilter, sum_injective]
  apply Finset.sum_congr rfl
  intro g _
  have hperm (σ : Equiv.Perm (Fin N)) :
      (Matrix.of fun i j => B (g.val (σ i)) j).det =
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * (Matrix.of fun i j => B (g.val i) j).det := by
    change ((Matrix.of fun i j => B (g.val i) j).submatrix σ id).det = _
    exact Matrix.det_permute σ (Matrix.of fun i j => B (g.val i) j)
  have hdetA : (∑ σ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
      ∏ i, A i (g.val (σ i))) = (Matrix.of fun i j => A i (g.val j)).det := by
    rw [← Matrix.det_transpose, Matrix.det_apply']
    rfl
  simp only [F, permuteIncreasing, Function.comp_apply, hperm]
  calc
    _ = (∑ σ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∏ i, A i (g.val (σ i))) * (Matrix.of fun i j => B (g.val i) j).det := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro σ _
      ring
    _ = _ := by rw [hdetA]

end MatrixBMDrift.BesqFiniteCauchyBinet


namespace MatrixBMDrift

/-- Generalized Vandermonde positivity, with arbitrary strictly ordered natural powers. -/
theorem det_natPow_pos {n : ℕ} (x : Fin n → ℝ) (k : Fin n → ℕ)
    (hx : StrictMono x) (hxpos : ∀ i, 0 < x i) (hk : StrictMono k) :
    0 < (Matrix.of fun i j => x i ^ k j).det := by
  have hlog : StrictMono (fun i => Real.log (x i)) := by
    intro i j hij
    exact Real.log_lt_log (hxpos i) (hx hij)
  have hcast : StrictMono (fun j => (k j : ℝ)) := by
    intro i j hij
    exact Nat.cast_lt.mpr (hk hij)
  have h := InterlacingDiffusions.exponentialDet_pos
    (fun i => Real.log (x i)) (fun j => (k j : ℝ)) hlog hcast
  simpa only [InterlacingDiffusions.exponentialDet, mul_comm (Real.log _) _,
    Real.exp_nat_mul, Real.exp_log (hxpos _)] using h

/-- Generalized power minors remain nonnegative when a row parameter reaches zero. -/
theorem det_natPow_nonneg {n : ℕ} (x : Fin n → ℝ) (k : Fin n → ℕ)
    (hx : StrictMono x) (hxnonneg : ∀ i, 0 ≤ x i) (hk : StrictMono k) :
    0 ≤ (Matrix.of fun i j => x i ^ k j).det := by
  have hc : Continuous (fun ε : ℝ => (Matrix.of fun i j => (x i + ε) ^ k j).det) := by
    apply Continuous.matrix_det
    apply continuous_matrix
    intro i j
    change Continuous (fun ε : ℝ => (x i + ε) ^ k j)
    fun_prop
  have he : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      0 ≤ (Matrix.of fun i j => (x i + ε) ^ k j).det := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (det_natPow_pos (fun i => x i + ε) k
      (fun i j hij => by dsimp; linarith [hx hij])
      (fun i => add_pos_of_nonneg_of_pos (hxnonneg i) hε) hk).le
  have hlim : Filter.Tendsto (fun ε : ℝ => (Matrix.of fun i j => (x i + ε) ^ k j).det)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (nhds ((Matrix.of fun i j => (x i + 0) ^ k j).det)) :=
    hc.continuousWithinAt.tendsto
  simpa only [add_zero] using ge_of_tendsto hlim he

/-- The initial consecutive-power minor is strictly positive even at zero. -/
theorem det_consecutive_natPow_pos {n : ℕ} (x : Fin n → ℝ) (hx : StrictMono x) :
    0 < (Matrix.of fun i j : Fin n => x i ^ (j : ℕ)).det := by
  change 0 < (Matrix.vandermonde x).det
  rw [Matrix.det_vandermonde]
  apply Finset.prod_pos
  intro i _
  apply Finset.prod_pos
  intro j hj
  exact sub_pos.mpr (hx (Finset.mem_Ioi.mp hj))

/-- Transposing the generalized power matrix preserves its positive determinant. -/
theorem det_natPow_transpose_pos {n : ℕ} (x : Fin n → ℝ) (k : Fin n → ℕ)
    (hx : StrictMono x) (hxpos : ∀ i, 0 < x i) (hk : StrictMono k) :
    0 < (Matrix.of fun i j => x j ^ k i).det := by
  change 0 < (Matrix.transpose (Matrix.of fun i j => x i ^ k j)).det
  rw [Matrix.det_transpose]
  exact det_natPow_pos x k hx hxpos hk

/-- Every coefficient in the regular Bessel series is strictly positive. -/
theorem besselSeries_coefficient_pos (ν : ℝ) (hν : 0 ≤ ν) (m : ℕ) :
    0 < 1 / ((2 : ℝ) ^ (2 * (m : ℝ) + ν) * (m.factorial : ℝ) *
      Real.Gamma ((m : ℝ) + ν + 1)) := by
  apply one_div_pos.mpr
  apply mul_pos
  · exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (by positivity)
  · exact Real.Gamma_pos_of_pos (by positivity)

/-- A truncation of a kernel with positive power-series coefficients. -/
def positivePowerTruncation {n : ℕ} (c : ℕ → ℝ) (M : ℕ)
    (x y : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ∑ k : Fin M, x i ^ (k : ℕ) * (c k * y j ^ (k : ℕ))

/-- The first ordered minor gives a strictly positive lower bound, uniformly in
the truncation length. -/
theorem positivePowerTruncation_det_lower {n M : ℕ} (c : ℕ → ℝ)
    (x y : Fin n → ℝ) (hc : ∀ k, 0 < c k)
    (hx : StrictMono x) (hy : StrictMono y)
    (hxpos : ∀ i, 0 < x i) (hypos : ∀ i, 0 < y i) (hM : n ≤ M) :
    (∏ i : Fin n, c i) * (Matrix.of fun i j : Fin n => x i ^ (j : ℕ)).det *
      (Matrix.of fun i j : Fin n => y j ^ (i : ℕ)).det ≤
      (positivePowerTruncation c M x y).det := by
  classical
  let A : Matrix (Fin n) (Fin M) ℝ := fun i k => x i ^ (k : ℕ)
  let B : Matrix (Fin M) (Fin n) ℝ := fun k j => c k * y j ^ (k : ℕ)
  let g₀ : BesqFiniteCauchyBinet.Increasing n M :=
    ⟨Fin.castLE hM, Fin.strictMono_castLE hM⟩
  have hminor (g : BesqFiniteCauchyBinet.Increasing n M) :
      0 < (Matrix.of fun i j => A i (g.val j)).det *
        (Matrix.of fun i j => B (g.val i) j).det := by
    have hg : StrictMono (fun i => (g.val i : ℕ)) := fun _ _ hij => g.property hij
    apply mul_pos (det_natPow_pos x _ hx hxpos hg)
    change 0 < (Matrix.of fun i j => c (g.val i) * y j ^ (g.val i : ℕ)).det
    have hd := Matrix.det_mul_column (fun i => c (g.val i))
      (Matrix.of fun i j => y j ^ (g.val i : ℕ))
    simp only [Matrix.of_apply] at hd
    rw [hd]
    exact mul_pos (Finset.prod_pos fun i _ => hc _) (det_natPow_transpose_pos y _ hy hypos hg)
  have h := Finset.single_le_sum (fun g (_ : g ∈ Finset.univ) => (hminor g).le)
    (Finset.mem_univ g₀)
  rw [← BesqFiniteCauchyBinet.determinant_comp A B] at h
  have heq : (Matrix.of fun i j => B (g₀.val i) j).det =
      (∏ i : Fin n, c i) * (Matrix.of fun i j : Fin n => y j ^ (i : ℕ)).det := by
    exact Matrix.det_mul_column (fun i : Fin n => c i)
      (Matrix.of fun i j : Fin n => y j ^ (i : ℕ))
  rw [heq] at h
  simpa only [A, B, g₀, Fin.val_castLE, Matrix.of_apply, mul_left_comm, mul_assoc,
    positivePowerTruncation] using h

/-- Strict positivity is preserved at the infinite-series limit because a fixed
positive minor bounds every sufficiently long truncation from below. -/
theorem det_positivePowerSeries_pos {n : ℕ} (c : ℕ → ℝ)
    (x y : Fin n → ℝ) (hc : ∀ k, 0 < c k)
    (hx : StrictMono x) (hy : StrictMono y)
    (hxpos : ∀ i, 0 < x i) (hypos : ∀ i, 0 < y i)
    (hs : ∀ i j, Summable (fun k : ℕ => x i ^ k * (c k * y j ^ k))) :
    0 < (Matrix.of fun i j => ∑' k : ℕ, x i ^ k * (c k * y j ^ k)).det := by
  let L := (∏ i : Fin n, c i) * (Matrix.of fun i j : Fin n => x i ^ (j : ℕ)).det *
    (Matrix.of fun i j : Fin n => y j ^ (i : ℕ)).det
  have hL : 0 < L := by
    apply mul_pos
    · exact mul_pos (Finset.prod_pos fun i _ => hc _)
        (det_natPow_pos x (fun i => (i : ℕ)) hx hxpos (fun _ _ h => h))
    · exact det_natPow_transpose_pos y (fun i => (i : ℕ)) hy hypos (fun _ _ h => h)
  have hlim : Filter.Tendsto (fun M => positivePowerTruncation c M x y)
      Filter.atTop (nhds (Matrix.of fun i j => ∑' k : ℕ, x i ^ k * (c k * y j ^ k))) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    change Filter.Tendsto (fun M => ∑ k : Fin M, x i ^ (k : ℕ) * (c k * y j ^ (k : ℕ)))
      Filter.atTop (nhds (∑' k : ℕ, x i ^ k * (c k * y j ^ k)))
    have heq : (fun M => ∑ k : Fin M, x i ^ (k : ℕ) * (c k * y j ^ (k : ℕ))) =
        (fun M => ∑ k ∈ Finset.range M, x i ^ k * (c k * y j ^ k)) := by
      funext M
      exact Fin.sum_univ_eq_sum_range (fun k => x i ^ k * (c k * y j ^ k)) M
    rw [heq]
    exact (hs i j).hasSum.tendsto_sum_nat
  have hd := ((continuous_id : Continuous (fun A : Matrix (Fin n) (Fin n) ℝ => A)).matrix_det.tendsto _).comp hlim
  apply hL.trans_le
  apply ge_of_tendsto hd
  filter_upwards [Filter.eventually_ge_atTop n] with M hM
  exact positivePowerTruncation_det_lower c x y hc hx hy hxpos hypos hM

/-- The regular Bessel kernel is strictly totally positive on positive arguments. -/
theorem det_besselSeries_mul_pos {n : ℕ} {ν : ℝ} (hν : 0 ≤ ν)
    (x y : Fin n → ℝ) (hx : StrictMono x) (hy : StrictMono y)
    (hxpos : ∀ i, 0 < x i) (hypos : ∀ i, 0 < y i) :
    0 < (Matrix.of fun i j => besselSeries ν (x i * y j)).det := by
  let c : ℕ → ℝ := fun m => 1 / ((2 : ℝ) ^ (2 * (m : ℝ) + ν) *
    (m.factorial : ℝ) * Real.Gamma ((m : ℝ) + ν + 1))
  have heq (i j : Fin n) (m : ℕ) :
      x i ^ m * (c m * y j ^ m) =
        (x i * y j) ^ m / ((2 : ℝ) ^ (2 * (m : ℝ) + ν) *
          (m.factorial : ℝ) * Real.Gamma ((m : ℝ) + ν + 1)) := by
    rw [mul_pow]
    dsimp [c]
    ring
  have hs (i j : Fin n) : Summable (fun m : ℕ => x i ^ m * (c m * y j ^ m)) :=
    (summable_besselSeries hν (x i * y j)).congr (fun m => (heq i j m).symm)
  have h := det_positivePowerSeries_pos c x y
    (fun m => besselSeries_coefficient_pos ν hν m) hx hy hxpos hypos hs
  convert h using 1
  congr 1
  ext i j
  exact (tsum_congr (heq i j)).symm

/-- The first ordered minor gives a strictly positive lower bound, uniformly in
the truncation length. -/
theorem positivePowerTruncation_det_lower_of_nonneg {n M : ℕ} (c : ℕ → ℝ)
    (x y : Fin n → ℝ) (hc : ∀ k, 0 < c k)
    (hx : StrictMono x) (hy : StrictMono y)
    (hxnonneg : ∀ i, 0 ≤ x i) (hypos : ∀ i, 0 < y i) (hM : n ≤ M) :
    (∏ i : Fin n, c i) * (Matrix.of fun i j : Fin n => x i ^ (j : ℕ)).det *
      (Matrix.of fun i j : Fin n => y j ^ (i : ℕ)).det ≤
      (positivePowerTruncation c M x y).det := by
  classical
  let A : Matrix (Fin n) (Fin M) ℝ := fun i k => x i ^ (k : ℕ)
  let B : Matrix (Fin M) (Fin n) ℝ := fun k j => c k * y j ^ (k : ℕ)
  let g₀ : BesqFiniteCauchyBinet.Increasing n M :=
    ⟨Fin.castLE hM, Fin.strictMono_castLE hM⟩
  have hminor (g : BesqFiniteCauchyBinet.Increasing n M) :
      0 ≤ (Matrix.of fun i j => A i (g.val j)).det *
        (Matrix.of fun i j => B (g.val i) j).det := by
    have hg : StrictMono (fun i => (g.val i : ℕ)) := fun _ _ hij => g.property hij
    apply mul_nonneg (det_natPow_nonneg x _ hx hxnonneg hg)
    apply le_of_lt
    change 0 < (Matrix.of fun i j => c (g.val i) * y j ^ (g.val i : ℕ)).det
    have hd := Matrix.det_mul_column (fun i => c (g.val i))
      (Matrix.of fun i j => y j ^ (g.val i : ℕ))
    simp only [Matrix.of_apply] at hd
    rw [hd]
    exact mul_pos (Finset.prod_pos fun i _ => hc _) (det_natPow_transpose_pos y _ hy hypos hg)
  have h := Finset.single_le_sum (fun g (_ : g ∈ Finset.univ) => hminor g)
    (Finset.mem_univ g₀)
  rw [← BesqFiniteCauchyBinet.determinant_comp A B] at h
  have heq : (Matrix.of fun i j => B (g₀.val i) j).det =
      (∏ i : Fin n, c i) * (Matrix.of fun i j : Fin n => y j ^ (i : ℕ)).det := by
    exact Matrix.det_mul_column (fun i : Fin n => c i)
      (Matrix.of fun i j : Fin n => y j ^ (i : ℕ))
  rw [heq] at h
  simpa only [A, B, g₀, Fin.val_castLE, Matrix.of_apply, mul_left_comm, mul_assoc,
    positivePowerTruncation] using h

/-- Strict positivity is preserved at the infinite-series limit because a fixed
positive minor bounds every sufficiently long truncation from below. -/
theorem det_positivePowerSeries_pos_of_nonneg {n : ℕ} (c : ℕ → ℝ)
    (x y : Fin n → ℝ) (hc : ∀ k, 0 < c k)
    (hx : StrictMono x) (hy : StrictMono y)
    (hxnonneg : ∀ i, 0 ≤ x i) (hypos : ∀ i, 0 < y i)
    (hs : ∀ i j, Summable (fun k : ℕ => x i ^ k * (c k * y j ^ k))) :
    0 < (Matrix.of fun i j => ∑' k : ℕ, x i ^ k * (c k * y j ^ k)).det := by
  let L := (∏ i : Fin n, c i) * (Matrix.of fun i j : Fin n => x i ^ (j : ℕ)).det *
    (Matrix.of fun i j : Fin n => y j ^ (i : ℕ)).det
  have hL : 0 < L := by
    apply mul_pos
    · exact mul_pos (Finset.prod_pos fun i _ => hc _)
        (det_consecutive_natPow_pos x hx)
    · exact det_natPow_transpose_pos y (fun i => (i : ℕ)) hy hypos (fun _ _ h => h)
  have hlim : Filter.Tendsto (fun M => positivePowerTruncation c M x y)
      Filter.atTop (nhds (Matrix.of fun i j => ∑' k : ℕ, x i ^ k * (c k * y j ^ k))) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    change Filter.Tendsto (fun M => ∑ k : Fin M, x i ^ (k : ℕ) * (c k * y j ^ (k : ℕ)))
      Filter.atTop (nhds (∑' k : ℕ, x i ^ k * (c k * y j ^ k)))
    have heq : (fun M => ∑ k : Fin M, x i ^ (k : ℕ) * (c k * y j ^ (k : ℕ))) =
        (fun M => ∑ k ∈ Finset.range M, x i ^ k * (c k * y j ^ k)) := by
      funext M
      exact Fin.sum_univ_eq_sum_range (fun k => x i ^ k * (c k * y j ^ k)) M
    rw [heq]
    exact (hs i j).hasSum.tendsto_sum_nat
  have hd := ((continuous_id : Continuous (fun A : Matrix (Fin n) (Fin n) ℝ => A)).matrix_det.tendsto _).comp hlim
  apply hL.trans_le
  apply ge_of_tendsto hd
  filter_upwards [Filter.eventually_ge_atTop n] with M hM
  exact positivePowerTruncation_det_lower_of_nonneg c x y hc hx hy hxnonneg hypos hM

/-- The regular Bessel kernel is strictly totally positive on positive arguments. -/
theorem det_besselSeries_mul_pos_of_nonneg {n : ℕ} {ν : ℝ} (hν : 0 ≤ ν)
    (x y : Fin n → ℝ) (hx : StrictMono x) (hy : StrictMono y)
    (hxnonneg : ∀ i, 0 ≤ x i) (hypos : ∀ i, 0 < y i) :
    0 < (Matrix.of fun i j => besselSeries ν (x i * y j)).det := by
  let c : ℕ → ℝ := fun m => 1 / ((2 : ℝ) ^ (2 * (m : ℝ) + ν) *
    (m.factorial : ℝ) * Real.Gamma ((m : ℝ) + ν + 1))
  have heq (i j : Fin n) (m : ℕ) :
      x i ^ m * (c m * y j ^ m) =
        (x i * y j) ^ m / ((2 : ℝ) ^ (2 * (m : ℝ) + ν) *
          (m.factorial : ℝ) * Real.Gamma ((m : ℝ) + ν + 1)) := by
    rw [mul_pow]
    dsimp [c]
    ring
  have hs (i j : Fin n) : Summable (fun m : ℕ => x i ^ m * (c m * y j ^ m)) :=
    (summable_besselSeries hν (x i * y j)).congr (fun m => (heq i j m).symm)
  have h := det_positivePowerSeries_pos_of_nonneg c x y
    (fun m => besselSeries_coefficient_pos ν hν m) hx hy hxnonneg hypos hs
  convert h using 1
  congr 1
  ext i j
  exact (tsum_congr (heq i j)).symm

/-- Strict positivity of the determinant of the actual regular BESQ eigenfunctions. -/
theorem det_besselPhi_pos {n : ℕ} {ν : ℝ} (hν : 0 ≤ ν)
    (rate x : Fin n → ℝ) (hrate : StrictMono rate) (hx : StrictMono x)
    (hratepos : ∀ i, 0 < rate i) (hxpos : ∀ i, 0 < x i) :
    0 < (Matrix.of fun i j => besselPhi ν (rate i) (x j)).det := by
  exact det_besselSeries_mul_pos hν (fun i => 2 * rate i) x
    (fun i j hij => mul_lt_mul_of_pos_left (hrate hij) (by norm_num)) hx
    (fun i => mul_pos (by norm_num) (hratepos i)) hxpos

/-- The zero-rate endpoint is allowed in an otherwise strictly ordered rate row. -/
theorem det_besselPhi_pos_of_nonneg_rates {n : ℕ} {ν : ℝ} (hν : 0 ≤ ν)
    (rate x : Fin n → ℝ) (hrate : StrictMono rate) (hx : StrictMono x)
    (hratenonneg : ∀ i, 0 ≤ rate i) (hxpos : ∀ i, 0 < x i) :
    0 < (Matrix.of fun i j => besselPhi ν (rate i) (x j)).det := by
  exact det_besselSeries_mul_pos_of_nonneg hν (fun i => 2 * rate i) x
    (fun i j hij => mul_lt_mul_of_pos_left (hrate hij) (by norm_num)) hx
    (fun i => mul_nonneg (by norm_num) (hratenonneg i)) hxpos

/-- Equation (13) has a strictly positive denominator throughout the chamber,
including a zero first rate. -/
theorem determinantH_besselPhi_pos {n : ℕ} {ν : ℝ} (hν : 0 ≤ ν)
    (rate x : Fin n → ℝ) (hrate : StrictMono rate) (hx : StrictMono x)
    (hratenonneg : ∀ i, 0 ≤ rate i) (hxpos : ∀ i, 0 < x i) :
    0 < determinantH (besselPhi ν) rate x := by
  exact det_besselPhi_pos_of_nonneg_rates hν rate x hrate hx hratenonneg hxpos

/-- The actual BESQ transition determinant is strictly positive on the ordered
positive chamber at every positive time. -/
theorem det_besqDensity_pos {n : ℕ} {ν : ℝ} (hν : 0 ≤ ν)
    (t : Time) (ht : 0 < t) (x y : Fin n → ℝ)
    (hx : StrictMono x) (hy : StrictMono y)
    (hxpos : ∀ i, 0 < x i) (hypos : ∀ i, 0 < y i) :
    0 < (Matrix.of fun i j => besqDensity ν t (x i) (y j)).det := by
  have ht' : 0 < (t : ℝ) := ht
  have ht2 : 0 < (t : ℝ) ^ 2 := sq_pos_of_pos ht'
  let z : Fin n → ℝ := fun i => x i / (t : ℝ) ^ 2
  let R : Fin n → ℝ := fun i => Real.exp (-x i / (2 * (t : ℝ)))
  let C : Fin n → ℝ := fun j => (2 * (t : ℝ))⁻¹ * (y j / (t : ℝ)) ^ ν *
    Real.exp (-y j / (2 * (t : ℝ)))
  let K : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => besselSeries ν (z i * y j)
  have hK : 0 < K.det := det_besselSeries_mul_pos hν z y
    (fun i j hij => (div_lt_div_iff_of_pos_right ht2).mpr (hx hij)) hy
    (fun i => div_pos (hxpos i) ht2) hypos
  have hR (i : Fin n) : 0 < R i := Real.exp_pos _
  have hC (j : Fin n) : 0 < C j := by
    exact mul_pos (mul_pos (inv_pos.mpr (mul_pos (by norm_num) ht'))
      (Real.rpow_pos_of_pos (div_pos (hypos j) ht') _)) (Real.exp_pos _)
  have heq : (Matrix.of fun i j => besqDensity ν t (x i) (y j)) =
      Matrix.of (fun i j => R i * (C j * K i j)) := by
    ext i j
    dsimp [besqDensity, R, C, K, z]
    rw [show -(x i + y j) / (2 * (t : ℝ)) =
      -x i / (2 * (t : ℝ)) + -y j / (2 * (t : ℝ)) by ring, Real.exp_add]
    rw [show x i * y j / (t : ℝ) ^ 2 = x i / (t : ℝ) ^ 2 * y j by ring]
    ring
  have hrow := Matrix.det_mul_column R (fun i j => C j * K i j)
  rw [heq, hrow]
  have hd := Matrix.det_mul_row C K
  change Matrix.det (fun i j => C j * K i j) = _ at hd
  rw [hd]
  exact mul_pos (Finset.prod_pos fun i _ => hR i)
    (mul_pos (Finset.prod_pos fun j _ => hC j) hK)

/-- The actual BESQ transition determinant is strictly positive on the ordered
positive chamber at every positive time. -/
theorem det_besqDensity_pos_of_nonneg_start {n : ℕ} {ν : ℝ} (hν : 0 ≤ ν)
    (t : Time) (ht : 0 < t) (x y : Fin n → ℝ)
    (hx : StrictMono x) (hy : StrictMono y)
    (hxnonneg : ∀ i, 0 ≤ x i) (hypos : ∀ i, 0 < y i) :
    0 < (Matrix.of fun i j => besqDensity ν t (x i) (y j)).det := by
  have ht' : 0 < (t : ℝ) := ht
  have ht2 : 0 < (t : ℝ) ^ 2 := sq_pos_of_pos ht'
  let z : Fin n → ℝ := fun i => x i / (t : ℝ) ^ 2
  let R : Fin n → ℝ := fun i => Real.exp (-x i / (2 * (t : ℝ)))
  let C : Fin n → ℝ := fun j => (2 * (t : ℝ))⁻¹ * (y j / (t : ℝ)) ^ ν *
    Real.exp (-y j / (2 * (t : ℝ)))
  let K : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => besselSeries ν (z i * y j)
  have hK : 0 < K.det := det_besselSeries_mul_pos_of_nonneg hν z y
    (fun i j hij => (div_lt_div_iff_of_pos_right ht2).mpr (hx hij)) hy
    (fun i => div_nonneg (hxnonneg i) ht2.le) hypos
  have hR (i : Fin n) : 0 < R i := Real.exp_pos _
  have hC (j : Fin n) : 0 < C j := by
    exact mul_pos (mul_pos (inv_pos.mpr (mul_pos (by norm_num) ht'))
      (Real.rpow_pos_of_pos (div_pos (hypos j) ht') _)) (Real.exp_pos _)
  have heq : (Matrix.of fun i j => besqDensity ν t (x i) (y j)) =
      Matrix.of (fun i j => R i * (C j * K i j)) := by
    ext i j
    dsimp [besqDensity, R, C, K, z]
    rw [show -(x i + y j) / (2 * (t : ℝ)) =
      -x i / (2 * (t : ℝ)) + -y j / (2 * (t : ℝ)) by ring, Real.exp_add]
    rw [show x i * y j / (t : ℝ) ^ 2 = x i / (t : ℝ) ^ 2 * y j by ring]
    ring
  have hrow := Matrix.det_mul_column R (fun i j => C j * K i j)
  rw [heq, hrow]
  have hd := Matrix.det_mul_row C K
  change Matrix.det (fun i j => C j * K i j) = _ at hd
  rw [hd]
  exact mul_pos (Finset.prod_pos fun i _ => hR i)
    (mul_pos (Finset.prod_pos fun j _ => hC j) hK)

end MatrixBMDrift
