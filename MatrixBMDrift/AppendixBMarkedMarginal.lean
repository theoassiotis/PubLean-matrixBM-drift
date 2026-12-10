module

public import MatrixBMDrift.AppendixBMarkedIntegration
public import MatrixBMDrift.AppendixBDeterminantalMarginal
public import MatrixBMDrift.AppendixBDeterminantalSingleTime

/-! Actual coordinate marginals for a finite grid of time marks. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Matrix MeasureTheory
open scoped BigOperators ENNReal

namespace MatrixBMDrift.AppendixB

/-- The determinant at fixed time marks and variable spatial coordinates. -/
def timeMarkedDeterminant {τ : Type*} {k : ℕ} (K : τ → ℝ → τ → ℝ → ℝ)
    (γ : Fin k → τ) (x : Fin k → ℝ) : ℝ :=
  markedKernelDeterminant K (fun i => (γ i, x i))

/-- Multiplicity of a time in a fixed tuple of marks. -/
def markCount {τ : Type*} [DecidableEq τ] {k : ℕ} (γ : Fin k → τ) (a : τ) : ℕ :=
  (Finset.univ.filter fun i => γ i = a).card

/-- Scalar integration laws, imposed almost everywhere in the retained coordinates. -/
def VariableMarkedScalarRecursion {τ : Type*} [DecidableEq τ] (μ : Measure ℝ)
    (K : τ → ℝ → τ → ℝ → ℝ) (capacity : τ → ℕ) : Prop :=
  ∀ k (γ : Fin k → τ) a,
    ∀ᵐ x ∂Measure.pi (fun _ : Fin k => μ),
      (∫ u, timeMarkedDeterminant K (Fin.cons a γ) (Fin.cons u x) ∂μ) =
        ((capacity a : ℝ) - (markCount γ a : ℝ)) * timeMarkedDeterminant K γ x

/-- Density transport needs only almost-everywhere measurability. -/
theorem map_withDensity_measurableEquiv_ae {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    (e : α ≃ᵐ β) (he : MeasurePreserving e μ ν)
    (H : α → ℝ≥0∞) (hH : AEMeasurable H μ) :
    (μ.withDensity H).map e = ν.withDensity (fun z => H (e.symm z)) := by
  have h1 := hH.ae_eq_mk
  have h2 : (fun z => H (e.symm z)) =ᵐ[ν] (fun z => hH.mk H (e.symm z)) :=
    he.symm.quasiMeasurePreserving.ae h1
  rw [withDensity_congr_ae h1,
    map_withDensity_measurableEquiv e he _ hH.measurable_mk]
  exact withDensity_congr_ae h2.symm

/-- Signed Fubini for an integrable density without pointwise measurability assumptions. -/
theorem map_withDensity_snd_ofReal_integrable {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν]
    (f : α × β → ℝ) (hi : Integrable f (μ.prod ν))
    (hn : ∀ᵐ p ∂μ.prod ν, 0 ≤ f p) :
    ((μ.prod ν).withDensity (fun p => ENNReal.ofReal (f p))).map Prod.snd =
      ν.withDensity (fun y => ENNReal.ofReal (∫ a, f (a,y) ∂μ)) := by
  let g := hi.aestronglyMeasurable.mk f
  have hg : Measurable g := hi.aestronglyMeasurable.measurable_mk
  have heq : f =ᵐ[μ.prod ν] g := hi.aestronglyMeasurable.ae_eq_mk
  have hgi : Integrable g (μ.prod ν) := hi.congr heq
  have hgn : ∀ᵐ p ∂μ.prod ν, 0 ≤ g p := by
    filter_upwards [hn, heq] with p hp he
    simpa only [← he] using hp
  have hsec := Measure.ae_ae_of_ae_prod
    ((Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae heq)
  have hd : (μ.prod ν).withDensity (fun p => ENNReal.ofReal (f p)) =
      (μ.prod ν).withDensity (fun p => ENNReal.ofReal (g p)) :=
    withDensity_congr_ae (heq.fun_comp ENNReal.ofReal)
  rw [hd, map_withDensity_snd_ofReal μ ν g hg hgi hgn]
  apply withDensity_congr_ae
  filter_upwards [hsec] with y hy
  exact congrArg ENNReal.ofReal (integral_congr_ae hy).symm

/-- Deleting the first marked coordinate transports the actual signed density.
Both integrability and positivity of the lower density are inherited. -/
theorem map_variableTimeMarkedDensity_tail {τ : Type*} [DecidableEq τ] {k : ℕ} {capacity : τ → ℕ}
    (μ : Measure ℝ) [SigmaFinite μ] (K : τ → ℝ → τ → ℝ → ℝ)
    (hrec : VariableMarkedScalarRecursion μ K capacity) (γ : Fin k → τ) (a : τ) (c : ℝ)
    (hi : Integrable (fun x => c * timeMarkedDeterminant K (Fin.cons a γ) x)
      (Measure.pi (fun _ : Fin (k+1) => μ)))
    (hn : ∀ᵐ x ∂Measure.pi (fun _ : Fin (k+1) => μ),
      0 ≤ c * timeMarkedDeterminant K (Fin.cons a γ) x) :
    let d := c * ((capacity a : ℝ) - (markCount γ a : ℝ))
    ((Measure.pi (fun _ : Fin (k+1) => μ)).withDensity
      (fun x => ENNReal.ofReal (c * timeMarkedDeterminant K (Fin.cons a γ) x))).map Fin.tail =
      (Measure.pi (fun _ : Fin k => μ)).withDensity
        (fun x => ENNReal.ofReal (d * timeMarkedDeterminant K γ x)) ∧
    Integrable (fun x => d * timeMarkedDeterminant K γ x)
      (Measure.pi (fun _ : Fin k => μ)) ∧
    (∀ᵐ x ∂Measure.pi (fun _ : Fin k => μ), 0 ≤ d * timeMarkedDeterminant K γ x) := by
  dsimp only
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => ℝ) 0
  have he := measurePreserving_piFinSuccAbove (fun _ : Fin (k+1) => μ) 0
  have hip := he.symm.integrable_comp_emb e.symm.measurableEmbedding |>.mpr hi
  change Integrable (fun p : ℝ × (Fin k → ℝ) =>
    c * timeMarkedDeterminant K (Fin.cons a γ) (e.symm p))
    (μ.prod (Measure.pi (fun _ : Fin k => μ))) at hip
  have hnp := he.symm.quasiMeasurePreserving.ae hn
  have heq (u : ℝ) (x : Fin k → ℝ) : e.symm (u,x) = Fin.cons u x := by
    simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
  have hsection : (fun x => ∫ u, c * timeMarkedDeterminant K (Fin.cons a γ)
      (e.symm (u,x)) ∂μ) =ᵐ[Measure.pi (fun _ : Fin k => μ)]
      (fun x => (c * ((capacity a : ℝ) - (markCount γ a : ℝ))) * timeMarkedDeterminant K γ x) := by
    filter_upwards [hrec k γ a] with x hx
    simp_rw [heq]
    rw [integral_const_mul, hx]
    ring
  have hsecpos := Measure.ae_ae_of_ae_prod
    ((Measure.measurePreserving_swap (μ := Measure.pi (fun _ : Fin k => μ))
      (ν := μ)).quasiMeasurePreserving.ae hnp)
  refine ⟨?_, hip.integral_prod_right.congr hsection, ?_⟩
  · have ht : (Fin.tail : (Fin (k+1) → ℝ) → (Fin k → ℝ)) = Prod.snd ∘ e := by
      funext y i
      simp [e, MeasurableEquiv.piFinSuccAbove, Fin.tail_def]
    rw [ht, ← Measure.map_map measurable_snd e.measurable,
      map_withDensity_measurableEquiv_ae e he _ hi.aestronglyMeasurable.aemeasurable.ennreal_ofReal]
    rw [map_withDensity_snd_ofReal_integrable _ _ _ hip hnp]
    exact withDensity_congr_ae (hsection.fun_comp ENNReal.ofReal)
  · filter_upwards [hsecpos, hsection] with x hx hx'
    rw [← hx']
    exact integral_nonneg_of_ae hx

/-- The proved scalar recursion follows from the kernel's exact product laws
on any spatial set carrying the whole base measure. -/
theorem variableMarkedScalarRecursion_of_product_on {τ : Type*} [LinearOrder τ] {capacity : τ → ℕ}
    (μ : Measure ℝ) [SigmaFinite μ] (K : τ → ℝ → τ → ℝ → ℝ)
    (I : Set ℝ) (hμ : ∀ᵐ u ∂μ, u ∈ I)
    (hd : ∀ a, Integrable (fun u => K a u a u) μ ∧ (∫ u, K a u a u ∂μ) = (capacity a : ℝ))
    (hp : ∀ s u, u ∈ I → ∀ t v, v ∈ I → ∀ a,
      Integrable (fun y => K s u a y * K a y t v) μ ∧
      (∫ y, K s u a y * K a y t v ∂μ) =
        (1 - (if s < a then 1 else 0) - (if a < t then 1 else 0)) * K s u t v) :
    VariableMarkedScalarRecursion μ K capacity := by
  classical
  intro k γ a
  have hx : ∀ᵐ x ∂Measure.pi (fun _ : Fin k => μ), ∀ i, x i ∈ I := by
    apply ae_all_iff.mpr
    intro i
    exact Measure.tendsto_eval_ae_ae hμ
  filter_upwards [hx] with x hx
  have h := integral_markedKernelDeterminant_prepend μ K (fun i => (γ i,x i)) a (hd a)
    (fun i j => hp (γ i) (x i) (hx i) (γ j) (x j) (hx j) a)
  have hpair (u : ℝ) : (fun i : Fin (k+1) => ((Fin.cons a γ : Fin (k+1) → τ) i,
        (Fin.cons u x : Fin (k+1) → ℝ) i)) =
      (Fin.cons (a,u) (fun i => (γ i,x i)) : Fin (k+1) → τ × ℝ) := by
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  simp_rw [timeMarkedDeterminant, hpair]
  simpa only [markCount, markedTimeMultiplicity] using h.2

@[simp] theorem markCount_cons {τ : Type*} [DecidableEq τ] {k : ℕ}
    (γ : Fin k → τ) (a b : τ) :
    markCount (Fin.cons a γ) b = markCount γ b + if a = b then 1 else 0 := by
  classical
  have h1 : markCount (Fin.cons a γ) b =
      ∑ i : Fin (k+1), if (Fin.cons a γ : Fin (k+1) → τ) i = b then 1 else 0 :=
    by simp [markCount]
  have h2 : (∑ i : Fin k, if γ i = b then 1 else 0) = markCount γ b :=
    Finset.sum_boole _ _
  rw [h1, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, h2]
  omega

/-- Factorial potential whose ratios are the exact deletion coefficients. -/
def variableMarkDeficitFactorial {τ : Type*} [Fintype τ] [DecidableEq τ] {k : ℕ}
    (capacity : τ → ℕ) (γ : Fin k → τ) : ℝ :=
  ∏ a, ((capacity a - markCount γ a).factorial : ℝ)

theorem variableMarkDeficitFactorial_pos {τ : Type*} [Fintype τ] [DecidableEq τ]
    {k : ℕ} (capacity : τ → ℕ) (γ : Fin k → τ) : 0 < variableMarkDeficitFactorial capacity γ := by
  apply Finset.prod_pos
  intro a _
  exact_mod_cast Nat.factorial_pos _

theorem variableMarkDeficitFactorial_cons {τ : Type*} [Fintype τ] [DecidableEq τ]
    {k : ℕ} {capacity : τ → ℕ} (γ : Fin k → τ) (a : τ)
    (hle : markCount (Fin.cons a γ) a ≤ capacity a) :
    variableMarkDeficitFactorial capacity γ =
      ((capacity a : ℝ) - (markCount γ a : ℝ)) * variableMarkDeficitFactorial capacity (Fin.cons a γ) := by
  classical
  let f : τ → ℝ := fun b => ((capacity b - markCount γ b).factorial : ℝ)
  let g : τ → ℝ := fun b => ((capacity b - markCount (Fin.cons a γ) b).factorial : ℝ)
  have hlt : markCount γ a < capacity a := by simpa using hle
  have hf : f a = ((capacity a : ℝ) - (markCount γ a : ℝ)) * g a := by
    have he : capacity a - markCount γ a = (capacity a - (markCount γ a + 1)) + 1 := by omega
    simp only [f, g, markCount_cons, ite_true]
    rw [he, Nat.factorial_succ, Nat.cast_mul]
    have hc : ((capacity a - (markCount γ a + 1) + 1 : ℕ) : ℝ) =
        (capacity a : ℝ) - (markCount γ a : ℝ) := by
      rw [← he, Nat.cast_sub (Nat.le_of_lt hlt)]
    rw [hc]
  have hfg : ∏ b ∈ Finset.univ.erase a, f b = ∏ b ∈ Finset.univ.erase a, g b := by
    apply Finset.prod_congr rfl
    intro b hb
    have hab : a ≠ b := (Finset.mem_erase.mp hb).1.symm
    simp [f, g, markCount_cons, hab]
  change (∏ b, f b) = ((capacity a : ℝ) - (markCount γ a : ℝ)) * ∏ b, g b
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ a), hf, hfg]
  ring

/-- Terminal marginals with the complete factorial ratio.  No integrability
or sign hypotheses on lower determinants are inserted. -/
theorem map_variableTimeMarkedDensity_deleteCoordinates {τ : Type*} [Fintype τ] [DecidableEq τ]
    {capacity : τ → ℕ} (μ : Measure ℝ) [SigmaFinite μ] (K : τ → ℝ → τ → ℝ → ℝ)
    (hrec : VariableMarkedScalarRecursion μ K capacity) (k m : ℕ) (Γ : Fin (k+m) → τ) (c : ℝ)
    (hcount : ∀ a, markCount Γ a ≤ capacity a)
    (hi : Integrable (fun x => c * timeMarkedDeterminant K Γ x)
      (Measure.pi (fun _ : Fin (k+m) => μ)))
    (hn : ∀ᵐ x ∂Measure.pi (fun _ : Fin (k+m) => μ),
      0 ≤ c * timeMarkedDeterminant K Γ x) :
    let γ := Γ ∘ retainedSlot k m
    let d := c * variableMarkDeficitFactorial capacity γ / variableMarkDeficitFactorial capacity Γ
    ((Measure.pi (fun _ : Fin (k+m) => μ)).withDensity
      (fun x => ENNReal.ofReal (c * timeMarkedDeterminant K Γ x))).map (deleteCoordinates k m) =
      (Measure.pi (fun _ : Fin k => μ)).withDensity
        (fun x => ENNReal.ofReal (d * timeMarkedDeterminant K γ x)) ∧
    Integrable (fun x => d * timeMarkedDeterminant K γ x)
      (Measure.pi (fun _ : Fin k => μ)) ∧
    (∀ᵐ x ∂Measure.pi (fun _ : Fin k => μ), 0 ≤ d * timeMarkedDeterminant K γ x) := by
  classical
  dsimp only
  induction m generalizing c with
  | zero =>
    have he : Γ ∘ retainedSlot k 0 = Γ := rfl
    simp only [he, mul_div_assoc, div_self (ne_of_gt (variableMarkDeficitFactorial_pos capacity Γ)), mul_one]
    exact ⟨by simp [deleteCoordinates], hi, hn⟩
  | succ m ih =>
    let Δ := Fin.tail Γ
    let a := Γ 0
    let c' := c * ((capacity a : ℝ) - (markCount Δ a : ℝ))
    have hΓ : Fin.cons a Δ = Γ := Fin.cons_self_tail Γ
    have hcΔ (b : τ) : markCount Δ b ≤ capacity b := by
      have hh := hcount b
      rw [← hΓ, markCount_cons] at hh
      omega
    have hs := map_variableTimeMarkedDensity_tail μ K hrec Δ a c (hΓ ▸ hi) (hΓ ▸ hn)
    change _ ∧ Integrable (fun x => c' * timeMarkedDeterminant K Δ x) _ ∧ _ at hs
    have ih' := ih Δ c' hcΔ hs.2.1 hs.2.2
    have hpot : variableMarkDeficitFactorial capacity Δ =
        ((capacity a : ℝ) - (markCount Δ a : ℝ)) * variableMarkDeficitFactorial capacity Γ := by
      rw [← hΓ]
      exact variableMarkDeficitFactorial_cons Δ a (by simpa only [hΓ] using hcount a)
    have hterminal : Δ ∘ retainedSlot k m = Γ ∘ retainedSlot k (m+1) := rfl
    have hd : c' * variableMarkDeficitFactorial capacity (Δ ∘ retainedSlot k m) /
        variableMarkDeficitFactorial capacity Δ =
        c * variableMarkDeficitFactorial capacity (Γ ∘ retainedSlot k (m+1)) /
          variableMarkDeficitFactorial capacity Γ := by
      rw [hterminal]
      have hpΔ := ne_of_gt (variableMarkDeficitFactorial_pos capacity Δ)
      have hpΓ := ne_of_gt (variableMarkDeficitFactorial_pos capacity Γ)
      apply (div_eq_div_iff hpΔ hpΓ).mpr
      dsimp [c']
      rw [hpot]
      ring
    rw [hd, hterminal] at ih'
    refine ⟨?_, ih'.2⟩
    change Measure.map (deleteCoordinates k m ∘
      (Fin.tail : (Fin ((k+m)+1) → ℝ) → (Fin (k+m) → ℝ))) _ = _
    rw [← Measure.map_map (measurable_deleteCoordinates k m)
      (measurable_pi_iff.mpr (fun i => measurable_pi_apply i.succ))]
    have hs1 := hs.1
    rw [hΓ] at hs1
    exact (congrArg (Measure.map (deleteCoordinates k m)) hs1).trans ih'.1

/-- Simultaneous relabelling of marks and spatial coordinates preserves the determinant. -/
theorem timeMarkedDeterminant_comp_perm {τ : Type*} {k : ℕ}
    (K : τ → ℝ → τ → ℝ → ℝ) (Γ : Fin k → τ) (x : Fin k → ℝ)
    (σ : Equiv.Perm (Fin k)) :
    timeMarkedDeterminant K (Γ ∘ σ) (x ∘ σ) = timeMarkedDeterminant K Γ x :=
  Matrix.det_submatrix_equiv_self σ
    (Matrix.of fun i j => K (Γ i) (x i) (Γ j) (x j))

theorem timeMarkedDeterminant_permutedCoordinates {τ : Type*} {k : ℕ}
    (K : τ → ℝ → τ → ℝ → ℝ) (Γ : Fin k → τ) (x : Fin k → ℝ)
    (σ : Equiv.Perm (Fin k)) :
    timeMarkedDeterminant K Γ (x ∘ σ.symm) = timeMarkedDeterminant K (Γ ∘ σ) x := by
  have h := timeMarkedDeterminant_comp_perm K Γ (x ∘ σ.symm) σ
  simpa only [Function.comp_def, Equiv.symm_apply_apply] using h.symm

@[simp] theorem markCount_comp_perm {τ : Type*} [DecidableEq τ] {k : ℕ}
    (Γ : Fin k → τ) (σ : Equiv.Perm (Fin k)) (a : τ) :
    markCount (Γ ∘ σ) a = markCount Γ a := by
  classical
  calc
    markCount (Γ ∘ σ) a = ∑ i, if Γ (σ i) = a then 1 else 0 := by simp [markCount]
    _ = ∑ i, if Γ i = a then 1 else 0 :=
      Equiv.sum_comp σ (fun i => if Γ i = a then (1 : ℕ) else 0)
    _ = markCount Γ a := by simp [markCount]

@[simp] theorem variableMarkDeficitFactorial_comp_perm {τ : Type*} [Fintype τ] [DecidableEq τ]
    {k : ℕ} (capacity : τ → ℕ) (Γ : Fin k → τ) (σ : Equiv.Perm (Fin k)) :
    variableMarkDeficitFactorial capacity (Γ ∘ σ) = variableMarkDeficitFactorial capacity Γ := by
  simp [variableMarkDeficitFactorial]

/-- Every retained-slot injection has the same marked marginal formula.
Only the retained marks enter the coefficient and determinant. -/
theorem map_variableTimeMarkedDensity_slot {τ : Type*} [Fintype τ] [DecidableEq τ]
    {k m : ℕ} {capacity : τ → ℕ} (μ : Measure ℝ) [SigmaFinite μ] (K : τ → ℝ → τ → ℝ → ℝ)
    (hrec : VariableMarkedScalarRecursion μ K capacity) (Γ : Fin (k+m) → τ) (γ : Fin k → τ)
    (slot : Fin k ↪ Fin (k+m)) (hmarks : ∀ i, Γ (slot i) = γ i) (c : ℝ)
    (hcount : ∀ a, markCount Γ a ≤ capacity a)
    (hi : Integrable (fun x => c * timeMarkedDeterminant K Γ x)
      (Measure.pi (fun _ : Fin (k+m) => μ)))
    (hn : ∀ᵐ x ∂Measure.pi (fun _ : Fin (k+m) => μ),
      0 ≤ c * timeMarkedDeterminant K Γ x) :
    let d := c * variableMarkDeficitFactorial capacity γ / variableMarkDeficitFactorial capacity Γ
    ((Measure.pi (fun _ : Fin (k+m) => μ)).withDensity
      (fun x => ENNReal.ofReal (c * timeMarkedDeterminant K Γ x))).map (fun x => x ∘ slot) =
      (Measure.pi (fun _ : Fin k => μ)).withDensity
        (fun x => ENNReal.ofReal (d * timeMarkedDeterminant K γ x)) ∧
    Integrable (fun x => d * timeMarkedDeterminant K γ x)
      (Measure.pi (fun _ : Fin k => μ)) ∧
    (∀ᵐ x ∂Measure.pi (fun _ : Fin k => μ), 0 ≤ d * timeMarkedDeterminant K γ x) := by
  classical
  dsimp only
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair (retainedSlot k m) slot
    (retainedSlot k m).injective slot.injective
  let e := InterlacingDiffusions.coordinatePerm σ
  have he := InterlacingDiffusions.measurePreserving_coordinatePerm μ σ
  have hcoord (x : Fin (k+m) → ℝ) :
      timeMarkedDeterminant K Γ (e.symm x) = timeMarkedDeterminant K (Γ ∘ σ) x :=
    timeMarkedDeterminant_permutedCoordinates K Γ x σ
  have hip := he.symm.integrable_comp_emb e.symm.measurableEmbedding |>.mpr hi
  change Integrable (fun x => c * timeMarkedDeterminant K Γ (e.symm x)) _ at hip
  simp_rw [hcoord] at hip
  have hnp : ∀ᵐ x ∂Measure.pi (fun _ : Fin (k+m) => μ),
      0 ≤ c * timeMarkedDeterminant K (Γ ∘ σ) x := by
    have hh := he.symm.quasiMeasurePreserving.ae hn
    change ∀ᵐ x ∂Measure.pi (fun _ : Fin (k+m) => μ),
      0 ≤ c * timeMarkedDeterminant K Γ (e.symm x) at hh
    simpa only [hcoord] using hh
  have hperm : ((Measure.pi (fun _ : Fin (k+m) => μ)).withDensity
      (fun x => ENNReal.ofReal (c * timeMarkedDeterminant K Γ x))).map e =
      (Measure.pi (fun _ : Fin (k+m) => μ)).withDensity
        (fun x => ENNReal.ofReal (c * timeMarkedDeterminant K (Γ ∘ σ) x)) := by
    rw [map_withDensity_measurableEquiv_ae e he _ hi.aestronglyMeasurable.aemeasurable.ennreal_ofReal]
    simp_rw [hcoord]
  have hterminal : (Γ ∘ σ) ∘ retainedSlot k m = γ := by
    funext i
    change Γ (σ (retainedSlot k m i)) = γ i
    rw [hσ i]
    exact hmarks i
  have hm := map_variableTimeMarkedDensity_deleteCoordinates μ K hrec k m (Γ ∘ σ) c
    (fun a => by simpa only [markCount_comp_perm] using hcount a) hip hnp
  dsimp only at hm
  rw [hterminal, variableMarkDeficitFactorial_comp_perm] at hm
  refine ⟨?_, hm.2⟩
  have hselection : (fun x : Fin (k+m) → ℝ => x ∘ slot) =
      deleteCoordinates k m ∘ e := by
    funext x i
    simp only [Function.comp_apply, deleteCoordinates_apply, e,
      InterlacingDiffusions.coordinatePerm]
    exact congrArg x (hσ i).symm
  rw [hselection, ← Measure.map_map (measurable_deleteCoordinates k m) e.measurable, hperm]
  exact hm.1

/-- The multiplicity also agrees with the cardinality of its literal mark fibre. -/
theorem markCount_eq_card_subtype {τ : Type*} [DecidableEq τ] {k : ℕ}
    (γ : Fin k → τ) (a : τ) : markCount γ a = Fintype.card {i : Fin k // γ i = a} := by
  simp [markCount, Fintype.card_subtype]

/-- The arbitrary-grid-size form of the retained-slot marginal. -/
theorem map_variableTimeMarkedDensity_embedding {τ : Type*} [Fintype τ] [DecidableEq τ]
    {k N : ℕ} {capacity : τ → ℕ} (μ : Measure ℝ) [SigmaFinite μ] (K : τ → ℝ → τ → ℝ → ℝ)
    (hrec : VariableMarkedScalarRecursion μ K capacity) (Γ : Fin N → τ) (γ : Fin k → τ)
    (slot : Fin k ↪ Fin N) (hmarks : ∀ i, Γ (slot i) = γ i) (c : ℝ)
    (hcount : ∀ a, markCount Γ a ≤ capacity a)
    (hi : Integrable (fun x => c * timeMarkedDeterminant K Γ x)
      (Measure.pi (fun _ : Fin N => μ)))
    (hn : ∀ᵐ x ∂Measure.pi (fun _ : Fin N => μ),
      0 ≤ c * timeMarkedDeterminant K Γ x) :
    let d := c * variableMarkDeficitFactorial capacity γ / variableMarkDeficitFactorial capacity Γ
    ((Measure.pi (fun _ : Fin N => μ)).withDensity
      (fun x => ENNReal.ofReal (c * timeMarkedDeterminant K Γ x))).map (fun x => x ∘ slot) =
      (Measure.pi (fun _ : Fin k => μ)).withDensity
        (fun x => ENNReal.ofReal (d * timeMarkedDeterminant K γ x)) ∧
    Integrable (fun x => d * timeMarkedDeterminant K γ x)
      (Measure.pi (fun _ : Fin k => μ)) ∧
    (∀ᵐ x ∂Measure.pi (fun _ : Fin k => μ), 0 ≤ d * timeMarkedDeterminant K γ x) := by
  have hle : k ≤ N := by simpa using Fintype.card_le_of_injective slot slot.injective
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hle
  exact map_variableTimeMarkedDensity_slot μ K hrec Γ γ slot hmarks c hcount hi hn

/-- With every full mark fibre at its capacity, the denominator potential is one. -/
theorem map_variableTimeMarkedDensity_full_embedding {τ : Type*} [Fintype τ] [DecidableEq τ]
    {k N : ℕ} {capacity : τ → ℕ} (μ : Measure ℝ) [SigmaFinite μ] (K : τ → ℝ → τ → ℝ → ℝ)
    (hrec : VariableMarkedScalarRecursion μ K capacity) (Γ : Fin N → τ) (γ : Fin k → τ)
    (slot : Fin k ↪ Fin N) (hmarks : ∀ i, Γ (slot i) = γ i) (c : ℝ)
    (hcount : ∀ a, markCount Γ a = capacity a)
    (hi : Integrable (fun x => c * timeMarkedDeterminant K Γ x)
      (Measure.pi (fun _ : Fin N => μ)))
    (hn : ∀ᵐ x ∂Measure.pi (fun _ : Fin N => μ),
      0 ≤ c * timeMarkedDeterminant K Γ x) :
    ((Measure.pi (fun _ : Fin N => μ)).withDensity
      (fun x => ENNReal.ofReal (c * timeMarkedDeterminant K Γ x))).map (fun x => x ∘ slot) =
      (Measure.pi (fun _ : Fin k => μ)).withDensity
        (fun x => ENNReal.ofReal (c * variableMarkDeficitFactorial capacity γ * timeMarkedDeterminant K γ x)) ∧
    Integrable (fun x => c * variableMarkDeficitFactorial capacity γ * timeMarkedDeterminant K γ x)
      (Measure.pi (fun _ : Fin k => μ)) ∧
    (∀ᵐ x ∂Measure.pi (fun _ : Fin k => μ),
      0 ≤ c * variableMarkDeficitFactorial capacity γ * timeMarkedDeterminant K γ x) := by
  have hpot : variableMarkDeficitFactorial capacity Γ = 1 := by simp [variableMarkDeficitFactorial, hcount]
  simpa only [hpot, div_one] using
    map_variableTimeMarkedDensity_embedding μ K hrec Γ γ slot hmarks c (fun a => (hcount a).le) hi hn


/-- Constant-capacity scalar recursion. -/
abbrev MarkedScalarRecursion {τ : Type*} [DecidableEq τ] (μ : Measure ℝ)
    (K : τ → ℝ → τ → ℝ → ℝ) (n : ℕ) : Prop :=
  VariableMarkedScalarRecursion μ K (fun _ => n)

/-- Constant-capacity factorial potential. -/
def markDeficitFactorial {τ : Type*} [Fintype τ] [DecidableEq τ] {k : ℕ}
    (n : ℕ) (γ : Fin k → τ) : ℝ := ∏ a, ((n - markCount γ a).factorial : ℝ)


/-- Equal-width specialization of the variable-capacity result. -/
theorem map_timeMarkedDensity_tail {τ : Type*} [DecidableEq τ] {k n : ℕ}
    (μ : Measure ℝ) [SigmaFinite μ] (K : τ → ℝ → τ → ℝ → ℝ)
    (hrec : MarkedScalarRecursion μ K n) (γ : Fin k → τ) (a : τ) (c : ℝ)
    (hi : Integrable (fun x => c * timeMarkedDeterminant K (Fin.cons a γ) x)
      (Measure.pi (fun _ : Fin (k+1) => μ)))
    (hn : ∀ᵐ x ∂Measure.pi (fun _ : Fin (k+1) => μ),
      0 ≤ c * timeMarkedDeterminant K (Fin.cons a γ) x) :
    let d := c * ((n : ℝ) - (markCount γ a : ℝ))
    ((Measure.pi (fun _ : Fin (k+1) => μ)).withDensity
      (fun x => ENNReal.ofReal (c * timeMarkedDeterminant K (Fin.cons a γ) x))).map Fin.tail =
      (Measure.pi (fun _ : Fin k => μ)).withDensity
        (fun x => ENNReal.ofReal (d * timeMarkedDeterminant K γ x)) ∧
    Integrable (fun x => d * timeMarkedDeterminant K γ x)
      (Measure.pi (fun _ : Fin k => μ)) ∧
    (∀ᵐ x ∂Measure.pi (fun _ : Fin k => μ), 0 ≤ d * timeMarkedDeterminant K γ x) := by
  exact map_variableTimeMarkedDensity_tail μ K hrec γ a c hi hn

/-- Equal-width specialization of the variable-capacity result. -/
theorem markedScalarRecursion_of_product_on {τ : Type*} [LinearOrder τ] {n : ℕ}
    (μ : Measure ℝ) [SigmaFinite μ] (K : τ → ℝ → τ → ℝ → ℝ)
    (I : Set ℝ) (hμ : ∀ᵐ u ∂μ, u ∈ I)
    (hd : ∀ a, Integrable (fun u => K a u a u) μ ∧ (∫ u, K a u a u ∂μ) = (n : ℝ))
    (hp : ∀ s u, u ∈ I → ∀ t v, v ∈ I → ∀ a,
      Integrable (fun y => K s u a y * K a y t v) μ ∧
      (∫ y, K s u a y * K a y t v ∂μ) =
        (1 - (if s < a then 1 else 0) - (if a < t then 1 else 0)) * K s u t v) :
    MarkedScalarRecursion μ K n := by
  exact variableMarkedScalarRecursion_of_product_on μ K I hμ hd hp

/-- Equal-width specialization of the variable-capacity result. -/
theorem markDeficitFactorial_pos {τ : Type*} [Fintype τ] [DecidableEq τ]
    {k : ℕ} (n : ℕ) (γ : Fin k → τ) : 0 < markDeficitFactorial n γ := by
  exact variableMarkDeficitFactorial_pos (fun _ => n) γ

/-- Equal-width specialization of the variable-capacity result. -/
theorem markDeficitFactorial_cons {τ : Type*} [Fintype τ] [DecidableEq τ]
    {k n : ℕ} (γ : Fin k → τ) (a : τ)
    (hle : markCount (Fin.cons a γ) a ≤ n) :
    markDeficitFactorial n γ =
      ((n : ℝ) - (markCount γ a : ℝ)) * markDeficitFactorial n (Fin.cons a γ) := by
  exact variableMarkDeficitFactorial_cons (capacity := fun _ => n) γ a hle

/-- Equal-width specialization of the variable-capacity result. -/
theorem map_timeMarkedDensity_deleteCoordinates {τ : Type*} [Fintype τ] [DecidableEq τ]
    {n : ℕ} (μ : Measure ℝ) [SigmaFinite μ] (K : τ → ℝ → τ → ℝ → ℝ)
    (hrec : MarkedScalarRecursion μ K n) (k m : ℕ) (Γ : Fin (k+m) → τ) (c : ℝ)
    (hcount : ∀ a, markCount Γ a ≤ n)
    (hi : Integrable (fun x => c * timeMarkedDeterminant K Γ x)
      (Measure.pi (fun _ : Fin (k+m) => μ)))
    (hn : ∀ᵐ x ∂Measure.pi (fun _ : Fin (k+m) => μ),
      0 ≤ c * timeMarkedDeterminant K Γ x) :
    let γ := Γ ∘ retainedSlot k m
    let d := c * markDeficitFactorial n γ / markDeficitFactorial n Γ
    ((Measure.pi (fun _ : Fin (k+m) => μ)).withDensity
      (fun x => ENNReal.ofReal (c * timeMarkedDeterminant K Γ x))).map (deleteCoordinates k m) =
      (Measure.pi (fun _ : Fin k => μ)).withDensity
        (fun x => ENNReal.ofReal (d * timeMarkedDeterminant K γ x)) ∧
    Integrable (fun x => d * timeMarkedDeterminant K γ x)
      (Measure.pi (fun _ : Fin k => μ)) ∧
    (∀ᵐ x ∂Measure.pi (fun _ : Fin k => μ), 0 ≤ d * timeMarkedDeterminant K γ x) := by
  exact map_variableTimeMarkedDensity_deleteCoordinates μ K hrec k m Γ c hcount hi hn

/-- Equal-width specialization of the variable-capacity result. -/
@[simp] theorem markDeficitFactorial_comp_perm {τ : Type*} [Fintype τ] [DecidableEq τ]
    {k : ℕ} (n : ℕ) (Γ : Fin k → τ) (σ : Equiv.Perm (Fin k)) :
    markDeficitFactorial n (Γ ∘ σ) = markDeficitFactorial n Γ := by
  exact variableMarkDeficitFactorial_comp_perm (fun _ => n) Γ σ

/-- Equal-width specialization of the variable-capacity result. -/
theorem map_timeMarkedDensity_slot {τ : Type*} [Fintype τ] [DecidableEq τ]
    {n k m : ℕ} (μ : Measure ℝ) [SigmaFinite μ] (K : τ → ℝ → τ → ℝ → ℝ)
    (hrec : MarkedScalarRecursion μ K n) (Γ : Fin (k+m) → τ) (γ : Fin k → τ)
    (slot : Fin k ↪ Fin (k+m)) (hmarks : ∀ i, Γ (slot i) = γ i) (c : ℝ)
    (hcount : ∀ a, markCount Γ a ≤ n)
    (hi : Integrable (fun x => c * timeMarkedDeterminant K Γ x)
      (Measure.pi (fun _ : Fin (k+m) => μ)))
    (hn : ∀ᵐ x ∂Measure.pi (fun _ : Fin (k+m) => μ),
      0 ≤ c * timeMarkedDeterminant K Γ x) :
    let d := c * markDeficitFactorial n γ / markDeficitFactorial n Γ
    ((Measure.pi (fun _ : Fin (k+m) => μ)).withDensity
      (fun x => ENNReal.ofReal (c * timeMarkedDeterminant K Γ x))).map (fun x => x ∘ slot) =
      (Measure.pi (fun _ : Fin k => μ)).withDensity
        (fun x => ENNReal.ofReal (d * timeMarkedDeterminant K γ x)) ∧
    Integrable (fun x => d * timeMarkedDeterminant K γ x)
      (Measure.pi (fun _ : Fin k => μ)) ∧
    (∀ᵐ x ∂Measure.pi (fun _ : Fin k => μ), 0 ≤ d * timeMarkedDeterminant K γ x) := by
  exact map_variableTimeMarkedDensity_slot μ K hrec Γ γ slot hmarks c hcount hi hn

/-- Equal-width specialization of the variable-capacity result. -/
theorem map_timeMarkedDensity_embedding {τ : Type*} [Fintype τ] [DecidableEq τ]
    {n k N : ℕ} (μ : Measure ℝ) [SigmaFinite μ] (K : τ → ℝ → τ → ℝ → ℝ)
    (hrec : MarkedScalarRecursion μ K n) (Γ : Fin N → τ) (γ : Fin k → τ)
    (slot : Fin k ↪ Fin N) (hmarks : ∀ i, Γ (slot i) = γ i) (c : ℝ)
    (hcount : ∀ a, markCount Γ a ≤ n)
    (hi : Integrable (fun x => c * timeMarkedDeterminant K Γ x)
      (Measure.pi (fun _ : Fin N => μ)))
    (hn : ∀ᵐ x ∂Measure.pi (fun _ : Fin N => μ),
      0 ≤ c * timeMarkedDeterminant K Γ x) :
    let d := c * markDeficitFactorial n γ / markDeficitFactorial n Γ
    ((Measure.pi (fun _ : Fin N => μ)).withDensity
      (fun x => ENNReal.ofReal (c * timeMarkedDeterminant K Γ x))).map (fun x => x ∘ slot) =
      (Measure.pi (fun _ : Fin k => μ)).withDensity
        (fun x => ENNReal.ofReal (d * timeMarkedDeterminant K γ x)) ∧
    Integrable (fun x => d * timeMarkedDeterminant K γ x)
      (Measure.pi (fun _ : Fin k => μ)) ∧
    (∀ᵐ x ∂Measure.pi (fun _ : Fin k => μ), 0 ≤ d * timeMarkedDeterminant K γ x) := by
  exact map_variableTimeMarkedDensity_embedding μ K hrec Γ γ slot hmarks c hcount hi hn

/-- Equal-width specialization of the variable-capacity result. -/
theorem map_timeMarkedDensity_full_embedding {τ : Type*} [Fintype τ] [DecidableEq τ]
    {n k N : ℕ} (μ : Measure ℝ) [SigmaFinite μ] (K : τ → ℝ → τ → ℝ → ℝ)
    (hrec : MarkedScalarRecursion μ K n) (Γ : Fin N → τ) (γ : Fin k → τ)
    (slot : Fin k ↪ Fin N) (hmarks : ∀ i, Γ (slot i) = γ i) (c : ℝ)
    (hcount : ∀ a, markCount Γ a = n)
    (hi : Integrable (fun x => c * timeMarkedDeterminant K Γ x)
      (Measure.pi (fun _ : Fin N => μ)))
    (hn : ∀ᵐ x ∂Measure.pi (fun _ : Fin N => μ),
      0 ≤ c * timeMarkedDeterminant K Γ x) :
    ((Measure.pi (fun _ : Fin N => μ)).withDensity
      (fun x => ENNReal.ofReal (c * timeMarkedDeterminant K Γ x))).map (fun x => x ∘ slot) =
      (Measure.pi (fun _ : Fin k => μ)).withDensity
        (fun x => ENNReal.ofReal (c * markDeficitFactorial n γ * timeMarkedDeterminant K γ x)) ∧
    Integrable (fun x => c * markDeficitFactorial n γ * timeMarkedDeterminant K γ x)
      (Measure.pi (fun _ : Fin k => μ)) ∧
    (∀ᵐ x ∂Measure.pi (fun _ : Fin k => μ),
      0 ≤ c * markDeficitFactorial n γ * timeMarkedDeterminant K γ x) := by
  exact map_variableTimeMarkedDensity_full_embedding μ K hrec Γ γ slot hmarks c hcount hi hn

/-- The scalar-recursion proposition does not depend on the equality decision procedure. -/
theorem markedScalarRecursion_decidableEq_irrel {τ : Type*}
    (d₁ d₂ : DecidableEq τ) (μ : Measure ℝ) (K : τ → ℝ → τ → ℝ → ℝ) (n : ℕ) :
    @MarkedScalarRecursion τ d₁ μ K n = @MarkedScalarRecursion τ d₂ μ K n := by
  cases Subsingleton.elim d₁ d₂
  rfl

/-- The variable-capacity recursion is independent of equality-decision instances. -/
theorem variableMarkedScalarRecursion_decidableEq_irrel {τ : Type*}
    (d₁ d₂ : DecidableEq τ) (μ : Measure ℝ) (K : τ → ℝ → τ → ℝ → ℝ)
    (capacity : τ → ℕ) :
    @VariableMarkedScalarRecursion τ d₁ μ K capacity =
      @VariableMarkedScalarRecursion τ d₂ μ K capacity := by
  cases Subsingleton.elim d₁ d₂
  rfl

end MatrixBMDrift.AppendixB
