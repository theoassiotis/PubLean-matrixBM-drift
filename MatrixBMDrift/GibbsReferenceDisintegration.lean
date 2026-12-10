module

public import MatrixBMDrift.GibbsFactorization
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Product-reference disintegration for half-arrays

The row-index split and measurable append map are deterministic infrastructure
for the Gibbs normalization induction.
-/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace MatrixBMDrift
noncomputable section

abbrev GibbsLowerIndex (n : ℕ) := {k : Level (n + 1) // k.val < 2 * n - 1}
abbrev GibbsUpperIndex (n : ℕ) := {k : Level (n + 1) // ¬k.val < 2 * n - 1}

def gibbsLowerIndexEquiv (n : ℕ) : Level n ≃ GibbsLowerIndex n where
  toFun k := ⟨⟨k.val, by have := k.isLt; omega⟩, k.isLt⟩
  invFun k := ⟨k.val.val, k.property⟩
  left_inv _ := rfl
  right_inv k := by apply Subtype.ext; rfl

def gibbsUpperIndexMap {n : ℕ} (hn : 0 < n) (i : Fin 2) : GibbsUpperIndex n :=
  if i = 0 then ⟨⟨2 * n - 1, by omega⟩, by change ¬2 * n - 1 < 2 * n - 1; omega⟩
  else ⟨⟨2 * n, by omega⟩, by change ¬2 * n < 2 * n - 1; omega⟩

def gibbsUpperIndexEquiv {n : ℕ} (hn : 0 < n) : Fin 2 ≃ GibbsUpperIndex n :=
  Equiv.ofBijective (gibbsUpperIndexMap hn) (by
    constructor
    · intro i j hij
      fin_cases i <;> fin_cases j
      all_goals
        first
        | rfl
        | have hv := congrArg (fun k : GibbsUpperIndex n => k.val.val) hij
          simp [gibbsUpperIndexMap] at hv
          omega
    · intro k
      by_cases hk : k.val.val = 2 * n - 1
      · refine ⟨0, ?_⟩
        apply Subtype.ext
        apply Fin.ext
        simpa only [gibbsUpperIndexMap, ↓reduceIte] using hk.symm
      · refine ⟨1, ?_⟩
        apply Subtype.ext
        apply Fin.ext
        have hlow := k.property
        have hhigh := k.val.isLt
        simp only [gibbsUpperIndexMap, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
        omega)

@[simp]
theorem gibbsUpperIndexEquiv_zero {n : ℕ} (hn : 0 < n) :
    (gibbsUpperIndexEquiv hn 0).val.val = 2 * n - 1 := by
  simp [gibbsUpperIndexEquiv, gibbsUpperIndexMap]

@[simp]
theorem gibbsUpperIndexEquiv_one {n : ℕ} (hn : 0 < n) :
    (gibbsUpperIndexEquiv hn 1).val.val = 2 * n := by
  simp [gibbsUpperIndexEquiv, gibbsUpperIndexMap]

def rowCastEquiv {m n : ℕ} (h : m = n) : Row m ≃ᵐ Row n :=
  MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) (finCongr h)

theorem measurePreserving_rowCastEquiv {m n : ℕ} (h : m = n) :
    MeasurePreserving (rowCastEquiv h) volume volume :=
  volume_measurePreserving_piCongrLeft (fun _ : Fin n => ℝ) (finCongr h)



def gibbsLowerRowsEquiv (n : ℕ) :
    ((k : GibbsLowerIndex n) → Row (rowWidth k.val)) ≃ᵐ HalfArray n :=
  (MeasurableEquiv.piCongrLeft (fun k : GibbsLowerIndex n => Row (rowWidth k.val))
    (gibbsLowerIndexEquiv n)).symm

/-- The two top rows, with their actual dimensions, separated measurably. -/
def gibbsUpperRowsEquiv {n : ℕ} (hn : 0 < n) :
    ((k : GibbsUpperIndex n) → Row (rowWidth k.val)) ≃ᵐ Row n × Row (n + 1) :=
  (MeasurableEquiv.piCongrLeft (fun k : GibbsUpperIndex n => Row (rowWidth k.val))
    (gibbsUpperIndexEquiv hn)).symm |>.trans
    ((MeasurableEquiv.piFinTwo (fun i : Fin 2 =>
      Row (rowWidth (gibbsUpperIndexEquiv hn i).val))).trans
        ((rowCastEquiv (show rowWidth (gibbsUpperIndexEquiv hn 0).val = n by
          simp only [rowWidth, gibbsUpperIndexEquiv_zero]; omega)).prodCongr
         (rowCastEquiv (show rowWidth (gibbsUpperIndexEquiv hn 1).val = n + 1 by
          simp only [rowWidth, gibbsUpperIndexEquiv_one]; omega))))

/-- Joint extraction of the lower half-array and its two new upper rows. -/
def gibbsArrayEquiv {n : ℕ} (hn : 0 < n) :
    HalfArray (n + 1) ≃ᵐ HalfArray n × (Row n × Row (n + 1)) :=
  (MeasurableEquiv.piEquivPiSubtypeProd
    (fun k : Level (n + 1) => Row (rowWidth k))
    (fun k => k.val < 2 * n - 1)).trans
      ((gibbsLowerRowsEquiv n).prodCongr (gibbsUpperRowsEquiv hn))

/-- Append two upper rows using the inverse of the exact measurable
row-product split. -/
def appendHalfArray {n : ℕ} (hn : 0 < n) (x : HalfArray n)
    (y : Row n) (z : Row (n + 1)) : HalfArray (n + 1) :=
  (gibbsArrayEquiv hn).symm (x, y, z)

theorem gibbsArrayEquiv_append {n : ℕ} (hn : 0 < n) (x : HalfArray n)
    (y : Row n) (z : Row (n + 1)) :
    gibbsArrayEquiv hn (appendHalfArray hn x y z) = (x, y, z) :=
  (gibbsArrayEquiv hn).apply_symm_apply _

theorem append_gibbsArrayEquiv {n : ℕ} (hn : 0 < n) (x : HalfArray (n + 1)) :
    appendHalfArray hn (gibbsArrayEquiv hn x).1 (gibbsArrayEquiv hn x).2.1
      (gibbsArrayEquiv hn x).2.2 = x :=
  (gibbsArrayEquiv hn).symm_apply_apply _


/-- Splitting any sigma-finite row-product measure into the exact lower and
upper row blocks. -/
theorem gibbsArrayEquiv_map_pi {n : ℕ} (hn : 0 < n)
    (μ : (k : Level (n + 1)) → Measure (Row (rowWidth k)))
    [∀ k, SigmaFinite (μ k)] :
    (Measure.pi μ).map (gibbsArrayEquiv hn) =
      ((Measure.pi (fun k : GibbsLowerIndex n => μ k.val)).map (gibbsLowerRowsEquiv n)).prod
        ((Measure.pi (fun k : GibbsUpperIndex n => μ k.val)).map (gibbsUpperRowsEquiv hn)) := by
  have hsplit := measurePreserving_piEquivPiSubtypeProd μ (fun k => k.val < 2 * n - 1)
  rw [gibbsArrayEquiv, MeasurableEquiv.coe_trans,
    ← Measure.map_map ((gibbsLowerRowsEquiv n).prodCongr (gibbsUpperRowsEquiv hn)).measurable
      (MeasurableEquiv.piEquivPiSubtypeProd
        (fun k : Level (n + 1) => Row (rowWidth k)) (fun k => k.val < 2 * n - 1)).measurable,
    hsplit.map_eq]
  exact (Measure.map_prod_map _ _ (gibbsLowerRowsEquiv n).measurable
    (gibbsUpperRowsEquiv hn).measurable).symm

theorem measurePreserving_gibbsLowerRowsEquiv (n : ℕ) :
    MeasurePreserving (gibbsLowerRowsEquiv n) volume volume := by
  exact MeasurePreserving.symm _
    (volume_measurePreserving_piCongrLeft
      (fun k : GibbsLowerIndex n => Row (rowWidth k.val)) (gibbsLowerIndexEquiv n))

def gibbsMiddleRowCastEquiv {n : ℕ} (hn : 0 < n) :
    Row (rowWidth (gibbsUpperIndexEquiv hn 0).val) ≃ᵐ Row n :=
  rowCastEquiv (show rowWidth (gibbsUpperIndexEquiv hn 0).val = n by
    simp only [rowWidth, gibbsUpperIndexEquiv_zero]; omega)

def gibbsTopRowCastEquiv {n : ℕ} (hn : 0 < n) :
    Row (rowWidth (gibbsUpperIndexEquiv hn 1).val) ≃ᵐ Row (n + 1) :=
  rowCastEquiv (show rowWidth (gibbsUpperIndexEquiv hn 1).val = n + 1 by
    simp only [rowWidth, gibbsUpperIndexEquiv_one]; omega)

/-- The exact two-row product after reindexing and dimension casts. -/
theorem gibbsUpperRowsEquiv_map_pi {n : ℕ} (hn : 0 < n)
    (μ : (k : GibbsUpperIndex n) → Measure (Row (rowWidth k.val)))
    [∀ k, SigmaFinite (μ k)] :
    (Measure.pi μ).map (gibbsUpperRowsEquiv hn) =
      ((μ (gibbsUpperIndexEquiv hn 0)).map (gibbsMiddleRowCastEquiv hn)).prod
        ((μ (gibbsUpperIndexEquiv hn 1)).map (gibbsTopRowCastEquiv hn)) := by
  let e := MeasurableEquiv.piCongrLeft
    (fun k : GibbsUpperIndex n => Row (rowWidth k.val)) (gibbsUpperIndexEquiv hn)
  let f := MeasurableEquiv.piFinTwo
    (fun i : Fin 2 => Row (rowWidth (gibbsUpperIndexEquiv hn i).val))
  let g := (gibbsMiddleRowCastEquiv hn).prodCongr (gibbsTopRowCastEquiv hn)
  have he := MeasurePreserving.symm e (measurePreserving_piCongrLeft μ (gibbsUpperIndexEquiv hn))
  have hf := measurePreserving_piFinTwo (fun i => μ (gibbsUpperIndexEquiv hn i))
  change (Measure.pi μ).map ((e.symm.trans f).trans g) = _
  rw [MeasurableEquiv.coe_trans, ← Measure.map_map g.measurable (e.symm.trans f).measurable,
    MeasurableEquiv.coe_trans, ← Measure.map_map f.measurable e.symm.measurable,
    he.map_eq, hf.map_eq]
  exact (Measure.map_prod_map _ _ (gibbsMiddleRowCastEquiv hn).measurable
    (gibbsTopRowCastEquiv hn).measurable).symm


theorem rowCastEquiv_apply {m n : ℕ} (h : m = n) (x : Row m) (i : Fin n) :
    rowCastEquiv h x i = x (Fin.cast h.symm i) := by
  cases h
  rfl



theorem gibbsArrayEquiv_apply {n : ℕ} (hn : 0 < n) (x : HalfArray (n + 1)) :
    gibbsArrayEquiv hn x =
      (gibbsLowerArray x, gibbsMiddleRow hn x, topRow (by omega : 0 < n + 1) x) := by
  apply Prod.ext
  · funext k i
    rfl
  · apply Prod.ext
    · funext i
      change rowCastEquiv _ (x (gibbsUpperIndexEquiv hn 0).val) i = gibbsMiddleRow hn x i
      rw [rowCastEquiv_apply]
      unfold gibbsMiddleRow
      congr 1
    · funext i
      change rowCastEquiv _ (x (gibbsUpperIndexEquiv hn 1).val) i =
        topRow (by omega : 0 < n + 1) x i
      rw [rowCastEquiv_apply]
      unfold topRow topLevel
      congr 1

def gibbsReferenceRow {n : ℕ} (hn : 0 < n) (z : Row n) (k : Level n) :
    Measure (Row (rowWidth k)) :=
  if hk : k = topLevel hn then
    Measure.dirac (fun i => z (Fin.cast ((congrArg rowWidth hk).trans (rowWidth_top hn)) i))
  else volume

instance sigmaFinite_gibbsReferenceRow {n : ℕ} (hn : 0 < n) (z : Row n) (k : Level n) :
    SigmaFinite (gibbsReferenceRow hn z k) := by
  unfold gibbsReferenceRow
  split_ifs <;> infer_instance

theorem gibbsReference_eq_pi {n : ℕ} (hn : 0 < n) (z : Row n) :
    gibbsReference hn z = Measure.pi (gibbsReferenceRow hn z) := rfl

theorem gibbsReferenceRow_lower {n : ℕ} (hn : 0 < n) (z : Row (n + 1))
    (k : GibbsLowerIndex n) :
    gibbsReferenceRow (by omega : 0 < n + 1) z k.val = volume := by
  have hne : k.val ≠ topLevel (by omega : 0 < n + 1) := by
    intro h
    have hv := congrArg Fin.val h
    have hlow := k.property
    dsimp [topLevel] at hv
    omega
  simp only [gibbsReferenceRow, hne, dite_false]

theorem gibbsReferenceRow_middle {n : ℕ} (hn : 0 < n) (z : Row (n + 1)) :
    gibbsReferenceRow (by omega : 0 < n + 1) z (gibbsUpperIndexEquiv hn 0).val = volume := by
  have hne : (gibbsUpperIndexEquiv hn 0).val ≠ topLevel (by omega : 0 < n + 1) := by
    intro h
    have hv := congrArg Fin.val h
    rw [gibbsUpperIndexEquiv_zero] at hv
    dsimp [topLevel] at hv
    omega
  simp only [gibbsReferenceRow, hne, dite_false]

theorem gibbsReferenceRow_top_map {n : ℕ} (hn : 0 < n) (z : Row (n + 1)) :
    (gibbsReferenceRow (by omega : 0 < n + 1) z (gibbsUpperIndexEquiv hn 1).val).map
      (gibbsTopRowCastEquiv hn) = Measure.dirac z := by
  have hk : (gibbsUpperIndexEquiv hn 1).val = topLevel (by omega : 0 < n + 1) := by
    apply Fin.ext
    rw [gibbsUpperIndexEquiv_one]
    dsimp [topLevel]
    omega
  unfold gibbsReferenceRow
  split_ifs with h
  · rw [Measure.map_dirac' (gibbsTopRowCastEquiv hn).measurable]
    apply congrArg Measure.dirac
    funext i
    change rowCastEquiv _ _ i = z i
    rw [rowCastEquiv_apply]
    apply congrArg z
    apply Fin.ext
    rfl
  · exact (h hk).elim




theorem gibbsReference_map_gibbsArrayEquiv {n : ℕ} (hn : 0 < n) (z : Row (n + 1)) :
    (gibbsReference (by omega : 0 < n + 1) z).map (gibbsArrayEquiv hn) =
      (volume : Measure (HalfArray n)).prod
        ((volume : Measure (Row n)).prod (Measure.dirac z)) := by
  rw [gibbsReference_eq_pi, gibbsArrayEquiv_map_pi]
  have hl :
      (Measure.pi (fun k : GibbsLowerIndex n =>
        gibbsReferenceRow (by omega : 0 < n + 1) z k.val)).map (gibbsLowerRowsEquiv n) =
          (volume : Measure (HalfArray n)) := by
    simp_rw [gibbsReferenceRow_lower hn z]
    simpa only [volume_pi] using (measurePreserving_gibbsLowerRowsEquiv n).map_eq
  rw [hl, gibbsUpperRowsEquiv_map_pi, gibbsReferenceRow_middle]
  have hm : (volume : Measure (Row (rowWidth (gibbsUpperIndexEquiv hn 0).val))).map
      (gibbsMiddleRowCastEquiv hn) = volume :=
    (measurePreserving_rowCastEquiv _).map_eq
  rw [hm, gibbsReferenceRow_top_map]

/-- The inverse append map reconstructs the fixed-top reference measure
from its independent lower and middle Lebesgue coordinates. -/
theorem gibbsReference_eq_map_append {n : ℕ} (hn : 0 < n) (z : Row (n + 1)) :
    gibbsReference (by omega : 0 < n + 1) z =
      ((volume : Measure (HalfArray n)).prod
        ((volume : Measure (Row n)).prod (Measure.dirac z))).map (gibbsArrayEquiv hn).symm := by
  rw [← gibbsReference_map_gibbsArrayEquiv hn z, MeasurableEquiv.map_symm_map]


theorem gibbsLowerArray_append {n : ℕ} (hn : 0 < n) (x : HalfArray n)
    (y : Row n) (z : Row (n + 1)) :
    gibbsLowerArray (appendHalfArray hn x y z) = x := by
  have h := (gibbsArrayEquiv_apply hn (appendHalfArray hn x y z)).symm.trans
    (gibbsArrayEquiv_append hn x y z)
  exact congrArg Prod.fst h

theorem gibbsMiddleRow_append {n : ℕ} (hn : 0 < n) (x : HalfArray n)
    (y : Row n) (z : Row (n + 1)) :
    gibbsMiddleRow hn (appendHalfArray hn x y z) = y := by
  have h := (gibbsArrayEquiv_apply hn (appendHalfArray hn x y z)).symm.trans
    (gibbsArrayEquiv_append hn x y z)
  exact congrArg (fun p => p.2.1) h

theorem topRow_appendHalfArray {n : ℕ} (hn : 0 < n) (x : HalfArray n)
    (y : Row n) (z : Row (n + 1)) :
    topRow (by omega : 0 < n + 1) (appendHalfArray hn x y z) = z := by
  have h := (gibbsArrayEquiv_apply hn (appendHalfArray hn x y z)).symm.trans
    (gibbsArrayEquiv_append hn x y z)
  exact congrArg (fun p => p.2.2) h

/-- Tonelli form of the exact fixed-top reference disintegration. -/
theorem lintegral_gibbsReference_append {n : ℕ} (hn : 0 < n) (z : Row (n + 1))
    (f : HalfArray (n + 1) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ a, f a ∂gibbsReference (by omega : 0 < n + 1) z) =
      ∫⁻ x : HalfArray n, ∫⁻ y : Row n, f (appendHalfArray hn x y z) := by
  rw [gibbsReference_eq_map_append hn z, lintegral_map hf (gibbsArrayEquiv hn).symm.measurable]
  have hg : Measurable (fun p : HalfArray n × (Row n × Row (n + 1)) =>
      f ((gibbsArrayEquiv hn).symm p)) := hf.comp (gibbsArrayEquiv hn).symm.measurable
  rw [lintegral_prod _ hg.aemeasurable]
  apply lintegral_congr
  intro x
  have hx : Measurable (fun p : Row n × Row (n + 1) =>
      f ((gibbsArrayEquiv hn).symm (x, p))) :=
    hg.comp (measurable_const.prodMk measurable_id)
  rw [lintegral_prod _ hx.aemeasurable]
  apply lintegral_congr
  intro y
  exact lintegral_dirac' z (hx.comp (measurable_const.prodMk measurable_id))

/-- The exact density recursion in the concrete append coordinates. -/
theorem gibbsDensity_append_of_halfArray {n : ℕ} (hn : 0 < n)
    (D : DiffusionFamily) (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    (hzero : D.IsAdmissibleAt 0) (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    (rate : Row n) (θ : ℝ) (hrate : orderedParametersBelow rate θ)
    (hrD : ∀ i, D.IsAdmissibleAt (rate i)) (hθD : D.IsAdmissibleAt θ)
    (x : HalfArray n) (y : Row n) (z : Row (n + 1))
    (hxyz : InHalfArray (appendHalfArray hn x y z)) :
    gibbsDensity (by omega : 0 < n + 1) D.a D.b D.eigenfunction (appendParameter rate θ)
      (appendHalfArray hn x y z) =
      gibbsDensity hn D.a D.b D.eigenfunction rate x *
        ((equalLinkWeight D rate θ (topRow hn x) / equalLinkNormalizer D rate θ y) *
          (unequalLinkWeight D rate θ y / unequalLinkNormalizer D rate θ z)) := by
  simpa only [gibbsLowerArray_append, gibbsMiddleRow_append, topRow_appendHalfArray] using
    gibbsDensity_step_of_halfArray hn D hI hcoef hzero hentrance rate θ hrate hrD hθD hxyz


/-- Densities commute with a measurable equivalence without an extra
measurability assumption on the nonnegative density itself. -/
theorem map_withDensity_equiv {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (e : A ≃ᵐ B) (μ : Measure A) (w : A → ℝ≥0∞) :
    (μ.withDensity w).map e = (μ.map e).withDensity (fun b => w (e.symm b)) := by
  classical
  ext S hS
  rw [Measure.map_apply e.measurable hS,
    withDensity_apply _ (e.measurable hS), withDensity_apply _ hS,
    ← lintegral_indicator (e.measurable hS), ← lintegral_indicator hS,
    e.measurableEmbedding.lintegral_map]
  apply lintegral_congr
  intro a
  by_cases ha : e a ∈ S
  · rw [Set.indicator_of_mem (show a ∈ e ⁻¹' S from ha), Set.indicator_of_mem ha,
      e.symm_apply_apply]
  · rw [Set.indicator_of_notMem (show a ∉ e ⁻¹' S from ha), Set.indicator_of_notMem ha]

theorem map_restrict_equiv {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (e : A ≃ᵐ B) (μ : Measure A) (S : Set A) :
    (μ.restrict S).map e = (μ.map e).restrict (e.symm ⁻¹' S) := by
  rw [e.restrict_map]
  have he : e ⁻¹' (e.symm ⁻¹' S) = S := by
    ext a
    simp only [Set.mem_preimage, e.symm_apply_apply]
  rw [he]



theorem deterministicGibbs_map_coordinates {n : ℕ} (hn : 0 < n)
    (a b : ℝ → ℝ) (ψ : ℝ → ℝ → ℝ) (rate : Row (n + 1)) (z : Row (n + 1)) :
    (densityOn (gibbsReference (by omega : 0 < n + 1) z)
      {x | InHalfArray x} (gibbsDensity (by omega : 0 < n + 1) a b ψ rate)).map
        (gibbsArrayEquiv hn) =
      densityOn ((volume : Measure (HalfArray n)).prod
        ((volume : Measure (Row n)).prod (Measure.dirac z)))
        {p | InHalfArray ((gibbsArrayEquiv hn).symm p)}
        (fun p => gibbsDensity (by omega : 0 < n + 1) a b ψ rate
          ((gibbsArrayEquiv hn).symm p)) := by
  rw [densityOn, map_withDensity_equiv, map_restrict_equiv,
    gibbsReference_map_gibbsArrayEquiv hn z]
  rfl


/-- Lebesgue measure itself respects the same concrete row split. -/
theorem measurePreserving_gibbsArrayEquiv {n : ℕ} (hn : 0 < n) :
    MeasurePreserving (gibbsArrayEquiv hn) volume
      ((volume : Measure (HalfArray n)).prod
        ((volume : Measure (Row n)).prod (volume : Measure (Row (n + 1))))) := by
  constructor
  · exact (gibbsArrayEquiv hn).measurable
  · rw [volume_pi, gibbsArrayEquiv_map_pi]
    have hl : (Measure.pi (fun k : GibbsLowerIndex n =>
        (volume : Measure (Row (rowWidth k.val))))).map (gibbsLowerRowsEquiv n) = volume :=
      (measurePreserving_gibbsLowerRowsEquiv n).map_eq
    rw [hl, gibbsUpperRowsEquiv_map_pi]
    simp only [gibbsMiddleRowCastEquiv, gibbsTopRowCastEquiv]
    rw [(measurePreserving_rowCastEquiv _).map_eq,
      (measurePreserving_rowCastEquiv _).map_eq]

/-- Tonelli form of the complete Lebesgue row split. -/
theorem lintegral_volume_append {n : ℕ} (hn : 0 < n)
    (f : HalfArray (n + 1) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ a, f a) = ∫⁻ x : HalfArray n, ∫⁻ y : Row n, ∫⁻ z : Row (n + 1),
      f (appendHalfArray hn x y z) := by
  have he := (measurePreserving_gibbsArrayEquiv hn).map_eq
  have hg : Measurable (fun p : HalfArray n × (Row n × Row (n + 1)) =>
      f ((gibbsArrayEquiv hn).symm p)) := hf.comp (gibbsArrayEquiv hn).symm.measurable
  calc
    _ = ∫⁻ p, f ((gibbsArrayEquiv hn).symm p) ∂(volume : Measure (HalfArray (n + 1))).map
        (gibbsArrayEquiv hn) := by
      rw [(gibbsArrayEquiv hn).measurableEmbedding.lintegral_map]
      simp only [MeasurableEquiv.symm_apply_apply]
    _ = _ := by
      rw [he, lintegral_prod _ hg.aemeasurable]
      apply lintegral_congr
      intro x
      exact lintegral_prod _ (hg.comp (measurable_const.prodMk measurable_id)).aemeasurable

/-- Disintegrate Lebesgue measure over the actual fixed-top product reference.
No abstract conditional law or unproved product-reference identity is used. -/
theorem lintegral_volume_gibbsReference {n : ℕ} (hn : 0 < n)
    (f : HalfArray (n + 1) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ a, f a) = ∫⁻ z : Row (n + 1),
      ∫⁻ a, f a ∂gibbsReference (by omega : 0 < n + 1) z := by
  rw [lintegral_volume_append hn f hf]
  have hg : Measurable (fun p : HalfArray n × (Row n × Row (n + 1)) =>
      f (appendHalfArray hn p.1 p.2.1 p.2.2)) :=
    hf.comp (gibbsArrayEquiv hn).symm.measurable
  calc
    _ = ∫⁻ x : HalfArray n, ∫⁻ z : Row (n + 1), ∫⁻ y : Row n,
        f (appendHalfArray hn x y z) := by
      apply lintegral_congr
      intro x
      exact lintegral_lintegral_swap
        (hg.comp (measurable_const.prodMk measurable_id)).aemeasurable
    _ = ∫⁻ z : Row (n + 1), ∫⁻ x : HalfArray n, ∫⁻ y : Row n,
        f (appendHalfArray hn x y z) := by
      apply lintegral_lintegral_swap
      apply Measurable.aemeasurable
      have hh : Measurable (fun p : (HalfArray n × Row (n + 1)) × Row n =>
          f (appendHalfArray hn p.1.1 p.2 p.1.2)) := by
        exact hg.comp (measurable_fst.fst.prodMk (measurable_snd.prodMk measurable_fst.snd))
      exact Measurable.lintegral_prod_right hh
    _ = _ := by
      apply lintegral_congr
      intro z
      exact (lintegral_gibbsReference_append hn z f hf).symm


theorem lowerNeighbor_row_lt {n : ℕ} (j : Particle n) (v : ℕ × ℕ)
    (hv : v ∈ lowerNeighbor j) : v.1 < j.1.val := by
  simp only [lowerNeighbor] at hv
  split_ifs at hv <;> simp only [Option.mem_some_iff, Option.not_mem_none] at hv
  all_goals rcases hv with rfl; omega

theorem upperNeighbor_row_lt {n : ℕ} (j : Particle n) (v : ℕ × ℕ)
    (hv : v ∈ upperNeighbor j) : v.1 < j.1.val := by
  simp only [upperNeighbor] at hv
  split_ifs at hv <;> simp only [Option.mem_some_iff, Option.not_mem_none] at hv
  all_goals rcases hv with rfl; omega

 
theorem InHalfArray.gibbsLowerArray_mem {n : ℕ} {x : HalfArray (n + 1)}
    (hx : InHalfArray x) : InHalfArray (gibbsLowerArray x) := by
  refine ⟨gibbsLowerArray_rows hx.1, ?_⟩
  rintro ⟨k, i⟩
  let j : Particle (n + 1) := ⟨⟨k.val, by have := k.isLt; omega⟩, i⟩
  constructor
  · intro v hv
    have hlt := lowerNeighbor_row_lt ⟨k, i⟩ v hv
    rw [arrayAt_gibbsLowerArray x v.1 v.2 (by have := k.isLt; omega)]
    exact (hx.2 j).1 v hv
  · intro v hv
    have hlt := upperNeighbor_row_lt ⟨k, i⟩ v hv
    rw [arrayAt_gibbsLowerArray x v.1 v.2 (by have := k.isLt; omega)]
    exact (hx.2 j).2 v hv


theorem InHalfArray.equalInterlaces_top {n : ℕ} (hn : 0 < n)
    {x : HalfArray (n + 1)} (hx : InHalfArray x) :
    equalInterlaces (topRow hn (gibbsLowerArray x)) (gibbsMiddleRow hn x) := by
  have hne : 2 * n - 1 ≠ 0 := by omega
  have hmod : (2 * n - 1) % 2 = 1 := by omega
  have hpred : 2 * n - 1 - 1 = 2 * (n - 1) := by omega
  let j (i : Fin n) : Particle (n + 1) :=
    ⟨⟨2 * n - 1, by omega⟩, ⟨i.val, by dsimp [rowWidth]; have := i.isLt; omega⟩⟩
  constructor
  · intro i
    have h := (hx.2 (j i)).1 (2 * (n - 1), i.val) (by
      simp [lowerNeighbor, j, hne, hmod, hpred])
    rw [arrayAt_gibbsLower_top hn] at h
    exact h
  · intro i l hil
    have hnext : i.val + 1 < rowWidth (j i).1 := by
      dsimp [j, rowWidth]
      have := l.isLt
      omega
    have h := (hx.2 (j i)).2 (2 * (n - 1), l.val) (by
      simp [upperNeighbor, j, hne, hmod, hpred, hnext, hil])
    rw [arrayAt_gibbsLower_top hn] at h
    exact h


theorem InHalfArray.unequalInterlaces_top {n : ℕ} (hn : 0 < n)
    {x : HalfArray (n + 1)} (hx : InHalfArray x) :
    unequalInterlaces (gibbsMiddleRow hn x) (topRow (by omega : 0 < n + 1) x) := by
  have hne : 2 * n ≠ 0 := by omega
  have hmod : (2 * n) % 2 ≠ 1 := by omega
  have hpred : 2 * n - 1 = 2 * (n - 1) + 1 := by omega
  let j (i : Fin (n + 1)) : Particle (n + 1) :=
    ⟨⟨2 * n, by omega⟩, ⟨i.val, by dsimp [rowWidth]; have := i.isLt; omega⟩⟩
  have htop (i : Fin (n + 1)) : x (j i).1 (j i).2 =
      topRow (by omega : 0 < n + 1) x i := by
    dsimp [j, topRow, topLevel]
    congr 1
  intro i
  constructor
  · have hnext : i.val + 1 < rowWidth (j i.castSucc).1 := by
      dsimp [j, rowWidth]
      have := i.isLt
      omega
    have h := (hx.2 (j i.castSucc)).2 (2 * (n - 1) + 1, i.val) (by
      simp [upperNeighbor, j, hne, hpred, hnext])
    rw [arrayAt_gibbsMiddle hn, htop] at h
    exact h
  · have h := (hx.2 (j i.succ)).1 (2 * (n - 1) + 1, i.val) (by
      simp [lowerNeighbor, j, hne, hpred])
    rw [arrayAt_gibbsMiddle hn, htop] at h
    exact h


/-- The one-row append map preserves the concrete Lebesgue reference. -/
theorem measurePreserving_singletonHalfArray :
    MeasurePreserving singletonHalfArray volume volume := by
  let : Unique (Level 1) := by change Unique (Fin 1); infer_instance
  have hw : rowWidth (default : Level 1) = 1 := by
    have h := (default : Level 1).isLt
    dsimp [rowWidth]
  let e₀ := MeasurableEquiv.piUnique (fun k : Level 1 => Row (rowWidth k))
  let e := e₀.trans (rowCastEquiv hw)
  have h : MeasurePreserving e volume volume :=
    (measurePreserving_rowCastEquiv hw).comp (f := e₀)
      (volume_preserving_piUnique (fun k : Level 1 => Row (rowWidth k)))
  have he (x : Row 1) : e (singletonHalfArray x) = x := by
    funext i
    change rowCastEquiv hw (e₀ (singletonHalfArray x)) i = x i
    rw [rowCastEquiv_apply]
    change x 0 = x i
    rw [Fin.eq_zero i]
  have heq : singletonHalfArray = (e.symm : Row 1 → HalfArray 1) := by
    funext x
    apply e.injective
    rw [he, e.apply_symm_apply]
  rw [heq]
  exact MeasurePreserving.symm e h

/-- Lebesgue disintegration over the fixed top at every positive size. -/
theorem lintegral_volume_gibbsReference_all {n : ℕ} (hn : 0 < n)
    (f : HalfArray n → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ a, f a) = ∫⁻ z : Row n, ∫⁻ a, f a ∂gibbsReference hn z := by
  cases n with
  | zero => omega
  | succ n =>
    cases n with
    | zero =>
      simp_rw [gibbsReference_one, lintegral_dirac' _ hf]
      exact (measurePreserving_singletonHalfArray.lintegral_comp hf).symm
    | succ m =>
      exact lintegral_volume_gibbsReference (by omega) f hf


/-- Reconstructing the half-array carrier from its lower block and two
ordinary row-interlacing conditions. -/
theorem inHalfArray_of_gibbsLowerArray {n : ℕ} (hn : 0 < n)
    {x : HalfArray (n + 1)} (hl : InHalfArray (gibbsLowerArray x))
    (hm : gibbsMiddleRow hn x ∈ positiveChamber n)
    (ht : topRow (by omega : 0 < n + 1) x ∈ positiveChamber (n + 1))
    (he : equalInterlaces (topRow hn (gibbsLowerArray x)) (gibbsMiddleRow hn x))
    (hu : unequalInterlaces (gibbsMiddleRow hn x) (topRow (by omega : 0 < n + 1) x)) :
    InHalfArray x := by
  have hmid : 2 * n - 1 ≠ 0 := by omega
  have hmidmod : (2 * n - 1) % 2 = 1 := by omega
  have htop : 2 * n ≠ 0 := by omega
  have hpred : 2 * n - 1 - 1 = 2 * (n - 1) := by omega
  have hpred' : 2 * n - 1 = 2 * (n - 1) + 1 := by omega
  let kmid : Level (n + 1) := ⟨2 * n - 1, by omega⟩
  let ktop : Level (n + 1) := ⟨2 * n, by omega⟩
  let kt : Level (n + 1) := topLevel (by omega)
  have hwidth : rowWidth kmid = n := by dsimp [kmid, rowWidth]; omega
  constructor
  · intro k
    by_cases hk : k.val < 2 * n - 1
    · exact hl.1 ⟨k.val, hk⟩
    · have hk' : k.val = 2 * n - 1 ∨ k.val = 2 * n := by have := k.isLt; omega
      rcases hk' with hk' | hk'
      · have hk : k = kmid := Fin.ext hk'
        subst k
        dsimp only [kmid, kt] at *
        constructor
        · intro i
          exact hm.1 ⟨i.val, by have := i.isLt; dsimp [rowWidth] at this; omega⟩
        · intro i j hij
          exact hm.2 (show (⟨i.val, by have := i.isLt; dsimp [rowWidth] at this; omega⟩ : Fin n) <
            ⟨j.val, by have := j.isLt; dsimp [rowWidth] at this; omega⟩ from hij)
      · have hk : k = kt := by
          apply Fin.ext; dsimp [kt, topLevel]; omega
        subst k
        dsimp only [kmid, kt] at *
        constructor
        · intro i
          exact ht.1 (Fin.cast (rowWidth_top (by omega)) i)
        · intro i j hij
          exact ht.2 (show Fin.cast (rowWidth_top (by omega)) i <
            Fin.cast (rowWidth_top (by omega)) j from hij)
  · rintro ⟨k, i⟩
    by_cases hk : k.val < 2 * n - 1
    · have h := hl.2 ⟨⟨k.val, hk⟩, i⟩
      constructor
      · intro v hv
        have hvlt := lowerNeighbor_row_lt ⟨k, i⟩ v hv
        change v.1 < k.val at hvlt
        rw [← arrayAt_gibbsLowerArray x v.1 v.2 (by omega)]
        exact h.1 v hv
      · intro v hv
        have hvlt := upperNeighbor_row_lt ⟨k, i⟩ v hv
        change v.1 < k.val at hvlt
        rw [← arrayAt_gibbsLowerArray x v.1 v.2 (by omega)]
        exact h.2 v hv
    · have hk' : k.val = 2 * n - 1 ∨ k.val = 2 * n := by have := k.isLt; omega
      rcases hk' with hk' | hk'
      · have hk : k = kmid := Fin.ext hk'
        subst k
        dsimp only [kmid] at *
        let i' : Fin n := ⟨i.val, (i.isLt).trans_eq hwidth⟩
        constructor
        · intro v hv
          have hv' : v = (2 * (n - 1), i.val) := by
            symm
            simpa [lowerNeighbor, hmid, hmidmod, hpred] using hv
          subst v
          rw [arrayAt_gibbsLower_top hn x i']
          exact he.1 i'
        · intro v hv
          by_cases hi : i.val + 1 < n
          · have hnext : i.val + 1 < rowWidth (⟨2 * n - 1, by omega⟩ : Level (n + 1)) := by
              dsimp [rowWidth]; omega
            have hv' : v = (2 * (n - 1), i.val + 1) := by
              symm
              simpa [upperNeighbor, hmid, hmidmod, hpred, hnext] using hv
            subst v
            let j : Fin n := ⟨i.val + 1, hi⟩
            rw [arrayAt_gibbsLower_top hn x j]
            exact he.2 i' j rfl
          · have hnot : ¬i.val + 1 < rowWidth (⟨2 * n - 1, by omega⟩ : Level (n + 1)) := by
              dsimp [rowWidth]; omega
            simp [upperNeighbor, hmid, hmidmod, hnot] at hv
      · have hk : k = ktop := Fin.ext hk'
        subst k
        dsimp only [ktop] at *
        have hit : i.val < n + 1 := by have := i.isLt; dsimp [rowWidth] at this; omega
        have hval : x ⟨2 * n, by omega⟩ i =
            topRow (by omega : 0 < n + 1) x ⟨i.val, hit⟩ := by
          dsimp [topRow, topLevel]
          congr 1
        constructor
        · intro v hv
          by_cases hi : i.val = 0
          · simp [lowerNeighbor, htop, hi] at hv
          · have hv' : v = (2 * n - 1, i.val - 1) := by
              symm
              simpa [lowerNeighbor, htop, hi] using hv
            subst v
            let j : Fin n := ⟨i.val - 1, by omega⟩
            rw [hpred', arrayAt_gibbsMiddle hn x j, hval]
            have hh := (hu j).2
            convert hh using 1
            apply congrArg (topRow (by omega : 0 < n + 1) x)
            apply Fin.ext
            dsimp [j]
            omega
        · intro v hv
          by_cases hi : i.val < n
          · have hnext : i.val + 1 < rowWidth (⟨2 * n, by omega⟩ : Level (n + 1)) := by
              dsimp [rowWidth]; omega
            have hv' : v = (2 * n - 1, i.val) := by
              symm
              simpa [upperNeighbor, htop, hnext] using hv
            subst v
            let j : Fin n := ⟨i.val, hi⟩
            rw [hpred', arrayAt_gibbsMiddle hn x j, hval]
            exact (hu j).1
          · have hnot : ¬i.val + 1 < rowWidth (⟨2 * n, by omega⟩ : Level (n + 1)) := by
              dsimp [rowWidth]; omega
            simp [upperNeighbor, htop, hnot] at hv


/-- Exact carrier decomposition for the measurable row-product split. -/
theorem inHalfArray_iff_gibbsLowerArray {n : ℕ} (hn : 0 < n)
    (x : HalfArray (n + 1)) :
    InHalfArray x ↔ InHalfArray (gibbsLowerArray x) ∧
      gibbsMiddleRow hn x ∈ positiveChamber n ∧
      topRow (by omega : 0 < n + 1) x ∈ positiveChamber (n + 1) ∧
      equalInterlaces (topRow hn (gibbsLowerArray x)) (gibbsMiddleRow hn x) ∧
      unequalInterlaces (gibbsMiddleRow hn x) (topRow (by omega : 0 < n + 1) x) := by
  constructor
  · intro hx
    exact ⟨hx.gibbsLowerArray_mem, gibbsMiddleRow_mem_positiveChamber hn hx.1,
      topRow_mem_positiveChamber (by omega) hx.1, hx.equalInterlaces_top hn,
      hx.unequalInterlaces_top hn⟩
  · rintro ⟨hl, hm, ht, he, hu⟩
    exact inHalfArray_of_gibbsLowerArray hn hl hm ht he hu



theorem inHalfArray_append_iff {n : ℕ} (hn : 0 < n)
    (x : HalfArray n) (y : Row n) (z : Row (n + 1)) :
    InHalfArray (appendHalfArray hn x y z) ↔
      InHalfArray x ∧ y ∈ positiveChamber n ∧ z ∈ positiveChamber (n + 1) ∧
      equalInterlaces (topRow hn x) y ∧ unequalInterlaces y z := by
  simpa only [gibbsLowerArray_append, gibbsMiddleRow_append, topRow_appendHalfArray] using
    inHalfArray_iff_gibbsLowerArray hn (appendHalfArray hn x y z)

theorem measurable_arrayAt {n : ℕ} (k i : ℕ) :
    Measurable (fun x : HalfArray n => arrayAt x k i) := by
  unfold arrayAt
  split_ifs <;> fun_prop

theorem measurable_topRow {n : ℕ} (hn : 0 < n) : Measurable (topRow hn) := by
  unfold topRow
  fun_prop

 
theorem measurableSet_InHalfArray (n : ℕ) : MeasurableSet {x : HalfArray n | InHalfArray x} := by
  simp only [InHalfArray, ofPred_and, ofPred_forall]
  apply MeasurableSet.inter
  · exact MeasurableSet.iInter fun k => (measurableSet_positiveChamber _).preimage (measurable_pi_apply k)
  · apply MeasurableSet.iInter
    intro j
    apply MeasurableSet.inter
    · exact MeasurableSet.iInter fun v => MeasurableSet.iInter fun _ =>
        measurableSet_le (measurable_arrayAt v.1 v.2)
          ((measurable_pi_apply j.2).comp (measurable_pi_apply j.1))
    · exact MeasurableSet.iInter fun v => MeasurableSet.iInter fun _ =>
        measurableSet_le ((measurable_pi_apply j.2).comp (measurable_pi_apply j.1))
          (measurable_arrayAt v.1 v.2)


/-- The fixed-top reference has its stipulated top row almost surely. -/
theorem ae_topRow_gibbsReference {n : ℕ} (hn : 0 < n) (z : Row n) :
    ∀ᵐ x ∂gibbsReference hn z, topRow hn x = z := by
  let r : Row (rowWidth (topLevel hn)) := fun i => z (Fin.cast (rowWidth_top hn) i)
  have hr : ∀ᵐ u ∂gibbsReferenceRow hn z (topLevel hn), u = r := by
    simp only [gibbsReferenceRow, dite_true]
    exact (ae_dirac_iff (measurableSet_singleton r)).2 rfl
  have h := (Measure.tendsto_eval_ae_ae (μ := gibbsReferenceRow hn z) (i := topLevel hn)).eventually hr
  change ∀ᵐ x ∂Measure.pi (gibbsReferenceRow hn z), topRow hn x = z
  filter_upwards [h] with x hx
  change x (topLevel hn) = r at hx
  funext i
  unfold topRow
  rw [hx]
  rfl

/-- Restriction and arbitrary density weighting preserve the stipulated top.
This isolates the top-marginal part of Gibbs normalization from its mass calculation. -/
theorem ae_topRow_densityOn_gibbsReference {n : ℕ} (hn : 0 < n) (z : Row n)
    (S : Set (HalfArray n)) (w : HalfArray n → ℝ) :
    ∀ᵐ x ∂densityOn (gibbsReference hn z) S w, topRow hn x = z := by
  have hac : densityOn (gibbsReference hn z) S w ≪ gibbsReference hn z :=
    (withDensity_absolutelyContinuous _ _).trans Measure.absolutelyContinuous_restrict
  exact hac.ae_le (ae_topRow_gibbsReference hn z)

/-- The top marginal of any deterministic-top Gibbs density is its total mass
at the stipulated top row. -/
theorem densityOn_gibbsReference_map_topRow {n : ℕ} (hn : 0 < n) (z : Row n)
    (S : Set (HalfArray n)) (w : HalfArray n → ℝ) :
    (densityOn (gibbsReference hn z) S w).map (topRow hn) =
      (densityOn (gibbsReference hn z) S w Set.univ) • Measure.dirac z := by
  rw [Measure.map_congr (ae_topRow_densityOn_gibbsReference hn z S w), Measure.map_const]

/-- Unit mass alone suffices for the deterministic-top Gibbs marginal. -/
theorem densityOn_gibbsReference_map_topRow_of_probability {n : ℕ} (hn : 0 < n) (z : Row n)
    (S : Set (HalfArray n)) (w : HalfArray n → ℝ)
    [IsProbabilityMeasure (densityOn (gibbsReference hn z) S w)] :
    (densityOn (gibbsReference hn z) S w).map (topRow hn) = Measure.dirac z := by
  rw [densityOn_gibbsReference_map_topRow, measure_univ, one_smul]


/-- A top-weighted Lebesgue integral splits into deterministic-top Gibbs
masses. This is the induction interface for normalizing successive links. -/
theorem lintegral_volume_densityOn_topRow {n : ℕ} (hn : 0 < n)
    (w : HalfArray n → ℝ)
    (hw : Measurable ({x | InHalfArray x}.indicator (fun x => ENNReal.ofReal (w x))))
    (g : Row n → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ x : HalfArray n, {x | InHalfArray x}.indicator (fun x => ENNReal.ofReal (w x)) x *
      g (topRow hn x)) =
      ∫⁻ z : Row n, (densityOn (gibbsReference hn z) {x | InHalfArray x} w Set.univ) * g z := by
  let F := {x : HalfArray n | InHalfArray x}.indicator (fun x => ENNReal.ofReal (w x))
  have hF : Measurable F := hw
  have hmass (z : Row n) : (∫⁻ x, F x ∂gibbsReference hn z) =
      densityOn (gibbsReference hn z) {x | InHalfArray x} w Set.univ := by
    rw [densityOn, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← lintegral_indicator (measurableSet_InHalfArray n)]
  rw [lintegral_volume_gibbsReference_all hn
    (fun x => {x | InHalfArray x}.indicator (fun x => ENNReal.ofReal (w x)) x * g (topRow hn x))
    (hw.mul (hg.comp (measurable_topRow hn)))]
  apply lintegral_congr
  intro z
  calc
    _ = ∫⁻ x, F x * g z ∂gibbsReference hn z := by
      apply lintegral_congr_ae
      filter_upwards [ae_topRow_gibbsReference hn z] with x hx
      rw [hx]
    _ = (∫⁻ x, F x ∂gibbsReference hn z) * g z := lintegral_mul_const _ hF
    _ = _ := by rw [hmass]


/-- A fixed top outside the strict positive chamber gives zero carrier mass. -/
theorem densityOn_gibbsReference_eq_zero_of_not_chamber {n : ℕ} (hn : 0 < n)
    (z : Row n) (hz : z ∉ positiveChamber n) (w : HalfArray n → ℝ) :
    densityOn (gibbsReference hn z) {x | InHalfArray x} w = 0 := by
  have hae : ∀ᵐ x ∂gibbsReference hn z, x ∉ {x | InHalfArray x} := by
    filter_upwards [ae_topRow_gibbsReference hn z] with x hx
    intro hxa
    apply hz
    rw [← hx]
    exact topRow_mem_positiveChamber hn hxa.1
  have hzero : gibbsReference hn z {x | InHalfArray x} = 0 := by
    simpa only [ae_iff, not_not, Set.mem_ofPred_eq] using hae
  rw [densityOn, Measure.restrict_eq_zero.mpr hzero, withDensity_zero_left]

/-- Once the lower deterministic-top laws have unit mass, their top-weighted
Lebesgue integral is exactly the integral over the strict positive chamber. -/
theorem lintegral_volume_densityOn_topRow_of_normalized {n : ℕ} (hn : 0 < n)
    (w : HalfArray n → ℝ)
    (hw : Measurable ({x | InHalfArray x}.indicator (fun x => ENNReal.ofReal (w x))))
    (hnorm : ∀ z ∈ positiveChamber n,
      IsProbabilityMeasure (densityOn (gibbsReference hn z) {x | InHalfArray x} w))
    (g : Row n → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ x : HalfArray n, {x | InHalfArray x}.indicator (fun x => ENNReal.ofReal (w x)) x *
      g (topRow hn x)) = ∫⁻ z in positiveChamber n, g z := by
  classical
  rw [lintegral_volume_densityOn_topRow hn w hw g hg,
    ← lintegral_indicator (measurableSet_positiveChamber n)]
  apply lintegral_congr
  intro z
  by_cases hz : z ∈ positiveChamber n
  · let := hnorm z hz
    rw [measure_univ, one_mul, Set.indicator_of_mem hz]
  · rw [densityOn_gibbsReference_eq_zero_of_not_chamber hn z hz w]
    simp only [Measure.coe_zero, Pi.zero_apply, zero_mul, Set.indicator_of_notMem hz]


theorem continuous_arrayAt {n : ℕ} (k i : ℕ) :
    Continuous (fun x : HalfArray n => arrayAt x k i) := by
  unfold arrayAt
  split_ifs <;> fun_prop




theorem continuous_gibbsDensity_on_carrier {n : ℕ} (hn : 0 < n)
    (D : DiffusionFamily) (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    (hzero : D.IsAdmissibleAt 0) (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    (rate : Row n) (hrate : StrictMono rate) (hr0 : ∀ i, 0 ≤ rate i)
    (hrD : ∀ i, D.IsAdmissibleAt (rate i)) :
    Continuous (fun x : {x : HalfArray n // InHalfArray x} =>
      gibbsDensity hn D.a D.b D.eigenfunction rate x.val) := by
  let C := {x : HalfArray n // InHalfArray x}
  have hψ (r : Fin n) : ContinuousOn (D.eigenfunction (rate r)) (Ioi 0) := by
    exact hI ▸ ((hrD r).eigenfunction_smooth_generator_on (hr0 r) isOpen_Ioi
      (hI ▸ subset_rfl)).1.continuousOn
  have ha : ContinuousOn D.a (Ioi 0) := hI ▸ hcoef.2.1.continuousOn
  have hb : ContinuousOn D.b (Ioi 0) := hI ▸ hcoef.2.2.1.continuousOn
  have ha0 : ∀ x ∈ Ioi (0 : ℝ), D.a x ≠ 0 :=
    fun x hx => (hcoef.2.2.2 x (hI ▸ hx)).ne'
  have hm := speedDensity_continuousOn isOpen_Ioi ordConnected_Ioi (by norm_num) ha hb ha0
  have hs := scaleDensity_continuousOn isOpen_Ioi ordConnected_Ioi (by norm_num) ha hb ha0
  have htop (i : Fin n) : Continuous (fun x : C => topRow hn x.val i) := by
    unfold topRow
    exact ((continuous_apply _).comp (continuous_apply _)).comp
      (show Continuous (fun x : C => x.val) from continuous_subtype_val)
  have hψtop (r i : Fin n) : Continuous (fun x : C =>
      D.eigenfunction (rate r) (topRow hn x.val i)) := by
    exact (hψ r).comp_continuous (htop i)
      (fun x => (topRow_mem_positiveChamber hn x.property.1).1 i)
  have hd : Continuous (fun x : C => determinantH D.eigenfunction rate (topRow hn x.val)) := by
    apply continuous_id.matrix_det.comp
    exact continuous_pi fun i => continuous_pi fun j => hψtop i j
  have hd0 (x : C) : determinantH D.eigenfunction rate (topRow hn x.val) ≠ 0 :=
    (determinantH_pos hI hcoef hzero hentrance hrate hr0 hrD
      (topRow_mem_positiveChamber hn x.property.1)).ne'
  have hcoord (k i : ℕ) : Continuous (fun x : C => arrayAt x.val k i) :=
    (continuous_arrayAt k i).comp continuous_subtype_val
  have hlayer (j : ℕ) (hj : j < n - 1) : Continuous (fun x : C =>
      gibbsLayerFactor D.a D.b D.eigenfunction (gibbsParameter rate) x.val j) := by
    unfold gibbsLayerFactor
    apply continuous_finsetProd
    intro i hi
    have hin : i < j + 1 := Finset.mem_range.mp hi
    have hp (x : C) : arrayAt x.val (2 * j) i ∈ Ioi (0 : ℝ) :=
      x.property.arrayAt_pos (by omega) (by dsimp [rowWidth]; omega)
    have hq (x : C) : arrayAt x.val (2 * j + 1) i ∈ Ioi (0 : ℝ) :=
      x.property.arrayAt_pos (by omega) (by dsimp [rowWidth]; omega)
    have hc (r : Fin n) : Continuous (fun x : C =>
        D.eigenfunction (rate r) (arrayAt x.val (2 * j) i)) :=
      (hψ r).comp_continuous (hcoord _ _) hp
    have hce (r : Fin n) : Continuous (fun x : C =>
        D.eigenfunction (rate r) (arrayAt x.val (2 * j + 1) i)) :=
      (hψ r).comp_continuous (hcoord _ _) hq
    have hce0 (r : Fin n) (x : C) : D.eigenfunction (rate r)
        (arrayAt x.val (2 * j + 1) i) ≠ 0 :=
      ((hrD r).2.2.1 _ (hI ▸ hq x)).ne'
    have hcme := hm.comp_continuous (hcoord (2 * j) i) hp
    have hcse := hs.comp_continuous (hcoord (2 * j + 1) i) hq
    simp only [gibbsParameter, show j + 1 < n by omega, show j < n by omega, dite_true]
    exact ((((hc ⟨j + 1, by omega⟩).mul (hc ⟨j, by omega⟩)).mul hcme).mul
      (((hce ⟨j + 1, by omega⟩).inv₀ (hce0 _)).pow 2)).mul hcse
  simp_rw [gibbsDensity_eq_product]
  apply Continuous.mul
  · exact ((continuous_const.div hd hd0).mul
      (continuous_finsetProd _ (fun i _ => hψtop ⟨n - 1, by omega⟩ i)))
  · unfold gibbsInteractionProduct
    exact continuous_finsetProd _ (fun j hj => hlayer j (Finset.mem_range.mp hj))



theorem measurable_gibbsDensity_indicator {n : ℕ} (hn : 0 < n)
    (D : DiffusionFamily) (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    (hzero : D.IsAdmissibleAt 0) (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    (rate : Row n) (hrate : StrictMono rate) (hr0 : ∀ i, 0 ≤ rate i)
    (hrD : ∀ i, D.IsAdmissibleAt (rate i)) :
    Measurable ({x : HalfArray n | InHalfArray x}.indicator
      (fun x => ENNReal.ofReal (gibbsDensity hn D.a D.b D.eigenfunction rate x))) := by
  classical
  have hc := continuous_gibbsDensity_on_carrier hn D hI hcoef hzero hentrance rate hrate hr0 hrD
  have hh := hc.measurable.ennreal_ofReal.dite (g := fun _ => (0 : ℝ≥0∞))
    measurable_const (measurableSet_InHalfArray n)
  have heq : {x : HalfArray n | InHalfArray x}.indicator
      (fun x => ENNReal.ofReal (gibbsDensity hn D.a D.b D.eigenfunction rate x)) =
      (fun x : HalfArray n => if hx : InHalfArray x then
        ENNReal.ofReal (gibbsDensity hn D.a D.b D.eigenfunction rate x) else 0) := by
    funext x
    by_cases hx : InHalfArray x
    · rw [Set.indicator_of_mem (show x ∈ {x : HalfArray n | InHalfArray x} from hx)]
      simp only [dite_eq_ite, ite_eq_left hx]
    · rw [Set.indicator_of_notMem (show x ∉ {x : HalfArray n | InHalfArray x} from hx)]
      simp only [dite_eq_ite, ite_eq_right hx]
  rw [heq]
  exact hh


end
end MatrixBMDrift
