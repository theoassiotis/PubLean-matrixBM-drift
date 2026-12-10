module

public import MatrixBMDrift.Section5DegenerateProjectionsMain
public import MatrixBMDrift.Section5DegenerateDensities
public import MatrixBMDrift.HalfArrayGibbsIdentification

/-! The unperturbed alternating links on the literal array row carriers.
The fallback rows only specify values outside the strict positive chamber.
Inside that chamber these are precisely the normalized links (44),(45). -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw
open ContinuousPathHorizon

namespace MatrixBMDrift

/-- A fixed strict positive row used only outside the physical state space. -/
def degenerateArraySeed (n : ℕ) : interiorStrictChamber (Ioi 0) n :=
  ⟨fun i => (i.val : ℝ)+1, by
    rw [← positiveChamber_eq_interiorStrictChamber]
    constructor
    · intro i; change (0 : ℝ) < (i.val : ℝ)+1; positivity
    · intro i j hij
      change (i.val : ℝ)+1 < (j.val : ℝ)+1
      have hh : (i.val : ℝ) < (j.val : ℝ) := by exact_mod_cast hij
      linarith⟩

def degenerateArrayRetraction (n : ℕ) : Row n → interiorStrictChamber (Ioi 0) n :=
  observationIn (degenerateArraySeed n) id

theorem measurable_degenerateArrayRetraction (n : ℕ) :
    Measurable (degenerateArrayRetraction n) :=
  measurable_observationIn (isOpen_interiorStrictChamber isOpen_Ioi n).measurableSet
    (degenerateArraySeed n) measurable_id

@[simp] theorem degenerateArrayRetraction_coe {n : ℕ}
    (x : interiorStrictChamber (Ioi 0) n) : degenerateArrayRetraction n x.val = x := by
  apply Subtype.ext
  exact observationIn_coe_of_mem (degenerateArraySeed n) id x.val x.property

/-- The equal-size link projected to its original lower row. -/
def degenerateArraySameLink (a b : ℝ → ℝ) (m : ℕ) :
    Kernel (Row (m+1)) (Row (m+1)) :=
  ((degenerateEqualLink a b m).map
    (fun z => (liveYProjection z).val)).comap
      (degenerateArrayRetraction (m+1)) (measurable_degenerateArrayRetraction (m+1))

/-- The unequal-size link projected to its original lower row. -/
def degenerateArrayGrowLink (a b : ℝ → ℝ) (m : ℕ) :
    Kernel (Row (m+2)) (Row (m+1)) :=
  ((degenerateUnequalLink a b m).map
    (fun z => (liveYProjection z).val)).comap
      (degenerateArrayRetraction (m+2)) (measurable_degenerateArrayRetraction (m+2))

theorem degenerateArraySameLink_markov {a b : ℝ → ℝ}
    (R : ScalarDiffusionRegularOn a b (Ioi 0))
    (hE : EntranceZeroNaturalInfinity a b) (m : ℕ) :
    IsMarkovKernel (degenerateArraySameLink a b m) := by
  letI := degenerateEqualLink_markov R hE m
  unfold degenerateArraySameLink
  letI : IsMarkovKernel ((degenerateEqualLink a b m).map
      (fun z => (liveYProjection z).val)) := Kernel.IsMarkovKernel.map
    (degenerateEqualLink a b m) (show Measurable (fun z : DegenerateEqualPair m =>
      (liveYProjection z).val) from measurable_subtype_coe.comp measurable_liveYProjection)
  infer_instance

theorem degenerateArrayGrowLink_markov {a b : ℝ → ℝ}
    (R : ScalarDiffusionRegularOn a b (Ioi 0))
    (hE : EntranceZeroNaturalInfinity a b) (m : ℕ) :
    IsMarkovKernel (degenerateArrayGrowLink a b m) := by
  letI := degenerateUnequalLink_markov R hE m
  unfold degenerateArrayGrowLink
  letI : IsMarkovKernel ((degenerateUnequalLink a b m).map
      (fun z => (liveYProjection z).val)) := Kernel.IsMarkovKernel.map
    (degenerateUnequalLink a b m) (show Measurable (fun z : DegenerateUnequalPair m =>
      (liveYProjection z).val) from measurable_subtype_coe.comp measurable_liveYProjection)
  infer_instance

@[simp] theorem degenerateArraySameLink_coe (a b : ℝ → ℝ) (m : ℕ)
    (x : interiorStrictChamber (Ioi 0) (m+1)) :
    degenerateArraySameLink a b m x.val =
      ((degenerateEqualLink a b m) x).map (fun z => (liveYProjection z).val) := by
  rw [degenerateArraySameLink, Kernel.comap_apply, degenerateArrayRetraction_coe]
  exact Kernel.map_apply _ (measurable_subtype_coe.comp measurable_liveYProjection) _

@[simp] theorem degenerateArrayGrowLink_coe (a b : ℝ → ℝ) (m : ℕ)
    (x : interiorStrictChamber (Ioi 0) (m+2)) :
    degenerateArrayGrowLink a b m x.val =
      ((degenerateUnequalLink a b m) x).map (fun z => (liveYProjection z).val) := by
  rw [degenerateArrayGrowLink, Kernel.comap_apply, degenerateArrayRetraction_coe]
  exact Kernel.map_apply _ (measurable_subtype_coe.comp measurable_liveYProjection) _

def degenerateArrayPrimalSemigroup {a b : ℝ → ℝ}
    (R : ScalarDiffusionRegularOn a b (Ioi 0))
    (hE : EntranceZeroNaturalInfinity a b) (m : ℕ) : MarkovSemigroup (Row (m+1)) :=
  (degeneratePrimalSemigroup R hE m).extendThrough Subtype.val
    (degenerateArrayRetraction (m+1)) measurable_subtype_coe
    (measurable_degenerateArrayRetraction (m+1)) (fun _ => degenerateArrayRetraction_coe _)

def degenerateArrayDualSemigroup {a b : ℝ → ℝ}
    (R : ScalarDiffusionRegularOn a b (Ioi 0))
    (hE : EntranceZeroNaturalInfinity a b) (m : ℕ) : MarkovSemigroup (Row (m+1)) :=
  (degenerateDualSemigroup R hE m).extendThrough Subtype.val
    (degenerateArrayRetraction (m+1)) measurable_subtype_coe
    (measurable_degenerateArrayRetraction (m+1)) (fun _ => degenerateArrayRetraction_coe _)

section Kernel
variable {a b : ℝ → ℝ} (R : ScalarDiffusionRegularOn a b (Ioi 0))
    (hE : EntranceZeroNaturalInfinity a b)

/-- The complete normalized product of (44),(45), retaining the top row. -/
def degenerateArrayGibbsKernel {n : ℕ} (hn : 0 < n) : Kernel (Row n) (HalfArray n) :=
  letI : ∀ m, IsMarkovKernel (degenerateArraySameLink a b m) :=
    degenerateArraySameLink_markov R hE
  letI : ∀ m, IsMarkovKernel (degenerateArrayGrowLink a b m) :=
    degenerateArrayGrowLink_markov R hE
  alternatingHalfArrayKernel hn (degenerateArraySameLink a b) (degenerateArrayGrowLink a b)

instance degenerateArrayGibbsKernel_markov {n : ℕ} (hn : 0 < n) :
    IsMarkovKernel (degenerateArrayGibbsKernel R hE hn) := by
  letI : ∀ m, IsMarkovKernel (degenerateArraySameLink a b m) :=
    degenerateArraySameLink_markov R hE
  letI : ∀ m, IsMarkovKernel (degenerateArrayGrowLink a b m) :=
    degenerateArrayGrowLink_markov R hE
  unfold degenerateArrayGibbsKernel
  infer_instance

/-- The unperturbed Gibbs law initialized by an arbitrary top distribution. -/
def degenerateArrayGibbsLaw {n : ℕ} (hn : 0 < n) (M : Measure (Row n)) :
    Measure (HalfArray n) := degenerateArrayGibbsKernel R hE hn ∘ₘ M

end Kernel
end MatrixBMDrift
