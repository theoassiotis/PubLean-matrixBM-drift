module

public import InfiniteDyson.RestartSkorohodIntegrationLabelled
public import InfiniteDyson.RestartCoupledAssembly

/-! Actual closed spatial truncations and their finite Dyson laws for
the criterion of Assiotis–Li v1 Proposition 6.9. -/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace InfiniteDyson
noncomputable section

/-- An actual finite-law family on integer closed restrictions. The
finite laws and natural parameters are constructed below. -/
structure RestartClosedFamily (ξ : Configuration) {b : ℝ} (v : ExtendedInitial b) where
  offset : ℕ
  offset_gt : b < (offset : ℝ)
  parameter : ℕ → ExtendedInitial b
  natural : ∀ n, NaturalData
    (ξ.restrict (Icc (-((n + offset : ℕ) : ℝ)) ((n + offset : ℕ) : ℝ)) measurableSet_Icc)
    (parameter n)
  converges : ExtendedInitial.Converges parameter v
  law : ℕ → ConfigurationLaw
  finite : ∀ n, FiniteDysonLaw
    (ξ.restrict (Icc (-((n + offset : ℕ) : ℝ)) ((n + offset : ℕ) : ℝ)) measurableSet_Icc)
    (law n)
  determinantal : ∀ n, Determinantal (Ioi 0) (law n) (extendedKernel (parameter n))

def RestartClosedFamily.initial {ξ : Configuration} {b : ℝ} {v : ExtendedInitial b}
    (F : RestartClosedFamily ξ v) (n : ℕ) : Configuration :=
  ξ.restrict (Icc (-((n + F.offset : ℕ) : ℝ)) ((n + F.offset : ℕ) : ℝ)) measurableSet_Icc

/-- Lemma 6.2 and the checked finite determinantal construction supply the
whole actual closed-truncation family from the original natural datum. -/
theorem exists_restartClosedFamily {ξ : Configuration} {b : ℝ} {v : ExtendedInitial b}
    (hv : NaturalData ξ v) : Nonempty (RestartClosedFamily ξ v) := by
  obtain ⟨k, hk⟩ := exists_nat_gt b
  have hbig (n : ℕ) : b < ((n + k : ℕ) : ℝ) :=
    hk.trans_le (by exact_mod_cast Nat.le_add_left k n)
  obtain ⟨u, hu, hlim⟩ := hv.exists_closedTruncations_natural_and_converge
    (tendsto_add_atTop_nat k) hbig
  let ζ (n : ℕ) := ξ.restrict (Icc (-((n + k : ℕ) : ℝ)) ((n + k : ℕ) : ℝ)) measurableSet_Icc
  have hfin (n : ℕ) : IsFiniteMeasure (ζ n).mass := by
    letI : IsLocallyFiniteMeasure ξ.mass := ξ.locallyFinite
    refine ⟨?_⟩
    change (ξ.mass.restrict (Icc (-((n + k : ℕ) : ℝ)) ((n + k : ℕ) : ℝ))) univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact isCompact_Icc.measure_lt_top
  have hP (n : ℕ) := finiteNaturalDysonKernelInput (u n) (ζ n) (hu n) (hfin n)
  choose P hP hD using hP
  refine ⟨⟨k, hk, u, hu, hlim, P, hP, ?_⟩⟩
  intro n
  simpa only [(hu n).times_eq_positive] using hD n

/-- A fixed choice of representatives of the actual finite closed laws.
All uses below depend on their checked positive-time laws. -/
def restartClosedFamily {ξ : Configuration} {b : ℝ} {v : ExtendedInitial b}
    (hv : NaturalData ξ v) : RestartClosedFamily ξ v :=
  Classical.choice (exists_restartClosedFamily hv)

def RestartClosedFamily.laws {ξ : Configuration} {b : ℝ} {v : ExtendedInitial b}
    (F : RestartClosedFamily ξ v) (P : ConfigurationLaw) : Option ℕ → ConfigurationLaw
  | none => P
  | some n => F.law n

def RestartClosedFamily.kernels {ξ : Configuration} {b : ℝ} {v : ExtendedInitial b}
    (F : RestartClosedFamily ξ v) : Option ℕ → CorrelationKernel
  | none => extendedKernel v
  | some n => extendedKernel (F.parameter n)

theorem RestartClosedFamily.simple {ξ : Configuration} {b : ℝ} {v : ExtendedInitial b}
    (F : RestartClosedFamily ξ v) (hξ : ξ.Simple) (n : ℕ) : (F.initial n).Simple :=
  Configuration.restrict_simple hξ measurableSet_Icc

/-- A(i) and finite determinantal uniqueness identify the convergence of
these actual finite SDE laws to the representative with its initial value fixed. -/
theorem RestartClosedFamily.marginalsConverge
    {Xi : DysonFamily} (hXi : TheoremAConstruction Xi)
    {ξ : Configuration} {b : ℝ} {v : ExtendedInitial b} (hv : NaturalData ξ v)
    (F : RestartClosedFamily ξ v) :
    MarginalsConverge atTop (Ioi 0) F.law (Xi.withInitial b v) := by
  have hBase := ((hXi.withInitial b hv.1.1 v).2.2.2 F.parameter F.converges).2
  rw [hv.times_eq_positive] at hBase
  have heq (n : ℕ) : SameLawOn (Ioi 0) (Xi.withInitial b (F.parameter n)) (F.law n) := by
    have hd := (hXi.withInitial b hv.1.1 (F.parameter n)).1
    rw [(F.natural n).times_eq_positive] at hd
    exact hd.sameLawOn (F.determinantal n)
  intro J hJ φ
  have he (n : ℕ) := heq n J hJ
  simpa only [he] using hBase J hJ φ

end
end InfiniteDyson
