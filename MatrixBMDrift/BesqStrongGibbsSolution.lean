module

public import MatrixBMDrift.Section4StrongBesqArrayExistence
public import MatrixBMDrift.Section4BesqUniqueness
public import MatrixBMDrift.BesqGibbsInitialization

/-! Strong existence and position uniqueness for the original BESQ
Gibbs array and supplied Brownian family. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory

namespace MatrixBMDrift



theorem besqStrongGibbsSolution {Ω : Type*} [MeasurableSpace Ω] (n : ℕ) :
    besqStrongGibbsSolutionStatement n (Ω := Ω) := by
  intro hn δ μ hδ hμ M hMprob hM
  dsimp only
  let : IsProbabilityMeasure M := hMprob
  obtain ⟨hGibbs,hTop⟩ := besqGibbs_isProbabilityMeasure_and_top_marginal hn δ hδ μ hμ M hM
  refine ⟨hGibbs,hTop,?_⟩
  intro P Z W hP hZ hW hB hInd hFresh hInit
  let : IsProbabilityMeasure P := hP
  let ν := δ/2-1
  have hν : 0 ≤ ν := by dsimp [ν]; linarith
  have hdim : 2*(ν+1) = δ := by dsimp [ν]; ring
  let rate : Row n := fun i => μ.val i / 2
  let parameter := gibbsParameterExtension rate
  have hparam : gibbsRatePrefix parameter n = rate := gibbsRatePrefix_parameterExtension rate
  have hrate : StrictMono (gibbsRatePrefix parameter n) := by
    rw [hparam]
    exact hμ.div_const (by norm_num)
  have hr0 (i : Fin n) : 0 ≤ parameter i.val := by
    change 0 ≤ gibbsRatePrefix parameter n i
    rw [hparam]
    exact div_nonneg (μ.property.1 i) (by norm_num)
  obtain ⟨D,hI,ha,hb,hp,hψ,hD⟩ := exists_besq_admissibleInteriorDiffusionFamily δ hδ
  have hb' : D.b = fun _ => 2*(ν+1) := by rw [hdim]; exact hb
  have hentrance : EntranceZeroNaturalInfinity D.a D.b := by
    rw [ha,hb']
    exact entranceZeroNaturalInfinity_bessel hν
  have hInit' : P.map Z = gibbsLaw hn D.a D.b D.eigenfunction
      (gibbsRatePrefix parameter n) M := by
    rw [ha,hb,hψ,hparam]
    exact hInit
  obtain ⟨X,LP,UP,hX0,hRef⟩ := exists_section4StrongBesq_original_array hn hν D
    hI hD.1 (hD.2 0 le_rfl) hentrance ha hb' hp hψ parameter hrate hr0 (fun i => hD.2 _ (hr0 i))
    P Z W hZ hW hB hInd hFresh M hM hInit'
  refine ⟨X,LP,UP,hX0,?_,?_⟩
  · simpa only [hdim,hparam] using hRef
  · intro Y L U hY0 hYRef
    have hYRef' :
        IsReflectedHalfArray P Y W L U (fun z => 2*z)
          (levelDrift (fun z => 2*z) (fun _ => 2*(ν+1)) (besselPhi ν)
            (gibbsRatePrefix parameter n)) := by
      rw [hdim,hparam]
      exact hYRef
    have hSame : X 0 =ᵐ[P] Y 0 := by
      rw [hX0]
      exact Filter.EventuallyEq.symm hY0
    exact wideBesq_supplied_array_pathwise_unique hn hν parameter hr0 hRef hYRef' hSame

end MatrixBMDrift
