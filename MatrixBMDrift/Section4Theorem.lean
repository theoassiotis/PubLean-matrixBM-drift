module

public import MatrixBMDrift.Section4GeneralStrongGibbs
public import MatrixBMDrift.Section4GeneralSuppliedLaws

/-! The general alternating diffusion array of Proposition 4.17. -/

@[expose] public section

open MeasureTheory

namespace MatrixBMDrift



theorem section4 {Ω : Type*} [MeasurableSpace Ω] (n : ℕ) :
    section4Statement (Ω := Ω) n := by
  intro hn D rate hI hcoef hzero hentrance hstrict hr0 hrD hYW dualP hdual M hMprob hM
  let : IsProbabilityMeasure M := hMprob
  refine ⟨gibbsLaw_isProbabilityMeasure hn D hI hcoef hzero hentrance rate hstrict hr0 hrD M hM,
    gibbsLaw_top_marginal hn D hI hcoef hzero hentrance rate hstrict hr0 hrD M hM,
    section4GeneralStrongGibbsSolution hn D rate hI hcoef hzero hentrance hstrict hr0 hrD hYW
      dualP hdual M hM, ?_⟩
  intro P X W Kplus Kminus hLaw hRef
  let : IsProbabilityMeasure P := hRef.1
  exact section4General_supplied_array_law_of_rate hn D hI hcoef hzero hentrance rate hstrict hr0 hrD
    hYW dualP hdual P X W Kplus Kminus hRef M hM hLaw

end MatrixBMDrift
