import PaperJet
import AppendixJ.JetBound

namespace Ericksen.AppendixJ.Integration
open Frame Compatibility MvPolynomial Local
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000

/-- A fixed-spectrum implication on the original paper ideal. The
cylinder calculations can be carried out on the finite polynomial
system, independently of the differential closure. -/
theorem paper_finite_dimension {d : Vec 3} (pos : ∀ i, 0 < d i)
    (lo : d 2 < d 1) (hi : d 1 < d 0)
    (det : Jet.identities (d 2 / d 1) (d 0 / d 1)) (tests : Jet.finiteTests) :
    DimensionBound d := by
  obtain ⟨a,b,c⟩ := ordered_ruler pos lo hi
  exact Jet.finite_dimension (circuit_data d (paper_coverage pos lo hi)) a b c
    (paper_coframe (ordered_simple pos lo hi)) det tests

/-- The two remaining inputs refer to the explicit 56-row Jacobian
and to local tests on the explicit 700-row system. -/
theorem ordered_dimension_from_finite
    (det : ∀ s u : ℝ, 0 < s → s < 1 → 1 < u → Jet.identities s u)
    (tests : Jet.finiteTests) :
    ∀ d : Vec 3, (∀ i, 0 < d i) → d 2 < d 1 → d 1 < d 0 → (∏ i, d i) = 1 → DimensionBound d := by
  intro d pos lo hi _
  obtain ⟨a,b,c⟩ := ordered_ruler pos lo hi
  exact paper_finite_dimension pos lo hi (det _ _ b c a) tests

end Ericksen.AppendixJ.Integration
