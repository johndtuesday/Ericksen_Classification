import PaperFinite
import AppendixJ.SectionTests

namespace Ericksen.AppendixJ.Integration
open Frame Compatibility MvPolynomial Local
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000

/-- Neither hypothesis quantifies over local rings or primes. -/
theorem paper_polynomial_dimension {d : Vec 3} (pos : ∀ i, 0 < d i)
    (lo : d 2 < d 1) (hi : d 1 < d 0)
    (det : Jet.identities (d 2 / d 1) (d 0 / d 1)) (data : Section.AllSpectra) :
    DimensionBound d :=
  paper_finite_dimension pos lo hi det (Section.finite_tests data)

theorem ordered_dimension_from_polynomials
    (det : ∀ s u : ℝ, 0 < s → s < 1 → 1 < u → Jet.identities s u)
    (data : Section.AllSpectra) :
    ∀ d : Vec 3, (∀ i, 0 < d i) → d 2 < d 1 → d 1 < d 0 → (∏ i, d i) = 1 → DimensionBound d :=
  ordered_dimension_from_finite det (Section.finite_tests data)

end Ericksen.AppendixJ.Integration
