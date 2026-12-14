import PaperQuadratic
import AppendixJ.PencilBound

namespace Ericksen.AppendixJ.Integration
open Frame Compatibility MvPolynomial Local
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000

/-- The ordinary chart needs only the cubic comparison. -/
theorem paper_pencil_dimension {d : Vec 3} (pos : ∀ i, 0 < d i)
    (lo : d 2 < d 1) (hi : d 1 < d 0)
    (det : Jet.identities (d 2 / d 1) (d 0 / d 1)) (data : Pencil.AllChecksC) :
    DimensionBound d :=
  paper_quadratic_dimension pos lo hi det (Pencil.previous data)

theorem ordered_dimension_from_pencil
    (det : ∀ s u : ℝ, 0 < s → s < 1 → 1 < u → Jet.identities s u)
    (data : Pencil.AllChecksC) :
    ∀ d : Vec 3, (∀ i, 0 < d i) → d 2 < d 1 → d 1 < d 0 → (∏ i, d i) = 1 → DimensionBound d :=
  ordered_dimension_from_quadratics det (Pencil.previous data)

end Ericksen.AppendixJ.Integration
