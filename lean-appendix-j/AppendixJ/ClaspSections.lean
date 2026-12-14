import AppendixJ.ExactTasks
import AppendixJ.UnmixSections
import AppendixJ.RadixMinors
import AppendixJ.AxialBound
import AppendixJ.JetBound

namespace Ericksen.AppendixJ.Contact
open MvPolynomial Jet Section Radix
noncomputable section
set_option maxHeartbeats 60000000
set_option maxRecDepth 45000
set_option synthInstance.maxHeartbeats 280000
variable {s u : ℝ} {a : ℂ}

/-- On the negative branch the two sections have already been compared.
The endpoints are available in every order. On the positive branch we
use the binary test, including at the zeros of the old denominators. -/
theorem all_sections (h : Axial.Task) : Exact.Tasks := by
  intro s u hs hu s1 u1 su
  refine ⟨Unmixed.sections (Angle.of_real hs hu s1 u1 su),?_⟩
  intro a eq ua
  exact Or.inl (Axial.positive_collision h hu u1 eq ua)

/-- An arbitrary invariant ideal in the seventeen coordinates. It is
enough to supply the three fields and the coframe at its nonzero points.
No rank, determinant, or section comparison is a further hypothesis. -/
theorem dimension_from_tests (tests : Jet.finiteTests)
    {W : Ideal (Poly 17)} {B : Matrix (Fin 17) (Fin 3) (Poly 17)}
    (H : InvariantData W B) (hs : 1 < s) (hu : 0 < u) (lo : u < 1)
    (co : ∀ x ∈ zeroLocus W, x ≠ 0 → SpatialCoframe s u x (B.map (eval x))) :
    Algebra.trdeg ℂ (Poly 17 ⧸ W) ≤ 3 :=
  Jet.finite_dimension H hs hu lo co (Radix.identities hu lo hs) tests

end
end Ericksen.AppendixJ.Contact
