import AppendixJ.FlashChecks
import AppendixJ.FlashReconstruct

namespace Ericksen.AppendixJ.Collision
open MvPolynomial Jet Section Radix
noncomputable section
set_option maxHeartbeats 12000000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 280000

variable {s u : ℝ} {a : ℂ}
open Axial (source298 PivotGraph pull extend)

def polynomial (H : PivotGraph s u a) :=
  pull (extend H) source298 (difference a source298.index)

theorem slice_value (b : Place s u a) (H : PivotGraph s u a)
    (e : expanded = equation 298) (y z : Axial.Y)
    (x : Fin 17 → Coeffs) (v : Axial.Terms)
    (hz : ∀ i, Represents a (freeVars y) (x i) (shift a (line a z) i))
    (hv : Axial.read a (Axial.monomial y) v = expected a z) (ok : examine x v = true) :
    Polar.sample 2 z (polynomial H) = expected a z := by
  obtain ⟨c,d,f⟩ := line_cuts a z
  have hi := order_two b source298 noLinear298
  rw [polynomial,pull,Polar.sample_scale,Axial.coefficient H (by decide) (line_works b ready z) hi,
    ← hv]
  apply comparison b.toRegular hz c d f
  unfold examine at ok
  rw [e] at ok
  exact ok

end
end Ericksen.AppendixJ.Collision
