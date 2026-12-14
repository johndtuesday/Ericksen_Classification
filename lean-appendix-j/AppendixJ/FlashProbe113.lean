import AppendixJ.FlashTree113
import AppendixJ.FlashCuts

namespace Ericksen.AppendixJ.Collision
open MvPolynomial Jet Section Radix
noncomputable section
set_option maxHeartbeats 40000000
set_option maxRecDepth 32000
set_option synthInstance.maxHeartbeats 260000
variable {s u : ℝ} {a : ℂ}

def probe113 (z : Fin 17 → Coeffs) (v : Axial.Terms) : Bool :=
  (((extract z (tree113.sub (adjust (corrections 113))) 2).scale
    ⟨Axial.source113.scale,0⟩).add (target v)).check

def terms113_01 : Axial.Terms := Axial.source113.quadratic.take 2

def terms113_02 : Axial.Terms := Axial.source113.quadratic.drop 2

def terms113_12 : Axial.Terms := Axial.source113.quadratic.drop 2 |>.take 2

end
end Ericksen.AppendixJ.Collision
