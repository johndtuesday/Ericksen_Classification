import AppendixJ.FlashCorrections
import AppendixJ.FlashFast
import AppendixJ.FlashCircuit

namespace Ericksen.AppendixJ.Collision
open MvPolynomial Jet Section Radix
noncomputable section
set_option maxHeartbeats 40000000
set_option maxRecDepth 32000
set_option synthInstance.maxHeartbeats 260000
variable {s u : ℝ} {a : ℂ}

theorem expanded2 :
    restricted (expanded.sub (adjust (corrections 298))) Axial.source298 = true := by
  simp only [restricted,← Fast.run_eq]
  decide +kernel

end
end Ericksen.AppendixJ.Collision
