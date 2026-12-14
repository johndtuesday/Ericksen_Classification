import AppendixJ.ThirdArc
import AppendixJ.ThirdMatch35

namespace Ericksen.AppendixJ.Third
open MvPolynomial Jet Section Pivot Normal Quadratic Transverse
noncomputable section
set_option maxHeartbeats 18000000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 380000
local notation "P" => Poly 17
local notation "V" => Fin 17 → ℂ
variable {s u m p a : ℂ}

variable {s u : ℝ}

theorem actual35 (c : Chart s u a) (x t : ℂ) :
    (Polar.readings c).cube x (2*a*t) 1 =
      (Balance.binary (gap s u) (ratio s u) a 1).value x (2*a*t) := by
  rw [extract c,← match35 (factors c)]
  simp [cubicIndices, selected, Polar.w, Fin.sum_univ_succ, Polar.corrections, residual35, read35
    (Pencil.coordinates c)]

end
end Ericksen.AppendixJ.Third
