import AppendixJ.ThirdArc
import AppendixJ.ThirdMatch192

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

theorem actual192 (c : Chart s u a) (x t : ℂ) :
    (Polar.readings c).cube x (2*a*t) 5 =
      (Balance.binary (gap s u) (ratio s u) a 5).value x (2*a*t) := by
  rw [extract c,← match192 (factors c)]
  simp [cubicIndices, selected, Polar.w, Fin.sum_univ_succ, Polar.corrections, residual192, read192
    (Pencil.coordinates c), read0 (Pencil.coordinates c), read7 (Pencil.coordinates c), read52
    (Pencil.coordinates c), read79 (Pencil.coordinates c)]

end
end Ericksen.AppendixJ.Third
