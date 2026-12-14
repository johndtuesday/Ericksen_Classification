import AppendixJ.RadixEngine
import AppendixJ.CenterReversal
import AppendixJ.JetForcing

namespace Ericksen.AppendixJ.Radix
open Jet
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

variable {h u : ℝ} {v w : ℂ} (hv : v^2 = (h:ℂ)-1) (hw : w^2 = -(h:ℂ))
include hv hw

theorem read_head (u : ℝ) (i : Fin 9) (x : Four) :
    read4 h u v w (headMul i x) = centerHead v w i * read4 h u v w x := by
  fin_cases i <;> simp [headMul,centerHead,read_v _ _ _ _ hv,read_w _ _ _ _ hw,
    read_times,mul_assoc]

omit hv hw in
theorem bracket_entries (v w : ℂ) (p i : Fin 3) :
    labelCoeff (centerHead v w) (left p) (right p) i =
    centerHead v w (bracketIndex p i) := by
  fin_cases p <;> fin_cases i <;> rfl

theorem read_flow {n : ℕ} {Y : Fin 3 → Fin n → Four} {Z : Fin 3 → Fin n → ℂ} {m : ℂ}
    (q : ∀ i k, read4 h u v w (Y i k) = m * Z i k) (p k) :
    read4 h u v w (flow Y p k) = m * transport (centerHead v w) Z p k := by
  simp only [flow,read_plus,read_head hv hw,q,transport,Fin.sum_univ_three,bracket_entries]
  ring

end
end Ericksen.AppendixJ.Radix
