import AppendixJ.RadixDomain
import AppendixJ.RadixMasks
import AppendixJ.BalanceCharacters

namespace Ericksen.AppendixJ.Radix
open Balance
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

def character (v w : ℂ) (i : Fin 4) := ![1,v,w,v*w] i

theorem read_twist {h : ℝ} {v w : ℂ} (hv : v^2 = (h:ℂ)-1)
    (hw : w^2 = -(h:ℂ)) (u : ℝ) (i : Fin 4) (p : Four) :
    read4 h u v w (twist i p) = character v w i * read4 h u v w p := by
  fin_cases i <;> simp [twist,character,read_v _ _ _ _ hv,read_w _ _ _ _ hw,mul_assoc]

theorem off_row (v w : ℂ) (i : Fin 14) : character v w (rowOff i) = rowOffSign v w i := by
  fin_cases i <;> rfl
theorem off_col (v w : ℂ) (i : Fin 14) : character v w (colOff i) = colOffSign v w i := by
  fin_cases i <;> rfl
theorem on_row (v w : ℂ) (i : Fin 14) : character v w (rowOn i) = rowOnSign v w i := by
  fin_cases i <;> rfl
theorem on_col (v w : ℂ) (i : Fin 14) : character v w (colOn i) = colOnSign v w i := by
  fin_cases i <;> rfl

theorem off_scale {s h u : ℝ} (ok : Domain s h u) (i : Fin 14) :
    val h u (scaleOff i) = (offScale s h u i : ℂ) := by
  fin_cases i <;> simp [scaleOff,offScale,ok.eq]

theorem on_scale (h u : ℝ) (i : Fin 14) :
    val h u (scaleOn i) = (onScale u i : ℂ) := by
  fin_cases i <;> simp [scaleOn,onScale]

end
end Ericksen.AppendixJ.Radix
