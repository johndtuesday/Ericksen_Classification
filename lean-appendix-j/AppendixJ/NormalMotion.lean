import AppendixJ.NormalEnd
import AppendixJ.NormalSeed

namespace Ericksen.AppendixJ.Normal
open MvPolynomial Jet Section Pivot
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 240000
local notation "P" => MvPolynomial (Fin 17) ℂ
local notation "D3" => Fin 3 → ℂ
local notation "V" => Fin 17 → ℂ

def move (s u a : ℂ) (z : V) (i : Fin 3) :=
  turn s u a z i (terminalLin s u a z i)

def offset (s u a : ℂ) (z : V) :=
  profile a (gap s u) (Pivot.scale s u) (ratio s u) u z 1 - 8*a*gap s u*z 4

variable {s u a : ℂ} (spec : Angle.Simple s u) (f : Force s u a) (z : V)
include spec f

theorem last_lin (i : Fin 3) (hi : i = 0 ∨ i = 1) :
    varC a z ∘ lastField (metric s u) bx qx tx i = terminalLin s u a z i := by
  funext k
  rcases hi with rfl|rfl <;> fin_cases k
  · exact end00 spec f z
  · exact end01 spec f z
  · exact end10 spec f z
  · exact end11 spec f z

theorem differentiate {p : P} {n : ℂ} (grade : dilation p = n • p)
    (i : Fin 3) (hi : i = 0 ∨ i = 1) :
    varC a z (spatial (metric s u) i p) =
      rate a i * n * varC a z p + varC a (move s u a z i) p := by
  rw [(split_radial a z (along f i) grade).2]
  change _ + varC a (transverse a _ (flow _ _ (lastField (metric s u) bx qx tx i)) z) p = _
  rw [flow_turn spec f,last_lin spec f z i hi]
  rfl

omit spec in
theorem base79 :
    atC a (spatial (metric s u) 0 (condition s u 0)) = 0 := by
  rw [(split_radial a 0 (along f 0) (grade_first s u)).1,condition_base f 0 (by simp),mul_zero]

theorem variation79 :
    varC a z (spatial (metric s u) 0 (condition s u 0)) =
      4 * offset s u a z + offset s u a (move s u a z 0) := by
  rw [differentiate spec f z (grade_first _ _) 0 (by simp),row7 spec f,row7 spec f]
  simp only [rate,Matrix.cons_val_zero,one_mul,offset]

omit spec in
theorem base52 : atC a (defect (metric s u) 0 1 (tx 0)) = 0 := by
  rw [defect,map_sub,map_sub,dir_t,dir_t,(split_radial a 0 (along f 0) (grade_last _ 1 0)).1,
    (split_radial a 0 (along f 1) (grade_last _ 0 0)).1]
  simp [last_base f,dir_t]

theorem variation52 :
    varC a z (defect (metric s u) 0 1 (tx 0)) =
      (4 * terminalLin s u a z 1 0 + terminalLin s u a (move s u a z 0) 1 0) -
      (-a * 4 * terminalLin s u a z 0 0 + terminalLin s u a (move s u a z 1) 0 0) -
      (a * terminalLin s u a z 0 0 + terminalLin s u a z 1 0) := by
  rw [defect,map_sub,map_sub,dir_t,dir_t,differentiate spec f z (grade_last _ 1 0) 0 (by simp),
    differentiate spec f z (grade_last _ 0 0) 1 (by simp)]
  simp only [Fin.sum_univ_three,dir_t,map_add,var_mul,last_base f,mul_zero,add_zero,
    labelCoeff,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    end00 spec f,end10 spec f]
  simp [rate,bx,at_X,cylinderPoint,cylinderPolynomials,end00 spec f,end10 spec f]

end
end Ericksen.AppendixJ.Normal
