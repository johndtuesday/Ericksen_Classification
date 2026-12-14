import AppendixJ.MinusMixed
import AppendixJ.MinusLower
import AppendixJ.MinusSeed
import AppendixJ.PencilLinear

namespace Ericksen.AppendixJ.Ends
open MvPolynomial Jet Section Pivot Normal Quadratic
noncomputable section
set_option maxHeartbeats 16000000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 300000
local notation "P" => MvPolynomial (Fin 17) ℂ
local notation "V" => Fin 17 → ℂ

/-- The fifth pivot is regular at a = 0. No division by the angle occurs. -/
def v55 (a m p : ℂ) (z : V) : ℂ :=
  -2*(p+1)*(3*p*a^2+1)/p*z 13 -
    4*m*(p+1)*(p*a^2-1)/(p*(m+1))*((p*a^2+1)*z 8+2*a*z 5)

variable {s u a : ℂ} (spec : Angle.Simple s u)
include spec

theorem pivot55 (a : ℂ) :
    atC a (Minus.source s u 55) = 0 ∧
    ∀ z, varC a z (Minus.source s u 55) = v55 a (gap s u) (ratio s u) z := by
  have f := Normal.forcing spec a
  have d := Minus.coordinates spec
  change atC a (defect (metric s u) 0 2 (tx 1)) = 0 ∧
    ∀ z, varC a z (defect (metric s u) 0 2 (tx 1)) = _
  constructor
  · rw [defect,map_sub,map_sub,dir_t,dir_t,(split_radial a 0 (along f 0) (grade_last _ 2 1)).1,
      (split_radial a 0 (along f 2) (grade_last _ 0 1)).1]
    simp [last_base f,dir_t]
  intro z
  rw [defect,map_sub,map_sub,dir_t,dir_t,
    (split_radial a z (along f 0) (grade_last _ 2 1)).2,
    (split_radial a z (along f 2) (grade_last _ 0 1)).2,shift_eq spec,shift_eq spec]
  simp only [Fin.sum_univ_three,dir_t,map_add,var_mul,last_base f,mul_zero,add_zero,
    labelCoeff,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Pencil.read_v21 d a,end01 spec f]
  have ne := sub_ne_zero.mpr spec.su
  have sn := sub_ne_zero.mpr spec.s1
  have un := sub_ne_zero.mpr spec.u1
  have nu := sub_ne_zero.mpr spec.u1.symm
  simp [rate,base_b,cylinderPoint,cylinderPolynomials,Pencil.v21,terminalLin,shift,turn,
    bracketLin,gradientLin,last21 spec,v55,weight_value,Pivot.scale,gap,ratio]
  rw [show (u-1)/(s-u)+1 = (s-1)/(s-u) by field_simp]
  field_simp (config := {maxDischargeDepth := 60}) [ne,sn,un,nu,spec.s0,spec.u0]
  generalize eq1 : s - u = g
  generalize eq2 : u - 1 = b
  have rs : s = g + (b + 1) := by linear_combination eq1 + eq2
  have ru : u = b + 1 := by linear_combination eq2
  try simp only [rs,ru]
  ring

theorem central55 (z : V) :
    varC 0 z (Minus.source s u 55) = 4*u/s*(z 8 - Pivot.scale s u/2*z 13) := by
  rw [(pivot55 spec 0).2]
  have d := Minus.coordinates spec
  have h (m p : ℂ) (hm : m ≠ 0) (hp : p ≠ 0) (hj : m+1 ≠ 0) :
      v55 0 m p z = 4*((p+1)/(m+1))/(p/m)*(z 8 - (m+1)/m/2*z 13) := by
    simp only [v55]
    field_simp
    ring
  rw [h _ _ d.hm d.hp d.jm,← d.eu,← d.es,← d.eh]

end
end Ericksen.AppendixJ.Ends
