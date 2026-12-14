import AppendixJ.NormalTurn
import AppendixJ.NormalEuler
import AppendixJ.NormalBracket

namespace Ericksen.AppendixJ.Normal
open MvPolynomial Jet Section Pivot
noncomputable section
set_option maxHeartbeats 5600000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 240000
local notation "P" => MvPolynomial (Fin 17) ℂ
local notation "D3" => Fin 3 → ℂ
local notation "V" => Fin 17 → ℂ
variable {s u : ℂ} (spec : Angle.Simple s u) (a : ℂ) (z : V)

def Force (s u a : ℂ) : Prop :=
  ∀ (z : V) (j : Fin 27), varC a z (forceAt (metric s u) bx qx j) = forceLin s u a z j

theorem euler_value {p : P} {c : ℂ} (e : dilation p = c • p) :
    varC a (fun i => wt i * cylinderPoint a i) p = c * atC a p := by
  have h := quotient_polynomial_chain (AlgHom.id ℂ P) dilation p
  simp only [AlgHom.id_apply,dil_X] at h
  rw [var_sum]
  rw [e] at h
  have h' := congrArg (atC a) h
  simpa only [map_smul,smul_eq_mul,map_sum,map_mul,at_X] using h'.symm

variable {a} (f : Force s u a)
include f

theorem force_base (k) : atC a (forceAt (metric s u) bx qx k) = forceBase a k := by
  have e := euler_value a (grade_r (metric s u) k)
  rw [f _ k] at e
  have h : forceLin s u a (fun i => wt i * cylinderPoint a i) k = 3 * forceBase a k := by
    fin_cases k <;> simp [weight_value,cylinderPoint,cylinderPolynomials,forceLin,forceBase]
    all_goals ring
  exact mul_left_cancel₀ (show (3:ℂ) ≠ 0 by norm_num) (e.symm.trans h)

theorem gradient_base (i k) :
    atC a (second (metric s u) bx qx tx i k) = gradientBase a i k := by
  fin_cases i <;> fin_cases k <;> simp [second,restore,force_base f,forceBase,tx,at_X,
    cylinderPoint,cylinderPolynomials,gradientBase]

include spec in
theorem gradient_lin (i k) :
    varC a z (second (metric s u) bx qx tx i k) = gradientLin s u a z i k := by
  have ne := sub_ne_zero.mpr spec.su
  have sn := sub_ne_zero.mpr spec.s1
  have un := sub_ne_zero.mpr spec.u1
  have nu := sub_ne_zero.mpr spec.u1.symm
  fin_cases i <;> fin_cases k <;> simp [second,restore,f z,forceLin,tx,var_X,gradientLin,
    metric_plus spec]
  all_goals try simp only [metric_ratio]
  all_goals try field_simp (config := {maxDischargeDepth := 30}) [ne,sn,un,nu,spec.s0,spec.u0]
  all_goals
    generalize eq1 : s - u = g
    generalize eq2 : u - 1 = b
    have rs : s = g + (b + 1) := by linear_combination eq1 + eq2
    have ru : u = b + 1 := by linear_combination eq2
    try simp only [rs,ru]
    ring

end
end Ericksen.AppendixJ.Normal
