import AppendixJ.MinusScale
import AppendixJ.PencilLinear
import AppendixJ.MinusTerminal

namespace Ericksen.AppendixJ.Minus
open Quadratic MvPolynomial Jet Section Pivot Normal
noncomputable section
set_option maxHeartbeats 14000000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 300000
local notation "P" => MvPolynomial (Fin 17) ℂ
local notation "V" => Fin 17 → ℂ
variable {s u a : ℂ}

def speed2 (a r : ℂ) (z : V) : V :=
  ![z 10,
    z 11,
    0,
    z 8*(a^2 + 1)/a,
    r*z 13/a^2,
    z 12,
    z 13,
    -z 5*(a^2 + 1),
    z 14,
    z 15,
    -a^2*z 8 - z 13 - z 8,
    (a^3*z 5 + a*z 5 - r*z 13)/a,
    z 13*(a^2 + 1)*(a^2 + r)/(2*a^3),
    z 16,
    -z 13*(a^2 + 1)*(a^2 + r)/(2*a^2),
    -(6*a^5*z 5 - a^4*z 13 + 2*a^4*z 8 + 6*a^3*z 5 - 7*a^2*r*z 13 + a^2*z 13 + 2*a^2*z 8 - r*z 13)/(2*a^2),
    -4*z 13*(a^2 + 1)]

theorem transform2 {m p : ℂ} (d : Pencil.Data s u m p) (nz : a ≠ 0)
    (cp : p = 1/a^2) (z : V) :
    shift s u a 2 z = speed2 a (a^2/m) z := by
  have mn := d.hm
  have jm := d.jm
  have en := sub_ne_zero.mpr d.spec.su
  have b : u-1 = m*(s-u) := by rw [← d.em,gap,div_mul_cancel₀ _ en]
  have g : s-1 = (m+1)*(s-u) := by linear_combination b
  have eq : a^2*s*u-a^2*s-s+u = 0 := by
    have w : a^2*s*(u-1) = s-u := by
      rw [b,d.es,cp]
      field_simp [mn,nz]
      ring
    linear_combination w
  funext j
  fin_cases j <;> simp [shift,speed2,turn,bracketLin,gradientLin,weight_value,rate,end20 d.spec,d.em,d.ep,Pencil.read_v21 d,tail20,Pencil.v21]
  all_goals try simp only [eq,b,g]
  all_goals generalize s-u = l at en ⊢
  all_goals try simp only [d.es,d.eu,cp]
  all_goals try field_simp (config := {maxDischargeDepth := 50}) [mn,jm,nz,en]
  all_goals ring

theorem speed2_eq (c : Domain s u a) (z : V) :
    shift s u a 2 z = speed2 a (radius s a) z := by
  have r : radius s a = a^2/gap s u := by
    apply (eq_div_iff c.data.hm).mpr
    rw [mul_comm, c.m]
    exact div_mul_cancel₀ _ c.units.scale
  rw [r]
  exact transform2 c.data c.nz c.p z

end
end Ericksen.AppendixJ.Minus
