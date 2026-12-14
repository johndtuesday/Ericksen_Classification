import AppendixJ.MinusScale
import AppendixJ.QuadPass

namespace Ericksen.AppendixJ.Minus
open Quadratic MvPolynomial Jet Section Pivot Normal
noncomputable section
set_option maxHeartbeats 14000000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 300000
local notation "P" => MvPolynomial (Fin 17) ℂ
local notation "V" => Fin 17 → ℂ
variable {s u a : ℂ}

def speed0 (s u a r : ℂ) (z : V) : V :=
  ![(4*a^3*z 1 + 2*a^3*z 5 + 2*a^2*z 0 + a^2*z 13 - 2*a^2*z 8 + 2*a^2*z 9 + r*z 13)/(2*a^2),
    z 1,
    -(-2*a^3*z 3 - 2*a^2*z 10 + a^2*z 2 - 2*a^2*z 6 - 2*a*r*z 3 - 2*r*z 10 - 2*r*z 6)/a^2,
    a*z 4 + z 11 + z 12,
    -(-a^2*z 4 + 2*a*r*z 3 + 2*r*z 10 + 2*r*z 6)/a^2,
    -(a*z 5 - z 8)/a,
    z 6,
    -a*z 4 - z 11 - z 3 - z 7,
    (2*a^3*z 5 + a^2*z 13 - 2*a^2*z 8 + r*z 13)/(2*a^2),
    -a*z 1 + z 0 + z 9,
    (-2*a^4*z 4 + 4*a^3*z 11 + 2*a^3*z 12 + 2*a^3*z 3 - 2*a^2*z 14 + 2*a^2*z 15 + a^2*z 16 + r*z 16)/(2*a^2),
    -a*z 4 + z 3,
    -(2*a*z 12 - z 14)/a,
    0,
    (2*a^3*z 12 - 4*a^2*z 14 + a^2*z 16 + r*z 16)/(2*a^2),
    varC a z (lastField (metric s u) bx qx tx 0 0) - rate a 0 * (3*z 15),
    varC a z (lastField (metric s u) bx qx tx 0 1) - rate a 0 * (3*z 16)]

theorem transform0 {m p : ℂ} (d : Pencil.Data s u m p) (nz : a ≠ 0)
    (cp : p = 1/a^2) (z : V) :
    shift s u a 0 z = speed0 s u a (a^2/m) z := by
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
  fin_cases j <;> simp [shift,speed0,turn,bracketLin,gradientLin,weight_value,rate]
  all_goals try simp only [eq,b,g]
  all_goals generalize s-u = l at en ⊢
  all_goals try simp only [d.es,d.eu,cp]
  all_goals try field_simp (config := {maxDischargeDepth := 50}) [mn,jm,nz,en]
  all_goals ring

theorem speed0_eq (c : Domain s u a) (z : V) :
    shift s u a 0 z = speed0 s u a (radius s a) z := by
  have r : radius s a = a^2/gap s u := by
    apply (eq_div_iff c.data.hm).mpr
    rw [mul_comm, c.m]
    exact div_mul_cancel₀ _ c.units.scale
  rw [r]
  exact transform0 c.data c.nz c.p z

end
end Ericksen.AppendixJ.Minus
