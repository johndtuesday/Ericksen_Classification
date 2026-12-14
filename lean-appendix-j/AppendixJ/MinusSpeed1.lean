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

def speed1 (s u a r : ℂ) (z : V) : V :=
  ![-a*z 0,
    a*z 1 + z 9,
    (2*a^3*z 4 + 2*a^2*z 11 + 2*a^2*z 7 + a*r*z 2 + 2*a*r*z 4 + 2*r*z 11 + 2*r*z 7)/r,
    a*z 3 + a*z 7 + z 10 + z 6,
    -a*z 4,
    (2*a^3*z 5 + a^2*z 13 - 2*a^2*z 8 + r*z 13)/(2*a^2),
    a*(2*a^2*z 4 + 2*a*z 11 + 2*a*z 7 - r*z 6)/r,
    -z 10 + z 14 - z 6,
    -a*(a*z 5 - z 8),
    -(3*a^3*z 1 + 3*a^3*z 5 + a^2*z 0 + a^2*z 13 - 3*a^2*z 8 + 3*a^2*z 9 + r*z 13)/a,
    -a*(2*a^2*z 4 + 2*a*r*z 3 + a*r*z 7 + 2*a*z 11 + 2*a*z 7 + 2*r*z 10 + r*z 6)/r,
    2*a*z 11 - a*z 7 + z 15 + z 6,
    (4*a^3*z 12 - 2*a^2*z 14 + a^2*z 16 + r*z 16)/(2*a^2),
    0,
    -a*(a*z 12 - 2*z 14),
    varC a z (lastField (metric s u) bx qx tx 1 0) - rate a 1 * (3*z 15),
    varC a z (lastField (metric s u) bx qx tx 1 1) - rate a 1 * (3*z 16)]

theorem transform1 {m p : ℂ} (d : Pencil.Data s u m p) (nz : a ≠ 0)
    (cp : p = 1/a^2) (z : V) :
    shift s u a 1 z = speed1 s u a (a^2/m) z := by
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
  have u9 : 2*a^2*s*u-2*a^2*s+s-u = 3*(s-u) := by linear_combination 2*eq
  have u10 : a^2*s-a^2*u+2*u-2 = (a^2+2*m)*(s-u) := by linear_combination 2*b
  funext j
  fin_cases j <;> simp [shift,speed1,turn,bracketLin,gradientLin,weight_value,rate]
  all_goals try simp only [u9,u10,b,g]
  all_goals generalize s-u = l at en ⊢
  all_goals try simp only [d.es,d.eu,cp]
  all_goals try field_simp (config := {maxDischargeDepth := 50}) [mn,jm,nz,en]
  all_goals ring

theorem speed1_eq (c : Domain s u a) (z : V) :
    shift s u a 1 z = speed1 s u a (radius s a) z := by
  have r : radius s a = a^2/gap s u := by
    apply (eq_div_iff c.data.hm).mpr
    rw [mul_comm, c.m]
    exact div_mul_cancel₀ _ c.units.scale
  rw [r]
  exact transform1 c.data c.nz c.p z

end
end Ericksen.AppendixJ.Minus
