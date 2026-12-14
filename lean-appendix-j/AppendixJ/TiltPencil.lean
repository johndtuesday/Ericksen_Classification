import AppendixJ.TiltRows

namespace Ericksen.AppendixJ.Pivot
open MvPolynomial Section
noncomputable section
set_option maxHeartbeats 2600000

def r (s u a : ℂ) := ratio s u*a^2
def headCoeff (s u a : ℂ) :=
  3*(Angle.D s u).eval (a^2)/((s-1)*(s-u)*(r s u a+1))
def tailCoeff (s u a : ℂ) := (r s u a-1)*(s-u)/((s-1)*u*a^2)
def lead (s u a : ℂ) := -u*(r s u a-1)/(a*s)
def pencil (s u a : ℂ) : Poly 7 :=
  C (headCoeff s u a)*X 0^2+2*X 0*X 6+C (tailCoeff s u a)*X 6^2

/-- The coefficient of z₉² is kept until the last elimination. -/
def row55 (s u a : ℂ) : Poly 7 :=
  C (lead s u a)*pencil s u a +
    C (4*lead s u a*(r s u a-1)/(r s u a+1))*X 3^2
def row178 (s u a : ℂ) : Poly 7 :=
  C ((r s u a+3)/2)*pencil s u a +
    C (2*(r s u a^2+26*r s u a+21)/(r s u a+1))*X 3^2

variable {s u a : ℂ} (c : Chart s u a)
include c

theorem lead_ne : lead s u a ≠ 0 :=
  div_ne_zero (mul_ne_zero (neg_ne_zero.mpr c.spec.u0) c.minus) (mul_ne_zero c.nz c.spec.s0)

theorem head_ne (d : (Angle.D s u).eval (a^2) ≠ 0) : headCoeff s u a ≠ 0 :=
  div_ne_zero (mul_ne_zero (by norm_num) d) (mul_ne_zero
    (mul_ne_zero (sub_ne_zero.mpr c.spec.s1) (sub_ne_zero.mpr c.spec.su)) c.plus)

theorem pencil_difference :
    C (lead s u a)*row178 s u a-C ((r s u a+3)/2)*row55 s u a =
      C (48*lead s u a)*X 3^2 := by
  have plus : r s u a+1 ≠ 0 := c.plus
  have eq : lead s u a*(2*(r s u a^2+26*r s u a+21)/(r s u a+1)) -
      ((r s u a+3)/2)*(4*lead s u a*(r s u a-1)/(r s u a+1)) = 48*lead s u a := by
    field_simp [plus]
    ring
  rw [← eq,row178,row55,map_sub,map_mul,map_mul]
  ring

theorem factors :
    (Angle.gp s u).eval (a^2) = (s-u)*(r s u a+1) ∧
    (Angle.gm s u).eval (a^2) = (s-u)*(r s u a-1) := by
  have h := sub_ne_zero.mpr c.spec.su
  simp only [Angle.gp,Angle.gm,Angle.eval_step,Polynomial.eval_C,r,ratio,gap]
  constructor <;> field_simp [h]
  ring

theorem normalize (d : (Angle.D s u).eval (a^2) ≠ 0) :
    headCoeff s u a*Angle.conicB s u (a^2) = 2 ∧
    headCoeff s u a*Angle.conicC s u (a^2) = tailCoeff s u a := by
  have plus : r s u a+1 ≠ 0 := c.plus
  rw [Angle.conicB,Angle.conicC,(factors c).1,(factors c).2,headCoeff,tailCoeff]
  have den := mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr c.spec.s1)
    (sub_ne_zero.mpr c.spec.su)) plus
  have sn := sub_ne_zero.mpr c.spec.s1
  have un := c.spec.u0
  have an := c.nz
  constructor
  · rw [div_mul_div_comm,div_eq_iff (mul_ne_zero den (mul_ne_zero (by norm_num) d))]
    ring
  · rw [div_mul_div_comm,div_eq_div_iff (mul_ne_zero den
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) un) (pow_ne_zero _ an)) d))
      (mul_ne_zero (mul_ne_zero sn un) (pow_ne_zero _ an))]
    ring

theorem conic (d : (Angle.D s u).eval (a^2) ≠ 0) (x t : ℂ) :
    eval (collisionPlane a x t) (row55 s u a) =
      (lead s u a*headCoeff s u a)*
        (x^2+Angle.conicB s u (a^2)*x*t+Angle.conicC s u (a^2)*t^2) := by
  obtain ⟨b,f⟩ := normalize c d
  simp [row55,pencil,collisionPlane,map_ofNat]
  linear_combination -(lead s u a*x*t)*b - (lead s u a*t^2)*f

end
end Ericksen.AppendixJ.Pivot
