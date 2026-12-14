import AppendixJ.BalanceAngle

namespace Ericksen.AppendixJ.Balance
noncomputable section
set_option maxHeartbeats 5200000
set_option maxRecDepth 12000

/-- Gap coordinates are used only in the coefficient tables. -/
structure Spectrum (s u m p : ℂ) : Prop where
  distinct : s-u ≠ 0
  gap : m*(s-u) = u-1
  ratio : p = s*m

variable {s u m p a : ℂ} (c : Spectrum s u m p)
include c

theorem Spectrum.right : 1 + m*(s-u) = u := by rw [c.gap]; ring
theorem Spectrum.left : 1 + m*(s-u) + (s-u) = s := by rw [c.right]; ring
theorem Spectrum.unit : (s-u)*(m+1) = s-1 := by linear_combination c.gap
theorem Spectrum.p1 : p+1 = u*(m+1) := by rw [c.ratio]; linear_combination c.gap

theorem Spectrum.gm (a : ℂ) :
    (Angle.gm s u).eval (a^2) = (s-u)*(a^2*p-1) := by
  simp only [Angle.gm,Angle.eval_step,Polynomial.eval_C,c.ratio]
  linear_combination -s*a^2*c.gap

theorem Spectrum.gp (a : ℂ) :
    (Angle.gp s u).eval (a^2) = (s-u)*(a^2*p+1) := by
  simp only [Angle.gp,Angle.eval_step,Polynomial.eval_C,c.ratio]
  linear_combination -s*a^2*c.gap

theorem Spectrum.lead (a : ℂ) :
    3*(Angle.D s u).eval (a^2) = (s-u)^2*head m p a := by
  have k := lead_formula m (s-u) a
  rw [c.left,c.right,← c.ratio] at k
  exact k

theorem Spectrum.num_eq (a : ℂ) :
    9*m*Angle.R s u (a^2) = (s-u)^2*num m p a := by
  have k := numerator_formula m (s-u) a
  rw [c.left,c.right,← c.ratio] at k
  exact k

theorem Spectrum.head_ne (nz : (Angle.D s u).eval (a^2) ≠ 0) :
    head m p a ≠ 0 := by
  have e := c.lead a
  intro h
  rw [h,mul_zero] at e
  exact mul_ne_zero (by norm_num) nz e

theorem Spectrum.base (h : Domain m p a) :
    Angle.conicB s u (a^2) = B m p a ∧ Angle.conicC s u (a^2) = C m p a := by
  have d := (eq_div_iff (by norm_num : (3:ℂ) ≠ 0)).mpr
    (show (Angle.D s u).eval (a^2)*3 = _ from (mul_comm _ _).trans (c.lead a))
  have v : u ≠ 0 := fun e => h.jp (by rw [c.p1,e,zero_mul])
  simp only [Angle.conicB,Angle.conicC,B,C,c.gp,c.gm,← c.unit,d,c.p1]
  have k := h.lead
  generalize head m p a = H at k ⊢
  constructor <;> field_simp (config := {maxDischargeDepth := 36})
    [h.jm,c.distinct,h.ha,v,k] <;> ring

theorem Spectrum.amp (h : Domain m p a) :
    factor m p a = 8*u*(u-1)/(a*(Angle.gm s u).eval (a^2)) := by
  unfold factor
  rw [c.p1,c.gm,← c.gap]
  field_simp [h.jm,c.distinct,h.ha,h.minus]
  ring

theorem Spectrum.lift (h : Domain m p a) :
    offset m p a = factor m p a*(3*Angle.R s u (a^2))/(Angle.D s u).eval (a^2) ∧
    rise m p a = factor m p a*((s-1)*(Angle.gp s u).eval (a^2))*Angle.A s (a^2)/
      (3*(Angle.D s u).eval (a^2)) := by
  have d : (Angle.D s u).eval (a^2) = (s-u)^2*head m p a/3 :=
    (eq_div_iff (by norm_num)).mpr ((mul_comm _ _).trans (c.lead a))
  have z : num m p a = 9*m*Angle.R s u (a^2)/(s-u)^2 :=
    (eq_div_iff (pow_ne_zero _ c.distinct)).mpr ((mul_comm _ _).trans (c.num_eq a).symm)
  have ps : p/m = s := (div_eq_iff h.hm).mpr c.ratio
  simp only [rise,offset,z,d,ps,← c.unit,c.gp,Angle.A]
  have k := h.lead
  generalize head m p a = H at k ⊢
  constructor <;> field_simp (config := {maxDischargeDepth := 36}) [h.hm,c.distinct,k] <;> ring

end
end Ericksen.AppendixJ.Balance
