import AppendixJ.PlusDomain
import AppendixJ.PencilParameters

namespace Ericksen.AppendixJ.Plus
open MvPolynomial Section Pivot Sweep Filter Topology
noncomputable section
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 240000
local notation "P" => MvPolynomial (Fin 17) ℂ

open Pencil
variable {s u a m p : ℂ}

theorem Domain.data (c : Domain s u a) : Data s u (gap s u) (ratio s u) := by
  obtain ⟨_,h⟩ := c.near.exists
  exact coordinates h

/-- The factor common to the two ordinary denominators, without r+1. -/
def k (m p a : ℂ) := 2*a*p*(m+1)
def numerator (x : ℂ) := 5*x^2+10*x+1
def ell (m p a : ℂ) := -2*m*(p+1)*(p*a^2-1)
def mu (m p a : ℂ) := a*p*(m+1)*(p*a^2+3)
def weightB (m p a : ℂ) := k m p a*(p*a^2+1)

theorem k_ne (d : Regular m p a) : k m p a ≠ 0 :=
  mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero d.ha) d.hp) d.jm

theorem clear55 (d : Regular m p a) :
    weightB m p a*b55 m p a = m*(p+1)*(p*a^2-1)^2 ∧
    weightB m p a*c55 m p a = m*numerator (p*a^2) := by
  have nz : weightB m p a ≠ 0 := mul_ne_zero (k_ne d) d.hr
  unfold b55 c55
  refine ⟨mul_div_cancel₀ _ nz,?_⟩
  rw [show 2*a*p*(m+1)*(p*a^2+1) = weightB m p a from rfl,mul_div_cancel₀ _ nz]
  unfold numerator
  ring

/-- Cancel the two apparent poles before specializing. -/
theorem clear178 (d : Regular m p a) :
    ell m p a*b178 p a - mu m p a*b55 m p a = -4*m*(p+1)*(p*a^2-1) ∧
    ell m p a*c178 p a - mu m p a*c55 m p a = -2*m*((p*a^2)^2+6*(p*a^2)+1) := by
  have e : 2*a*p*(m+1)*(p*a^2+1) ≠ 0 := mul_ne_zero (k_ne d) d.hr
  have v : 4*(p*a^2+1) ≠ 0 := mul_ne_zero (by norm_num) d.hr
  have w : 4*(p+1)*(p*a^2+1) ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) d.jp) d.hr
  unfold ell mu b178 b55 c178 c55
  constructor
  · rw [← mul_div_assoc,← mul_div_assoc,div_sub_div _ _ v e,div_eq_iff (mul_ne_zero v e)]
    ring
  · rw [← mul_div_assoc,← mul_div_assoc,div_sub_div _ _ w e,div_eq_iff (mul_ne_zero w e)]
    ring

theorem scale_pair (c : Chart s u a) :
    k (gap s u) (ratio s u) a * lead s u a = ell (gap s u) (ratio s u) a ∧
    k (gap s u) (ratio s u) a * ((r s u a+3)/2) = mu (gap s u) (ratio s u) a := by
  rw [lead_scalar (coordinates c) (regular c)]
  have an := c.nz
  have hp := c.p
  have jm := (coordinates c).jm
  unfold k ell factor55 r mu
  constructor <;> field_simp <;> ring

theorem Domain.ell_ne (c : Domain s u a) :
    ell (gap s u) (ratio s u) a ≠ 0 :=
  mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) c.data.hm) c.data.jp) c.minus

end
end Ericksen.AppendixJ.Plus
