import AppendixJ.MinusComparison
import AppendixJ.MinusTrace41
import AppendixJ.MinusRadial

namespace Ericksen.AppendixJ.Minus
open Quadratic MvPolynomial Jet Section Pivot Normal
noncomputable section
set_option maxHeartbeats 18000000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 300000
local notation "P" => MvPolynomial (Fin 17) ℂ
local notation "V" => Fin 17 → ℂ
variable {s u a : ℂ}

theorem turn1 (c : Domain s u a) (z : V)
    (h13 : z 13 = 0) (h16 : z 16 = 0) :
    speed1 s u a (radius s a) z 13 = 0 ∧ speed1 s u a (radius s a) z 16 = 0 := by
  have f := Normal.forcing c.spec a
  simp [speed1,rate,Normal.end11 c.spec f,terminalLin,h13,h16]

theorem read182 (c : Domain s u a) (z : V) (h13 : z 13 = 0) (h16 : z 16 = 0) :
    quad a z (source s u 182) = rate a 1 * 4 * section41 a (gap s u) z +
      polar (section41 a (gap s u)) z (speed1 s u a (radius s a) z) := by
  change quad a z (spatial (metric s u) 1 (condition s u 34)) = _
  have f := Normal.forcing c.spec a
  obtain ⟨l,r⟩ := turn1 c z h13 h16
  rw [radial_second _ _ (along f _) (grade34 _ _),shift_eq c.spec,(flat34 c.spec a).2,add_zero]
  rw [speed1_eq c]
  simp only [polar,flat_formula c z h13 h16,flat_formula c _ l r,
    flat_formula c (z+speed1 s u a (radius s a) z) (by simp [h13,l]) (by simp [h16,r]),
    speed1_eq c]

theorem last15 (c : Domain s u a) (z : V) (hz : z 16 = 0) :
    varC a z (lastField (metric s u) bx qx tx 1 0) =
      2*a^2*z 3+3*a*z 10+5*a*z 14-7*a*z 15+2*a*z 4*gap s u-
      z 11*(9*a^2-2*gap s u)+2*z 7*(a^2+gap s u)-7*a^2*z 12 := by
  have f := Normal.forcing c.spec a
  have ne := sub_ne_zero.mpr c.spec.su
  have un := sub_ne_zero.mpr c.spec.u1
  have w : a^2*s*(u-1) = s-u := by
    have l := c.loss
    unfold ratio gap at l
    field_simp at l
    linear_combination l
  rw [Normal.end10 c.spec f]
  have q : 6*a^2*s*u-6*a^2*s+s-u = 7*(s-u) := by linear_combination 6*w
  have k : 7*(s-u)/(s*(u-1)) = 7*a^2 := by
    rw [← w]
    field_simp [c.spec.s0]
    ring
  have d : z 12*(6*a^2*s*u-6*a^2*s+s-u)/(s*(u-1)) = z 12*(7*a^2) := by
    rw [q,mul_div_assoc,k]
  simp [terminalLin,hz,d,gap]
  field_simp [c.spec.s0]
  all_goals ring

theorem comparison182 (c : Domain s u a) : Entry s u a 17 := by
  intro y
  change (radius s a)^2 *
    quad a (plane a (gap s u) (ratio s u) y) (source s u 182) =
      value a (radius s a) y Minus.q182
  rw [read182 c _ rfl rfl]
  simp only [polar,speed1,last15 c (plane a (gap s u) (ratio s u) y) rfl]
  simp only [c.m,c.p,c.h]
  have an := c.nz
  have rn := c.units.scale
  have bn := c.units.second
  generalize radius s a = r at rn bn ⊢
  simp [plane,value,Minus.q182,section41,rate,terminalLin,last15 c]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_pow,inv_inv]
  -- Use the two unit relations directly. This avoids a large common
  -- denominator in the polarization. The remaining inverse cancels.
  ring_nf
  linear_combination
    (4*a*r^2*(8*a⁻¹^3*(a^2*r⁻¹+1)⁻¹*r⁻¹*a^5*y 14*y 2 + 2*a⁻¹^3*r⁻¹^3*a^7*r*y 4^2 +
      4*a⁻¹^3*r⁻¹^3*a^6*r*y 11*y 4 + 4*a⁻¹^3*r⁻¹^3*a^6*r*y 4*y 7 + 2*a⁻¹^3*r⁻¹^3*a^5*r*y 11^2 +
      4*a⁻¹^3*r⁻¹^3*a^5*r*y 11*y 7 + 2*a⁻¹^3*r⁻¹^3*a^5*r*y 7^2 + 4*a⁻¹^3*r⁻¹^2*a^7*y 4^2 +
      12*a⁻¹^3*r⁻¹^2*a^6*r*y 11*y 4 + 8*a⁻¹^3*r⁻¹^2*a^6*y 11*y 4 + 8*a⁻¹^3*r⁻¹^2*a^6*y 4*y 7 +
      12*a⁻¹^3*r⁻¹^2*a^5*r*y 11^2 + 12*a⁻¹^3*r⁻¹^2*a^5*r*y 11*y 7 + 4*a⁻¹^3*r⁻¹^2*a^5*r*y 14*y 4 +
      4*a⁻¹^3*r⁻¹^2*a^5*r*y 15*y 4 + 4*a⁻¹^3*r⁻¹^2*a^5*r*y 4*y 6 + 4*a⁻¹^3*r⁻¹^2*a^5*y 11^2 +
      8*a⁻¹^3*r⁻¹^2*a^5*y 11*y 7 + 4*a⁻¹^3*r⁻¹^2*a^5*y 7^2 + 4*a⁻¹^3*r⁻¹^2*a^4*r*y 11*y 14 +
      4*a⁻¹^3*r⁻¹^2*a^4*r*y 11*y 15 + 4*a⁻¹^3*r⁻¹^2*a^4*r*y 11*y 6 + 4*a⁻¹^3*r⁻¹^2*a^4*r*y 14*y 7 +
      4*a⁻¹^3*r⁻¹^2*a^4*r*y 15*y 7 + 4*a⁻¹^3*r⁻¹^2*a^4*r*y 6*y 7 + 24*a⁻¹^3*r⁻¹*a^6*y 11*y 4 +
      18*a⁻¹^3*r⁻¹*a^5*r*y 11^2 + 24*a⁻¹^3*r⁻¹*a^5*y 11^2 + 24*a⁻¹^3*r⁻¹*a^5*y 11*y 7 +
      14*a⁻¹^3*r⁻¹*a^5*y 14*y 4 + 8*a⁻¹^3*r⁻¹*a^5*y 15*y 4 + 8*a⁻¹^3*r⁻¹*a^5*y 4*y 6 +
      12*a⁻¹^3*r⁻¹*a^4*r*y 11*y 14 + 12*a⁻¹^3*r⁻¹*a^4*r*y 11*y 15 + 12*a⁻¹^3*r⁻¹*a^4*r*y 11*y 6 +
      14*a⁻¹^3*r⁻¹*a^4*y 11*y 14 + 8*a⁻¹^3*r⁻¹*a^4*y 11*y 15 + 8*a⁻¹^3*r⁻¹*a^4*y 11*y 6 +
      14*a⁻¹^3*r⁻¹*a^4*y 14*y 7 + 8*a⁻¹^3*r⁻¹*a^4*y 15*y 7 + 8*a⁻¹^3*r⁻¹*a^4*y 6*y 7 +
      2*a⁻¹^3*r⁻¹*a^3*r*y 14^2 + 4*a⁻¹^3*r⁻¹*a^3*r*y 14*y 15 + 4*a⁻¹^3*r⁻¹*a^3*r*y 14*y 6 +
      2*a⁻¹^3*r⁻¹*a^3*r*y 15^2 + 4*a⁻¹^3*r⁻¹*a^3*r*y 15*y 6 + 2*a⁻¹^3*r⁻¹*a^3*r*y 6^2 +
      36*a⁻¹^3*a^5*y 11^2 + 30*a⁻¹^3*a^4*y 11*y 14 + 24*a⁻¹^3*a^4*y 11*y 15 + 24*a⁻¹^3*a^4*y 11*y 6
      + 6*a⁻¹^3*a^3*y 14^2 + 10*a⁻¹^3*a^3*y 14*y 15 + 12*a⁻¹^3*a^3*y 14*y 6 + 4*a⁻¹^3*a^3*y 15^2 +
      8*a⁻¹^3*a^3*y 15*y 6 + 4*a⁻¹^3*a^3*y 6^2 + 8*a⁻¹^2*(a^2*r⁻¹+1)⁻¹*r⁻¹*a^4*y 14*y 2 +
      2*a⁻¹^2*r⁻¹^3*a^6*r*y 4^2 + 4*a⁻¹^2*r⁻¹^3*a^5*r*y 11*y 4 + 4*a⁻¹^2*r⁻¹^3*a^5*r*y 4*y 7 +
      2*a⁻¹^2*r⁻¹^3*a^4*r*y 11^2 + 4*a⁻¹^2*r⁻¹^3*a^4*r*y 11*y 7 + 2*a⁻¹^2*r⁻¹^3*a^4*r*y 7^2 +
      4*a⁻¹^2*r⁻¹^2*a^6*y 4^2 + 12*a⁻¹^2*r⁻¹^2*a^5*r*y 11*y 4 + 8*a⁻¹^2*r⁻¹^2*a^5*y 11*y 4 +
      8*a⁻¹^2*r⁻¹^2*a^5*y 4*y 7 + 12*a⁻¹^2*r⁻¹^2*a^4*r*y 11^2 + 12*a⁻¹^2*r⁻¹^2*a^4*r*y 11*y 7 +
      4*a⁻¹^2*r⁻¹^2*a^4*r*y 14*y 4 + 4*a⁻¹^2*r⁻¹^2*a^4*r*y 15*y 4 + 4*a⁻¹^2*r⁻¹^2*a^4*r*y 4*y 6 +
      4*a⁻¹^2*r⁻¹^2*a^4*y 11^2 + 8*a⁻¹^2*r⁻¹^2*a^4*y 11*y 7 + 4*a⁻¹^2*r⁻¹^2*a^4*y 7^2 +
      4*a⁻¹^2*r⁻¹^2*a^3*r*y 11*y 14 + 4*a⁻¹^2*r⁻¹^2*a^3*r*y 11*y 15 + 4*a⁻¹^2*r⁻¹^2*a^3*r*y 11*y 6
      + 4*a⁻¹^2*r⁻¹^2*a^3*r*y 14*y 7 + 4*a⁻¹^2*r⁻¹^2*a^3*r*y 15*y 7 + 4*a⁻¹^2*r⁻¹^2*a^3*r*y 6*y 7 +
      24*a⁻¹^2*r⁻¹*a^5*y 11*y 4 + 18*a⁻¹^2*r⁻¹*a^4*r*y 11^2 + 24*a⁻¹^2*r⁻¹*a^4*y 11^2 +
      24*a⁻¹^2*r⁻¹*a^4*y 11*y 7 + 14*a⁻¹^2*r⁻¹*a^4*y 14*y 4 + 8*a⁻¹^2*r⁻¹*a^4*y 15*y 4 +
      8*a⁻¹^2*r⁻¹*a^4*y 4*y 6 + 12*a⁻¹^2*r⁻¹*a^3*r*y 11*y 14 + 12*a⁻¹^2*r⁻¹*a^3*r*y 11*y 15 +
      12*a⁻¹^2*r⁻¹*a^3*r*y 11*y 6 + 14*a⁻¹^2*r⁻¹*a^3*y 11*y 14 + 8*a⁻¹^2*r⁻¹*a^3*y 11*y 15 +
      8*a⁻¹^2*r⁻¹*a^3*y 11*y 6 + 14*a⁻¹^2*r⁻¹*a^3*y 14*y 7 + 8*a⁻¹^2*r⁻¹*a^3*y 15*y 7 +
      8*a⁻¹^2*r⁻¹*a^3*y 6*y 7 + 2*a⁻¹^2*r⁻¹*a^2*r*y 14^2 + 4*a⁻¹^2*r⁻¹*a^2*r*y 14*y 15 +
      4*a⁻¹^2*r⁻¹*a^2*r*y 14*y 6 + 2*a⁻¹^2*r⁻¹*a^2*r*y 15^2 + 4*a⁻¹^2*r⁻¹*a^2*r*y 15*y 6 +
      2*a⁻¹^2*r⁻¹*a^2*r*y 6^2 + 36*a⁻¹^2*a^4*y 11^2 + 30*a⁻¹^2*a^3*y 11*y 14 + 24*a⁻¹^2*a^3*y 11*y
      15 + 24*a⁻¹^2*a^3*y 11*y 6 + 6*a⁻¹^2*a^2*y 14^2 + 10*a⁻¹^2*a^2*y 14*y 15 + 12*a⁻¹^2*a^2*y
      14*y 6 + 4*a⁻¹^2*a^2*y 15^2 + 8*a⁻¹^2*a^2*y 15*y 6 + 4*a⁻¹^2*a^2*y 6^2 +
      8*a⁻¹*(a^2*r⁻¹+1)⁻¹*r⁻¹^2*a^5*y 14*y 4 + 8*a⁻¹*(a^2*r⁻¹+1)⁻¹*r⁻¹^2*a^4*y 11*y 14 +
      8*a⁻¹*(a^2*r⁻¹+1)⁻¹*r⁻¹^2*a^4*y 14*y 7 + 4*a⁻¹*(a^2*r⁻¹+1)⁻¹*r⁻¹^2*a^3*r*y 14*y 2 +
      8*a⁻¹*(a^2*r⁻¹+1)⁻¹*r⁻¹^2*a^3*r*y 14*y 4 + 8*a⁻¹*(a^2*r⁻¹+1)⁻¹*r⁻¹^2*a^2*r*y 11*y 14 +
      8*a⁻¹*(a^2*r⁻¹+1)⁻¹*r⁻¹^2*a^2*r*y 14*y 7 - 8*a⁻¹*(a^2*r⁻¹+1)⁻¹*r⁻¹*a^3*y 14*y 2 +
      a⁻¹*r⁻¹^3*a^5*r*y 4^2 + 3*a⁻¹*r⁻¹^3*a^4*r*y 11*y 4 + 3*a⁻¹*r⁻¹^3*a^4*r*y 4*y 7 +
      2*a⁻¹*r⁻¹^3*a^3*r*y 11^2 + 4*a⁻¹*r⁻¹^3*a^3*r*y 11*y 7 + 2*a⁻¹*r⁻¹^3*a^3*r*y 7^2 -
      11*a⁻¹*r⁻¹^2*a^5*y 4^2 + 15*a⁻¹*r⁻¹^2*a^4*r*y 11*y 4 - 3*a⁻¹*r⁻¹^2*a^4*r*y 4*y 7 -
      21*a⁻¹*r⁻¹^2*a^4*y 11*y 4 - 21*a⁻¹*r⁻¹^2*a^4*y 4*y 7 + 18*a⁻¹*r⁻¹^2*a^3*r*y 11^2 +
      15*a⁻¹*r⁻¹^2*a^3*r*y 11*y 7 + 9*a⁻¹*r⁻¹^2*a^3*r*y 14*y 4 + 5*a⁻¹*r⁻¹^2*a^3*r*y 15*y 4 +
      7*a⁻¹*r⁻¹^2*a^3*r*y 4*y 6 - 3*a⁻¹*r⁻¹^2*a^3*r*y 7^2 - 10*a⁻¹*r⁻¹^2*a^3*y 11^2 -
      20*a⁻¹*r⁻¹^2*a^3*y 11*y 7 - 10*a⁻¹*r⁻¹^2*a^3*y 7^2 + 10*a⁻¹*r⁻¹^2*a^2*r*y 11*y 14 +
      6*a⁻¹*r⁻¹^2*a^2*r*y 11*y 15 + 8*a⁻¹*r⁻¹^2*a^2*r*y 11*y 6 + 10*a⁻¹*r⁻¹^2*a^2*r*y 14*y 7 +
      6*a⁻¹*r⁻¹^2*a^2*r*y 15*y 7 + 8*a⁻¹*r⁻¹^2*a^2*r*y 6*y 7 - 21*a⁻¹*r⁻¹*a^4*y 11*y 4 +
      a⁻¹*r⁻¹*a^4*y 4*y 7 + 36*a⁻¹*r⁻¹*a^3*r*y 11^2 - 9*a⁻¹*r⁻¹*a^3*r*y 11*y 7 - 18*a⁻¹*r⁻¹*a^3*y
      11^2 - 17*a⁻¹*r⁻¹*a^3*y 11*y 7 - 12*a⁻¹*r⁻¹*a^3*y 14*y 4 - 7*a⁻¹*r⁻¹*a^3*y 15*y 4 -
      5*a⁻¹*r⁻¹*a^3*y 4*y 6 + a⁻¹*r⁻¹*a^3*y 7^2 + 36*a⁻¹*r⁻¹*a^2*r*y 11*y 14 + 24*a⁻¹*r⁻¹*a^2*r*y
      11*y 15 + 30*a⁻¹*r⁻¹*a^2*r*y 11*y 6 - 3*a⁻¹*r⁻¹*a^2*r*y 14*y 7 - 3*a⁻¹*r⁻¹*a^2*r*y 15*y 7 -
      3*a⁻¹*r⁻¹*a^2*r*y 6*y 7 - 7*a⁻¹*r⁻¹*a^2*y 11*y 14 - 6*a⁻¹*r⁻¹*a^2*y 11*y 15 - 4*a⁻¹*r⁻¹*a^2*y
      11*y 6 - 7*a⁻¹*r⁻¹*a^2*y 14*y 7 - 6*a⁻¹*r⁻¹*a^2*y 15*y 7 - 4*a⁻¹*r⁻¹*a^2*y 6*y 7 +
      8*a⁻¹*r⁻¹*a*r*y 14^2 + 12*a⁻¹*r⁻¹*a*r*y 14*y 15 + 13*a⁻¹*r⁻¹*a*r*y 14*y 6 + 4*a⁻¹*r⁻¹*a*r*y
      15^2 + 10*a⁻¹*r⁻¹*a*r*y 15*y 6 + 6*a⁻¹*r⁻¹*a*r*y 6^2 + 36*a⁻¹*a^3*y 11^2 + 3*a⁻¹*a^3*y 11*y 7
      + 33*a⁻¹*a^2*y 11*y 14 + 24*a⁻¹*a^2*y 11*y 15 + 30*a⁻¹*a^2*y 11*y 6 + a⁻¹*a^2*y 14*y 7 +
      a⁻¹*a^2*y 15*y 7 + a⁻¹*a^2*y 6*y 7 + 7*a⁻¹*a*y 14^2 + 11*a⁻¹*a*y 14*y 15 + 7*a⁻¹*a*y 14*y 6 +
      4*a⁻¹*a*y 15^2 + 10*a⁻¹*a*y 15*y 6 + 6*a⁻¹*a*y 6^2 + 8*(a^2*r⁻¹+1)⁻¹*r⁻¹^2*a^4*y 14*y 4 +
      8*(a^2*r⁻¹+1)⁻¹*r⁻¹^2*a^3*y 11*y 14 + 8*(a^2*r⁻¹+1)⁻¹*r⁻¹^2*a^3*y 14*y 7 +
      4*(a^2*r⁻¹+1)⁻¹*r⁻¹^2*a^2*r*y 14*y 2 + 8*(a^2*r⁻¹+1)⁻¹*r⁻¹^2*a^2*r*y 14*y 4 +
      8*(a^2*r⁻¹+1)⁻¹*r⁻¹^2*a*r*y 11*y 14 + 8*(a^2*r⁻¹+1)⁻¹*r⁻¹^2*a*r*y 14*y 7 -
      8*(a^2*r⁻¹+1)⁻¹*r⁻¹*a^2*y 14*y 2 + r⁻¹^3*a^4*r*y 4^2 + 3*r⁻¹^3*a^3*r*y 11*y 4 +
      3*r⁻¹^3*a^3*r*y 4*y 7 + 2*r⁻¹^3*a^2*r*y 11^2 + 4*r⁻¹^3*a^2*r*y 11*y 7 + 2*r⁻¹^3*a^2*r*y 7^2 -
      11*r⁻¹^2*a^4*y 4^2 + 15*r⁻¹^2*a^3*r*y 11*y 4 - 3*r⁻¹^2*a^3*r*y 4*y 7 - 21*r⁻¹^2*a^3*y 11*y 4
      - 21*r⁻¹^2*a^3*y 4*y 7 + 18*r⁻¹^2*a^2*r*y 11^2 + 15*r⁻¹^2*a^2*r*y 11*y 7 + 9*r⁻¹^2*a^2*r*y
      14*y 4 + 5*r⁻¹^2*a^2*r*y 15*y 4 + 7*r⁻¹^2*a^2*r*y 4*y 6 - 3*r⁻¹^2*a^2*r*y 7^2 -
      10*r⁻¹^2*a^2*y 11^2 - 20*r⁻¹^2*a^2*y 11*y 7 - 10*r⁻¹^2*a^2*y 7^2 + 10*r⁻¹^2*a*r*y 11*y 14 +
      6*r⁻¹^2*a*r*y 11*y 15 + 8*r⁻¹^2*a*r*y 11*y 6 + 10*r⁻¹^2*a*r*y 14*y 7 + 6*r⁻¹^2*a*r*y 15*y 7 +
      8*r⁻¹^2*a*r*y 6*y 7 - 21*r⁻¹*a^3*y 11*y 4 + r⁻¹*a^3*y 4*y 7 + 36*r⁻¹*a^2*r*y 11^2 -
      9*r⁻¹*a^2*r*y 11*y 7 - 18*r⁻¹*a^2*y 11^2 - 17*r⁻¹*a^2*y 11*y 7 - 12*r⁻¹*a^2*y 14*y 4 -
      7*r⁻¹*a^2*y 15*y 4 - 5*r⁻¹*a^2*y 4*y 6 + r⁻¹*a^2*y 7^2 + 36*r⁻¹*a*r*y 11*y 14 + 24*r⁻¹*a*r*y
      11*y 15 + 30*r⁻¹*a*r*y 11*y 6 - 3*r⁻¹*a*r*y 14*y 7 - 3*r⁻¹*a*r*y 15*y 7 - 3*r⁻¹*a*r*y 6*y 7 -
      7*r⁻¹*a*y 11*y 14 - 6*r⁻¹*a*y 11*y 15 - 4*r⁻¹*a*y 11*y 6 - 7*r⁻¹*a*y 14*y 7 - 6*r⁻¹*a*y 15*y
      7 - 4*r⁻¹*a*y 6*y 7 + 8*r⁻¹*r*y 14^2 + 12*r⁻¹*r*y 14*y 15 + 13*r⁻¹*r*y 14*y 6 + 4*r⁻¹*r*y
      15^2 + 10*r⁻¹*r*y 15*y 6 + 6*r⁻¹*r*y 6^2 + 36*a^2*y 11^2 + 3*a^2*y 11*y 7 + 33*a*y 11*y 14 +
      24*a*y 11*y 15 + 30*a*y 11*y 6 + a*y 14*y 7 + a*y 15*y 7 + a*y 6*y 7 + 7*y 14^2 + 11*y 14*y
      15 + 7*y 14*y 6 + 4*y 15^2 + 10*y 15*y 6 + 6*y 6^2)) * (mul_inv_cancel₀ an) +
    (2*a*(2*r⁻¹^2*a^4*r^2*y 4^2 + 6*r⁻¹^2*a^3*r^2*y 11*y 4 + 6*r⁻¹^2*a^3*r^2*y 4*y 7 +
      4*r⁻¹^2*a^2*r^2*y 11^2 + 8*r⁻¹^2*a^2*r^2*y 11*y 7 + 4*r⁻¹^2*a^2*r^2*y 7^2 - 16*r⁻¹*a^4*r*y
      4^2 + 36*r⁻¹*a^3*r^2*y 11*y 4 - 5*r⁻¹*a^3*r^2*y 4*y 7 - 32*r⁻¹*a^3*r*y 11*y 4 -
      32*r⁻¹*a^3*r*y 4*y 7 + 36*r⁻¹*a^2*r^2*y 11^2 + 30*r⁻¹*a^2*r^2*y 11*y 7 + 20*r⁻¹*a^2*r^2*y
      14*y 4 + 12*r⁻¹*a^2*r^2*y 15*y 4 + 15*r⁻¹*a^2*r^2*y 4*y 6 - 6*r⁻¹*a^2*r^2*y 7^2 -
      16*r⁻¹*a^2*r*y 11^2 - 32*r⁻¹*a^2*r*y 11*y 7 - 16*r⁻¹*a^2*r*y 7^2 + 20*r⁻¹*a*r^2*y 11*y 14 +
      12*r⁻¹*a*r^2*y 11*y 15 + 16*r⁻¹*a*r^2*y 11*y 6 + 20*r⁻¹*a*r^2*y 14*y 7 + 12*r⁻¹*a*r^2*y 15*y
      7 + 16*r⁻¹*a*r^2*y 6*y 7 - 16*a^4*y 4^2 + 36*a^3*r*y 11*y 4 + 36*a^3*r*y 4*y 7 - 32*a^3*y
      11*y 4 - 32*a^3*y 4*y 7 - 18*a^2*r^2*y 11*y 7 + 2*a^2*r^2*y 7^2 + 12*a^2*r*y 11^2 +
      24*a^2*r*y 11*y 7 - 4*a^2*r*y 4*y 6 + 12*a^2*r*y 7^2 - 16*a^2*y 11^2 - 32*a^2*y 11*y 7 -
      16*a^2*y 7^2 - 10*a*r^2*y 14*y 7 - 6*a*r^2*y 15*y 7 - 7*a*r^2*y 6*y 7 - 4*a*r*y 11*y 6 -
      4*a*r*y 6*y 7 + 7*r^2*y 6^2)) * (mul_inv_cancel₀ rn)

end
end Ericksen.AppendixJ.Minus
