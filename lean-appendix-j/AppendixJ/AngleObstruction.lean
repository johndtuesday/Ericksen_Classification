import AppendixJ.AngleIdentities

namespace Ericksen.AppendixJ.Angle
open Polynomial
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000

/-- Eliminate the quadratic and cubic on the binary plane.
The first three identities involve only the divisors. The last two
encode the numerator and denominator of the corrected slope. -/
theorem factor (d m z h a e f w p l r : ℂ)
    (rank : m*z + 2*h*a = 3*d) (cub : 3*d*m - w*p = 3*h*e)
    (quart : 4*f = h*a^2 + 3*z*e)
    (den : 3*l = a*d + 2*z*e) (num : 3*r = a*d + z*e) :
    9*d*m*r^2 + 3*w*p*l*(l-2*r) = 4*d^2*e*f := by
  calc
    _ = 9*d*m*(l-r)^2 + 9*h*e*l*(2*r-l) := by
      linear_combination -3*l*(l-2*r)*cub
    _ = d*e*(m*z^2*e + 3*h*l*a) := by
      have x : 3*(l-r) = z*e := by linear_combination den - num
      have y : 3*(2*r-l) = a*d := by linear_combination 2*num - den
      linear_combination d*m*(3*(l-r)+z*e)*x + 3*h*e*l*y
    _ = d*e*(3*d*z*e+h*a^2*d) := by
      linear_combination d*e*(z*e*rank + h*a*den)
    _ = _ := by linear_combination -d^2*e*quart

theorem clear_slope (s u b d m p l r : ℂ)
    (un : u ≠ 0) (one : s ≠ 1) (bn : b ≠ 0) (dn : d ≠ 0) (ln : l ≠ 0) :
    let k := m*r/(u*(s-1)*b*l)
    let B := 2*(s-1)*p/(3*d)
    let C' := m*p/(3*u*b*d)
    d*((k^2-B*k+C')*(9*u^2*(s-1)^2*b^2*l^2)) =
      m*(9*d*m*r^2+3*W s u b*p*l*(l-2*r)) := by
  dsimp only [W]
  field_simp (config := {maxDischargeDepth := 32}) [un, sub_ne_zero.mpr one,bn,dn,ln]
  ring

variable {s u b : ℂ}

theorem obstruction (h : Simple s u) (bn : b ≠ 0)
    (dn : (D s u).eval b ≠ 0) (ln : (L s u).eval b ≠ 0) :
    (slope s u b^2 - conicB s u b * slope s u b + conicC s u b) *
      (9*u^2*(s-1)^2*b^2*(L s u).eval b^2) =
    4*(gm s u).eval b*(D s u).eval b*(E3 s u).eval b*(E4 s u).eval b := by
  apply mul_left_cancel₀ dn
  unfold slope N conicB conicC
  rw [clear_slope _ _ _ _ _ _ _ _ h.u0 h.s1 bn dn ln,
    factor _ _ _ _ _ _ _ _ _ _ _ (rank_identity s u b) (cubic_identity s u b)
      (quartic_identity s u b) (denominator_identity s u b) (numerator_identity s u b)]
  ring

def regular (s u b : ℂ) : Prop := b ≠ 0 ∧ (common s u).eval b ≠ 0

theorem regular_iff : regular s u b ↔ b ≠ 0 ∧ (gp s u).eval b ≠ 0 ∧
    (gm s u).eval b ≠ 0 ∧ (cross s u).eval b ≠ 0 ∧ (D s u).eval b ≠ 0 ∧
    (J s u).eval b ≠ 0 ∧ (L s u).eval b ≠ 0 := by
  simp only [regular,common,eval_mul,ne_eq,mul_eq_zero,not_or,and_assoc]

theorem obstruction_zero (h : Simple s u) (good : regular s u b) :
    slope s u b^2 - conicB s u b * slope s u b + conicC s u b = 0 ↔
      (E3 s u).eval b = 0 ∨ (E4 s u).eval b = 0 := by
  obtain ⟨bn,_,mn,_,dn,_,ln⟩ := regular_iff.mp good
  have q := obstruction h bn dn ln
  have unit : 9*u^2*(s-1)^2*b^2*(L s u).eval b^2 ≠ 0 := by
    simp [h.u0,sub_ne_zero.mpr h.s1,bn,ln]
  rw [← mul_eq_zero_iff_right unit,q]
  simp [mn,dn]

theorem double_root (h : Simple s u) (good : regular s u b) :
    conicB s u b^2 - 4*conicC s u b = 0 ↔ (E3 s u).eval b = 0 := by
  obtain ⟨bn,pn,_,_,dn,_⟩ := regular_iff.mp good
  rw [discriminant _ _ _ h.u0 bn dn]
  simp [h.hne,pn,h.u0,bn,dn]

theorem binary_iff (h : Simple s u) (good : regular s u b) :
    (∃ x t : ℂ, (x ≠ 0 ∨ t ≠ 0) ∧
      x^2+conicB s u b*x*t+conicC s u b*t^2 = 0 ∧ t^2*(x+slope s u b*t) = 0) ↔
        (E3 s u).eval b = 0 ∨ (E4 s u).eval b = 0 := by
  rw [← obstruction_zero h good]
  constructor
  · rintro ⟨x,t,nonzero,q,c⟩
    by_contra ne
    obtain ⟨rfl,rfl⟩ := conic_cubic_isolation q c ne
    simp at nonzero
  · intro e
    exact ⟨-slope s u b,1,Or.inr one_ne_zero,by linear_combination e,by ring⟩

end
end Ericksen.AppendixJ.Angle
