import AppendixJ.BalanceWeights

namespace Ericksen.AppendixJ.Balance
noncomputable section
set_option maxHeartbeats 5400000
set_option maxRecDepth 12000

/- Each term has a different apparent denominator. Cancel the
monomial in its own multiplier before combining the five terms.
Only the simple factor r remains to be cleared. -/
theorem clear (a m r x y z h k u v w g l : ℂ)
    (hm : m ≠ 0) (ha : a ≠ 0) (hr : r ≠ 0)
    (e : (m*x*u + a*y*v + z*w)*r + h*g + k*l = 0) :
    a^2*m*r*x*(u/(a^2*r)) + (a*m*r*y*(v/(m*r)) +
      (a*z*(w/a) + (a*h*(g/(a*r)) + a*m*r*k*(l/(a*m*r^2))))) = 0 := by
  rw [show a^2*m*r*x*(u/(a^2*r)) = m*x*u by field_simp; ring,
      show a*m*r*y*(v/(m*r)) = a*y*v by field_simp; ring,
      show a*z*(w/a) = z*w by field_simp; ring,
      show a*h*(g/(a*r)) = h*g/r by field_simp; ring,
      show a*m*r*k*(l/(a*m*r^2)) = k*l/r by field_simp; ring]
  apply mul_left_cancel₀ hr
  rw [mul_zero,← add_div,← add_assoc,← add_assoc,mul_add r _ (_ / r),mul_div_cancel₀ _ hr]
  linear_combination e

def part32 (m p a : ℂ) :=
  9*a^8*p^3 + 40*a^6*m*p^3 + 22*a^6*m*p^2 + 22*a^6*p^3 + 4*a^6*p^2 - 16*a^4*m^2*p^3 +
    24*a^4*m^2*p^2 + 13*a^4*m^2*p + 24*a^4*m*p^3 - 136*a^4*m*p^2 - 124*a^4*m*p + 13*a^4*p^3 -
    124*a^4*p^2 - 128*a^4*p + 536*a^2*m^2*p^2 + 610*a^2*m^2*p + 128*a^2*m^2 + 610*a^2*m*p^2 +
    1012*a^2*m*p + 384*a^2*m + 128*a^2*p^2 + 384*a^2*p + 256*a^2 - 379*m^2*p - 352*m^2 - 352*m*p -
    352*m

theorem factor32 (m p a : ℂ) : b32 m p a = a^2*m*(a^2*p - 1)*part32 m p a := by
  unfold b32 part32
  ring

def part35 (m p a : ℂ) :=
  -2*(p + 1)*(a^4*p + 4*a^2*m*p + a^2*m + a^2*p - 3*m)*(11*a^4*p - 8*a^2*m*p - a^2*m - a^2*p +
    28*a^2 - m)

theorem factor35 (m p a : ℂ) : b35 m p a = a*m*(a^2*p - 1)*part35 m p a := by
  unfold b35 part35
  ring

def part53 (m p a : ℂ) :=
  4*(m + 1)*(p + 1)*(a^10*p^3 + 3*a^8*m*p^3 + 5*a^8*p^2 - 8*a^6*m^2*p^3 - 5*a^6*m^2*p^2 -
    a^6*m^2*p - 5*a^6*m*p^3 - 20*a^6*m*p^2 - a^6*p^3 - 12*a^6*p - 5*a^4*m^2*p^2 - 20*a^4*m^2*p -
    5*a^4*m^2 - 20*a^4*m*p^2 - 11*a^4*m*p - 12*a^4*m - 5*a^4*p^2 - 12*a^4*p + 5*a^2*m^2*p +
    13*a^2*m^2 + 13*a^2*m*p + 4*a^2*m + 2*m^2)

theorem factor53 (m p a : ℂ) : b53 m p a = a*part53 m p a := by
  unfold b53 part53
  ring

def part113 (m p a : ℂ) :=
  2*(p + 1)*(2*a^2*p + 1)*(a^4*p + 4*a^2*m*p + a^2*m + a^2*p - 3*m)*(3*a^4*p - 4*a^2*m*p - a^2*m
    - a^2*p - 4*a^2 + 3*m)

theorem factor113 (m p a : ℂ) : b113 m p a = a*part113 m p a := by
  unfold b113 part113
  ring

def part192 (m p a : ℂ) :=
  6*(a^4*p + 4*a^2*m*p + a^2*m + a^2*p - 3*m)*(3*a^4*p - 4*a^2*m*p - a^2*m - a^2*p - 4*a^2 +
    3*m)

theorem factor192 (m p a : ℂ) : b192 m p a = a*m*(a^2*p - 1)*part192 m p a := by
  unfold b192 part192
  ring

end
end Ericksen.AppendixJ.Balance
