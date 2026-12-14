import AppendixJ.ThirdReadings

namespace Ericksen.AppendixJ.Third
noncomputable section
set_option maxHeartbeats 16000000
set_option maxRecDepth 16000
variable {m p a : ℂ}

structure Factors (m p a : ℂ) : Prop where
  hm : m ≠ 0
  hp : p ≠ 0
  jm : m+1 ≠ 0
  jp : p+1 ≠ 0
  ha : a ≠ 0
  minus : a^2*p-1 ≠ 0
  plus : a^2*p+1 ≠ 0

/-- The four entries describe the two-coordinate correction after
multiplication by the common signed divisor. -/
def fifthX (m : ℂ) (p : ℂ) (a : ℂ) : ℂ :=
  1/2*p*m*((m + 1)⁻¹) + 3/4*p*a^2*((m + 1)⁻¹) + 1/4*((m + 1)⁻¹)

def fifthT (_m : ℂ) (p : ℂ) (a : ℂ) : ℂ :=
  p^2*a^2*((p + 1)⁻¹) + p*((p + 1)⁻¹)

def eighthX (m : ℂ) (p : ℂ) (a : ℂ) : ℂ :=
  -1/4*p^2*m*a^2*(p⁻¹)*((m + 1)⁻¹)*(a⁻¹) - 3/4*p*m*(p⁻¹)*((m + 1)⁻¹)*(a⁻¹) - 1/2*p*a^2*(p⁻¹)*((m +
    1)⁻¹)*(a⁻¹)

def eighthT (_m : ℂ) (p : ℂ) (a : ℂ) : ℂ :=
  -p^2*a^2*(p⁻¹)*((p + 1)⁻¹)*(a⁻¹) - p*(p⁻¹)*((p + 1)⁻¹)*(a⁻¹)

theorem fifth_clear (d : Factors m p a) (x t : ℂ) :
    (a^2*p+1)*fifth m p a x t = fifthX m p a*x^2 + fifthT m p a*t^2 := by
  unfold fifth
  rw [show ∀ y : ℂ, (a^2*p+1)*(y/(4*(a^2*p+1))) = y/4 from by
    intro y; field_simp [d.plus]; ring]
  unfold right₁ right₂ fifthX fifthT
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem eighth_clear (d : Factors m p a) (x t : ℂ) :
    (a^2*p+1)*eighth m p a x t = eighthX m p a*x^2 + eighthT m p a*t^2 := by
  unfold eighth
  rw [show ∀ y : ℂ, (a^2*p+1)*(y/(4*(a^2*p+1)*p*a)) = y/(4*p*a) from by
    intro y; field_simp [d.plus,d.hp,d.ha]; ring]
  unfold right₁ right₂ eighthX eighthT
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

def terms (A B C D E F G H x t u₅ u₈ : ℂ) :=
  A*x^3 + B*x^2*t + C*x*t^2 + D*t^3 + (E*x+F*t)*u₅ + (G*x+H*t)*u₈

theorem substitute (d : Factors m p a) (A B C D E F G H : ℂ) (q : Polar.Binary)
    (h₀ : (a^2*p+1)*A + E*fifthX m p a + G*eighthX m p a = (a^2*p+1)*q.xxx)
    (h₁ : (a^2*p+1)*B + F*fifthX m p a + H*eighthX m p a = (a^2*p+1)*q.xxt*(2*a))
    (h₂ : (a^2*p+1)*C + E*fifthT m p a + G*eighthT m p a = (a^2*p+1)*q.xtt*(2*a)^2)
    (h₃ : (a^2*p+1)*D + F*fifthT m p a + H*eighthT m p a = (a^2*p+1)*q.ttt*(2*a)^3)
    (x t : ℂ) :
    terms A B C D E F G H x t (fifth m p a x t) (eighth m p a x t) = q.value x (2*a*t) := by
  apply mul_left_cancel₀ d.plus
  unfold terms Polar.Binary.value
  linear_combination x^3*h₀ + x^2*t*h₁ + x*t^2*h₂ + t^3*h₃ +
    (E*x+F*t)*fifth_clear d x t + (G*x+H*t)*eighth_clear d x t

end
end Ericksen.AppendixJ.Third
