import AppendixJ.ThirdCollect53

namespace Ericksen.AppendixJ.Third
noncomputable section
set_option maxHeartbeats 16000000
set_option maxRecDepth 16000
variable {m p a : ℂ}

theorem value53_0 (d : Factors m p a) :
    (a^2*p+1)*term53_0 m p a + term53_4 m p a*fifthX m p a +
      term53_6 m p a*eighthX m p a =
      (a^2*p+1)*(Balance.binary m p a 2).xxx := by
  simp [term53_0, term53_4, term53_6, fifthX, eighthX, Balance.binary, Balance.primary, Balance.head,
    Balance.multipliers, Balance.column0]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit1 := mul_inv_cancel₀ d.hp
  have unit2 := mul_inv_cancel₀ d.jm
  have unit5 := mul_inv_cancel₀ d.ha
  linear_combination
    (-p^2*m^2*a^4*((m + 1)⁻¹)^2*(a⁻¹) - 3*p^2*m*a^6*((m + 1)⁻¹)^2*(a⁻¹) + p^2*m*a^4*((m + 1)⁻¹)^2*(a⁻¹) -
    p^2*m*a^4*((m + 1)⁻¹)*(a⁻¹) - p*m^2*a^4*((m + 1)⁻¹)^2*(a⁻¹) + 4*p*m^2*a^2*((m + 1)⁻¹)^2*(a⁻¹) -
    3*p*m*a^6*((m + 1)⁻¹)^2*(a⁻¹) + 5*p*m*a^4*((m + 1)⁻¹)^2*(a⁻¹) - p*m*a^4*((m + 1)⁻¹)*(a⁻¹) -
    p*m*a^2*(p⁻¹)*((m + 1)⁻¹)^2*(a⁻¹) + p*m*a^2*(p⁻¹)*((m + 1)⁻¹)*(a⁻¹) + 2*p*m*a^2*((m + 1)⁻¹)^2*(a⁻¹)
    - 2*p*m*a^2*((m + 1)⁻¹)*(a⁻¹) + 2*p*a^4*((m + 1)⁻¹)^2*(a⁻¹) - 2*p*a^4*((m + 1)⁻¹)*(a⁻¹) +
    4*m^2*a^2*((m + 1)⁻¹)^2*(a⁻¹) - 3*m^2*((m + 1)⁻¹)^2*(a⁻¹) + 4*m*a^4*((m + 1)⁻¹)^2*(a⁻¹) + m*a^2*((m
    + 1)⁻¹)^2*(a⁻¹) - 2*m*a^2*((m + 1)⁻¹)*(a⁻¹) + 2*m*a*((m + 1)⁻¹)^2 - 2*m*a*((m + 1)⁻¹) -
    3*m*(p⁻¹)*((m + 1)⁻¹)^2*(a⁻¹) + 3*m*(p⁻¹)*((m + 1)⁻¹)*(a⁻¹) - 3*m*((m + 1)⁻¹)^2*(a⁻¹) + 3*m*((m +
    1)⁻¹)*(a⁻¹) + 2*a^4*((m + 1)⁻¹)^2*(a⁻¹) - 2*a^4*((m + 1)⁻¹)*(a⁻¹) + 3*a^3*((m + 1)⁻¹)^2 - 3*a^3*((m
    + 1)⁻¹) - 2*a^2*(p⁻¹)*((m + 1)⁻¹)^2*(a⁻¹) + 2*a^2*(p⁻¹)*((m + 1)⁻¹)*(a⁻¹) - 2*a^2*((m +
    1)⁻¹)^2*(a⁻¹) + 2*a^2*((m + 1)⁻¹)*(a⁻¹)) * unit1 +
    (-p^2*m*a^4*((m + 1)⁻¹)*(a⁻¹) - 3*p^2*a^6*((m + 1)⁻¹)*(a⁻¹) + 2*p^2*a^4*((m + 1)⁻¹)*(a⁻¹) -
    2*p^2*a^4*(a⁻¹) - 2*p^2*a^3*((m + 1)⁻¹) + 2*p^2*a^3 - p*m*a^4*((m + 1)⁻¹)*(a⁻¹) + 4*p*m*a^2*((m +
    1)⁻¹)*(a⁻¹) - 3*p*a^6*((m + 1)⁻¹)*(a⁻¹) + 6*p*a^4*((m + 1)⁻¹)*(a⁻¹) - 2*p*a^4*(a⁻¹) - 2*p*a^3*((m +
    1)⁻¹) + 2*p*a^3 - 2*p*a^2*((m + 1)⁻¹)*(a⁻¹) + 2*p*a^2*(a⁻¹) + 2*p*a*((m + 1)⁻¹) - 2*p*a +
    4*m*a^2*((m + 1)⁻¹)*(a⁻¹) - 3*m*(p⁻¹)*((m + 1)⁻¹)*(a⁻¹) - 3*m*((m + 1)⁻¹)*(a⁻¹) + 4*a^4*((m +
    1)⁻¹)*(a⁻¹) - a^2*(p⁻¹)*((m + 1)⁻¹)*(a⁻¹) - 3*a^2*((m + 1)⁻¹)*(a⁻¹) + 2*a^2*(a⁻¹) + 2*a*((m + 1)⁻¹)
    - 2*a) * unit2 +
    (3*p^2*a^5*((m + 1)⁻¹)^2 - 3*p^2*a^5*((m + 1)⁻¹) - 2*p^2*a^3*((m + 1)⁻¹)^2 + 4*p^2*a^3*((m + 1)⁻¹) -
    2*p^2*a^3 + 3*p*a^5*((m + 1)⁻¹)^2 - 3*p*a^5*((m + 1)⁻¹) - 4*p*a^3*((m + 1)⁻¹)^2 + 6*p*a^3*((m +
    1)⁻¹) - 2*p*a^3 + 2*p*a*((m + 1)⁻¹)^2 - 4*p*a*((m + 1)⁻¹) + 2*p*a - 2*a^3*((m + 1)⁻¹)^2 + 2*a^3*((m
    + 1)⁻¹) - a*(p⁻¹)*((m + 1)⁻¹)^2 + a*(p⁻¹)*((m + 1)⁻¹) + a*((m + 1)⁻¹)^2 - 3*a*((m + 1)⁻¹) + 2*a) * unit5 +
    (-p^3*m^2*a^4*(p⁻¹)*((m + 1)⁻¹)^2*(a⁻¹) - 3*p^3*m*a^6*(p⁻¹)*((m + 1)⁻¹)^2*(a⁻¹) - p^2*m^2*a^4*(p⁻¹)*((m +
    1)⁻¹)^2*(a⁻¹) + 4*p^2*m^2*a^2*(p⁻¹)*((m + 1)⁻¹)^2*(a⁻¹) - 3*p^2*m*a^6*(p⁻¹)*((m + 1)⁻¹)^2*(a⁻¹) +
    4*p^2*m*a^4*(p⁻¹)*((m + 1)⁻¹)^2*(a⁻¹) + 4*p*m^2*a^2*(p⁻¹)*((m + 1)⁻¹)^2*(a⁻¹) - 3*p*m^2*(p⁻¹)*((m +
    1)⁻¹)^2*(a⁻¹) + 4*p*m*a^4*(p⁻¹)*((m + 1)⁻¹)^2*(a⁻¹) - p*m*a^2*(p⁻¹)*((m + 1)⁻¹)^2*(a⁻¹) -
    3*m^2*(p⁻¹)*((m + 1)⁻¹)^2*(a⁻¹) - m*a^2*(p⁻¹)*((m + 1)⁻¹)^2*(a⁻¹)) * (mul_inv_cancel₀ d.plus)

theorem value53_1 (d : Factors m p a) :
    (a^2*p+1)*term53_1 m p a + term53_5 m p a*fifthX m p a +
      term53_7 m p a*eighthX m p a =
      (a^2*p+1)*(Balance.binary m p a 2).xxt*(2*a) := by
  simp [term53_1, term53_5, term53_7, fifthX, eighthX, Balance.binary, Balance.primary, Balance.head,
    Balance.multipliers, Balance.column0]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit1 := mul_inv_cancel₀ d.hp
  have unit2 := mul_inv_cancel₀ d.jm
  have unit5 := mul_inv_cancel₀ d.ha
  linear_combination
    (-4*p^2*m*a^5*((m + 1)⁻¹)*(a⁻¹) - 4*p*m*a^5*((m + 1)⁻¹)*(a⁻¹) + 4*m*a*((m + 1)⁻¹)*(a⁻¹) + 4*a^2*((m +
    1)⁻¹) - 4*a^2) * unit1 +
    (-4*p^2*a^5*(a⁻¹) - 4*p*a^5*(a⁻¹) + 4*a*(p⁻¹)*(a⁻¹) + 4*a*(a⁻¹)) * unit2 +
    (4*p^2*a^4*((m + 1)⁻¹) - 4*p^2*a^4 + 4*p*a^4*((m + 1)⁻¹) - 4*p*a^4 - 4*(p⁻¹)*((m + 1)⁻¹) + 4*(p⁻¹) -
    4*((m + 1)⁻¹) + 4) * unit5

theorem value53_2 (d : Factors m p a) :
    (a^2*p+1)*term53_2 m p a + term53_4 m p a*fifthT m p a +
      term53_6 m p a*eighthT m p a =
      (a^2*p+1)*(Balance.binary m p a 2).xtt*(2*a)^2 := by
  simp [term53_2, term53_4, term53_6, fifthT, eighthT, Balance.binary, Balance.primary, Balance.head,
    Balance.multipliers, Balance.column0]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit1 := mul_inv_cancel₀ d.hp
  have unit2 := mul_inv_cancel₀ d.jm
  have unit3 := mul_inv_cancel₀ d.jp
  have unit5 := mul_inv_cancel₀ d.ha
  linear_combination
    (-4*p^3*m*a^8*((m + 1)⁻¹)*((p + 1)⁻¹)*(a⁻¹)^3 - 4*p^2*m*a^8*((m + 1)⁻¹)*((p + 1)⁻¹)*(a⁻¹)^3 +
    4*p^2*m*a^6*((m + 1)⁻¹)*((p + 1)⁻¹)*(a⁻¹)^3 + 4*p^2*a^4*((m + 1)⁻¹)*((p + 1)⁻¹)*(a⁻¹) -
    4*p^2*a^4*((p + 1)⁻¹)*(a⁻¹) + 4*p*m*a^6*((m + 1)⁻¹)*((p + 1)⁻¹)*(a⁻¹)^3 + 4*p*m*a^4*((m + 1)⁻¹)*((p
    + 1)⁻¹)*(a⁻¹)^3 + 4*p*a^4*((m + 1)⁻¹)*((p + 1)⁻¹)*(a⁻¹) - 4*p*a^4*((p + 1)⁻¹)*(a⁻¹) + 4*p*a^3*((m +
    1)⁻¹)*((p + 1)⁻¹) - 4*p*a^3*((p + 1)⁻¹) - 4*p*a^2*(p⁻¹)*((m + 1)⁻¹)*((p + 1)⁻¹)*(a⁻¹) +
    4*p*a^2*(p⁻¹)*((p + 1)⁻¹)*(a⁻¹) + 4*m*a^4*((m + 1)⁻¹)*((p + 1)⁻¹)*(a⁻¹)^3 - 4*m*a^2*((m + 1)⁻¹)*((p
    + 1)⁻¹)*(a⁻¹)^3 + 4*a*((m + 1)⁻¹)*((p + 1)⁻¹) - 4*a*((p + 1)⁻¹) - 4*(p⁻¹)*((m + 1)⁻¹)*((p +
    1)⁻¹)*(a⁻¹) + 4*(p⁻¹)*((p + 1)⁻¹)*(a⁻¹) - 4*((m + 1)⁻¹)*((p + 1)⁻¹)*(a⁻¹) + 4*((p + 1)⁻¹)*(a⁻¹)) * unit1 +
    (-4*p^3*a^8*((p + 1)⁻¹)*(a⁻¹)^3 - 4*p^2*a^8*((p + 1)⁻¹)*(a⁻¹)^3 + 4*p^2*a^6*((p + 1)⁻¹)*(a⁻¹)^3 +
    4*p*a^6*((p + 1)⁻¹)*(a⁻¹)^3 + 4*p*a^4*((p + 1)⁻¹)*(a⁻¹)^3 + 4*a^4*((p + 1)⁻¹)*(a⁻¹)^3 -
    4*a^2*(p⁻¹)*((p + 1)⁻¹)*(a⁻¹)^3 - 4*a^2*((p + 1)⁻¹)*(a⁻¹)^3) * unit2 +
    (4*p^2*a^8*((m + 1)⁻¹)*(a⁻¹)^3 - 4*p^2*a^8*(a⁻¹)^3 - 4*p^2*a^5*((m + 1)⁻¹) + 4*p^2*a^5 - 4*p*a^6*((m +
    1)⁻¹)*(a⁻¹)^3 + 4*p*a^6*(a⁻¹)^3 + 4*p*a^4*((m + 1)⁻¹)*(a⁻¹) - 4*p*a^4*(a⁻¹) - 4*a^4*((m +
    1)⁻¹)*(a⁻¹)^3 + 4*a^4*(a⁻¹)^3 + 4*a*((m + 1)⁻¹) - 4*a) * unit3 +
    (4*p^2*a^7*((m + 1)⁻¹)*(a⁻¹)^2 - 4*p^2*a^7*(a⁻¹)^2 + 4*p^2*a^6*((m + 1)⁻¹)*(a⁻¹) - 4*p^2*a^6*(a⁻¹) +
    4*p^2*a^5*((m + 1)⁻¹) - 4*p^2*a^5 - 4*p*a^5*((m + 1)⁻¹)*(a⁻¹)^2 + 4*p*a^5*(a⁻¹)^2 - 4*p*a^4*((m +
    1)⁻¹)*(a⁻¹) + 4*p*a^4*(a⁻¹) - 4*a^3*((m + 1)⁻¹)*(a⁻¹)^2 + 4*a^3*(a⁻¹)^2 - 4*a^2*((m + 1)⁻¹)*(a⁻¹) +
    4*a^2*(a⁻¹) + 4*a*(p⁻¹)*((m + 1)⁻¹)*((p + 1)⁻¹)*(a⁻¹)^2 - 4*a*(p⁻¹)*((p + 1)⁻¹)*(a⁻¹)^2 + 4*a*((m +
    1)⁻¹)*((p + 1)⁻¹)*(a⁻¹)^2 - 4*a*((m + 1)⁻¹) - 4*a*((p + 1)⁻¹)*(a⁻¹)^2 + 4*a + 4*(p⁻¹)*((m +
    1)⁻¹)*((p + 1)⁻¹)*(a⁻¹) - 4*(p⁻¹)*((p + 1)⁻¹)*(a⁻¹) + 4*((m + 1)⁻¹)*((p + 1)⁻¹)*(a⁻¹) - 4*((p +
    1)⁻¹)*(a⁻¹)) * unit5

theorem value53_3 (_d : Factors m p a) :
    (a^2*p+1)*term53_3 m p a + term53_5 m p a*fifthT m p a +
      term53_7 m p a*eighthT m p a =
      (a^2*p+1)*(Balance.binary m p a 2).ttt*(2*a)^3 := by
  simp [term53_3, term53_5, term53_7, fifthT, eighthT, Balance.binary, Balance.primary, Balance.head,
    Balance.multipliers, Balance.column0]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]

theorem match53 (d : Factors m p a) (x t : ℂ) :
    residual53 m p a x t (fifth m p a x t) (eighth m p a x t) =
      (Balance.binary m p a 2).value x (2*a*t) := by
  rw [collect53]
  exact substitute d _ _ _ _ _ _ _ _ _ (value53_0 d) (value53_1 d)
    (value53_2 d) (value53_3 d) x t

end
end Ericksen.AppendixJ.Third
