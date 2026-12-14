import AppendixJ.ThirdCollect35

namespace Ericksen.AppendixJ.Third
noncomputable section
set_option maxHeartbeats 16000000
set_option maxRecDepth 16000
variable {m p a : ℂ}

theorem value35_0 (d : Factors m p a) :
    (a^2*p+1)*term35_0 m p a + term35_4 m p a*fifthX m p a +
      term35_6 m p a*eighthX m p a =
      (a^2*p+1)*(Balance.binary m p a 1).xxx := by
  simp [term35_0, term35_4, term35_6, fifthX, eighthX, Balance.binary, Balance.primary, Balance.head,
    Balance.multipliers, Balance.column0]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit1 := mul_inv_cancel₀ d.hp
  have unit2 := mul_inv_cancel₀ d.jm
  have unit5 := mul_inv_cancel₀ d.ha
  linear_combination
    (-p^2*m*a^4*((m + 1)⁻¹)*(a⁻¹) - p*m*a^4*((m + 1)⁻¹)*(a⁻¹) + p*m*a^2*(p⁻¹)*((m + 1)⁻¹)*(a⁻¹) - p*m*a^2*((m
    + 1)⁻¹)*(a⁻¹) + p*a^4*((m + 1)⁻¹)*(a⁻¹) - m*a^2*((m + 1)⁻¹)*(a⁻¹) + 3*m*(p⁻¹)*((m + 1)⁻¹)*(a⁻¹) +
    a^4*((m + 1)⁻¹)*(a⁻¹) - a^3*((m + 1)⁻¹) + 2*a^2*(p⁻¹)*((m + 1)⁻¹)*(a⁻¹) + a^2*((m + 1)⁻¹)*(a⁻¹)) * unit1 +
    (-p^2*a^4*(a⁻¹) - p*a^4*(a⁻¹) - p*a^2*(a⁻¹) - a^2*(a⁻¹)) * unit2 +
    (p^2*a^3*((m + 1)⁻¹) - p^2*a^3 + 2*p*a^3*((m + 1)⁻¹) - p*a^3 + p*a*((m + 1)⁻¹) - p*a + a^3*((m + 1)⁻¹) +
    a*(p⁻¹)*((m + 1)⁻¹) + 2*a*((m + 1)⁻¹) - a) * unit5 +
    (p^2*m*a^2*(p⁻¹)*((m + 1)⁻¹)*(a⁻¹) + 3*p^2*a^4*(p⁻¹)*((m + 1)⁻¹)*(a⁻¹) + p*m*a^2*(p⁻¹)*((m + 1)⁻¹)*(a⁻¹)
    - 3*p*m*(p⁻¹)*((m + 1)⁻¹)*(a⁻¹) + 3*p*a^4*(p⁻¹)*((m + 1)⁻¹)*(a⁻¹) - p*a^2*(p⁻¹)*((m + 1)⁻¹)*(a⁻¹) -
    3*m*(p⁻¹)*((m + 1)⁻¹)*(a⁻¹) - a^2*(p⁻¹)*((m + 1)⁻¹)*(a⁻¹)) * (mul_inv_cancel₀ d.plus)

theorem value35_1 (d : Factors m p a) :
    (a^2*p+1)*term35_1 m p a + term35_5 m p a*fifthX m p a +
      term35_7 m p a*eighthX m p a =
      (a^2*p+1)*(Balance.binary m p a 1).xxt*(2*a) := by
  simp [term35_1, term35_5, term35_7, fifthX, eighthX, Balance.binary, Balance.primary, Balance.head,
    Balance.multipliers, Balance.column0]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit1 := mul_inv_cancel₀ d.hp
  have unit5 := mul_inv_cancel₀ d.ha
  linear_combination
    (4*p*a^3*(a⁻¹) + 4*a^3*(a⁻¹) - 4*a^2 + 4*a*(a⁻¹)) * unit1 +
    (4*p*a^2 + 4*a^2 + 4*(p⁻¹) + 4) * unit5

theorem value35_2 (d : Factors m p a) :
    (a^2*p+1)*term35_2 m p a + term35_4 m p a*fifthT m p a +
      term35_6 m p a*eighthT m p a =
      (a^2*p+1)*(Balance.binary m p a 1).xtt*(2*a)^2 := by
  simp [term35_2, term35_4, term35_6, fifthT, eighthT, Balance.binary, Balance.primary, Balance.head,
    Balance.multipliers, Balance.column0]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit1 := mul_inv_cancel₀ d.hp
  have unit3 := mul_inv_cancel₀ d.jp
  have unit5 := mul_inv_cancel₀ d.ha
  linear_combination
    (4*p^2*a^6*((p + 1)⁻¹)*(a⁻¹)^3 - 4*p^2*a^4*((p + 1)⁻¹)*(a⁻¹) + 4*p*a^6*((p + 1)⁻¹)*(a⁻¹)^3 - 4*p*a^4*((p
    + 1)⁻¹)*(a⁻¹) + 4*p*a^2*(p⁻¹)*((p + 1)⁻¹)*(a⁻¹) - 4*a^2*((p + 1)⁻¹)*(a⁻¹)^3 + 4*(p⁻¹)*((p +
    1)⁻¹)*(a⁻¹) + 4*((p + 1)⁻¹)*(a⁻¹)) * unit1 +
    (4*p*a^6*(a⁻¹)^3 - 4*p*a^4*(a⁻¹)) * unit3 +
    (4*p*a^5*(a⁻¹)^2 + 4*p*a^4*(a⁻¹) - 4*a*(p⁻¹)*((p + 1)⁻¹)*(a⁻¹)^2 - 4*a*((p + 1)⁻¹)*(a⁻¹)^2 - 4*(p⁻¹)*((p
    + 1)⁻¹)*(a⁻¹) - 4*((p + 1)⁻¹)*(a⁻¹)) * unit5

theorem value35_3 (_d : Factors m p a) :
    (a^2*p+1)*term35_3 m p a + term35_5 m p a*fifthT m p a +
      term35_7 m p a*eighthT m p a =
      (a^2*p+1)*(Balance.binary m p a 1).ttt*(2*a)^3 := by
  simp [term35_3, term35_5, term35_7, fifthT, eighthT, Balance.binary, Balance.primary, Balance.head,
    Balance.multipliers, Balance.column0]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]

theorem match35 (d : Factors m p a) (x t : ℂ) :
    residual35 m p a x t (fifth m p a x t) (eighth m p a x t) =
      (Balance.binary m p a 1).value x (2*a*t) := by
  rw [collect35]
  exact substitute d _ _ _ _ _ _ _ _ _ (value35_0 d) (value35_1 d)
    (value35_2 d) (value35_3 d) x t

end
end Ericksen.AppendixJ.Third
