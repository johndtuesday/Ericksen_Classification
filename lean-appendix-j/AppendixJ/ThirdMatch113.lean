import AppendixJ.ThirdCollect113

namespace Ericksen.AppendixJ.Third
noncomputable section
set_option maxHeartbeats 16000000
set_option maxRecDepth 16000
variable {m p a : ℂ}

theorem value113_0 (d : Factors m p a) :
    (a^2*p+1)*term113_0 m p a + term113_4 m p a*fifthX m p a +
      term113_6 m p a*eighthX m p a =
      (a^2*p+1)*(Balance.binary m p a 4).xxx := by
  simp [term113_0, term113_4, term113_6, fifthX, eighthX, Balance.binary, Balance.primary, Balance.head,
    Balance.multipliers, Balance.column0]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit1 := mul_inv_cancel₀ d.hp
  have unit2 := mul_inv_cancel₀ d.jm
  linear_combination
    (-4*m^2*a*((m + 1)⁻¹) - 2*m*a^3*((m + 1)⁻¹) + 2*a^3*((m + 1)⁻¹) - 2*a^3) * unit1 +
    (2*p^2*m*a^3 + 2*p*m*a^3 + 2*p*m*a + 2*p*a^3 + 2*m*a + 2*a^3 + 2*a*(p⁻¹) + 2*a) * unit2 +
    (-2*p^2*m^2*a^3*((m + 1)⁻¹) - 6*p^2*m*a^5*((m + 1)⁻¹) - 2*p*m^2*a^3*((m + 1)⁻¹) + 6*p*m^2*a*((m + 1)⁻¹) -
    6*p*m*a^5*((m + 1)⁻¹) + 2*p*m*a^3*((m + 1)⁻¹) + 6*m^2*a*((m + 1)⁻¹) + 2*m*a^3*((m + 1)⁻¹)) * (mul_inv_cancel₀ d.plus)

theorem value113_1 (d : Factors m p a) :
    (a^2*p+1)*term113_1 m p a + term113_5 m p a*fifthX m p a +
      term113_7 m p a*eighthX m p a =
      (a^2*p+1)*(Balance.binary m p a 4).xxt*(2*a) := by
  simp [term113_1, term113_5, term113_7, fifthX, eighthX, Balance.binary, Balance.primary, Balance.head,
    Balance.multipliers, Balance.column0]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit1 := mul_inv_cancel₀ d.hp
  have unit2 := mul_inv_cancel₀ d.jm
  have unit5 := mul_inv_cancel₀ d.ha
  linear_combination
    (4*p^2*m^2*a^5*((m + 1)⁻¹)*(a⁻¹) + 24*p*m^2*a^3*((m + 1)⁻¹)*(a⁻¹) + 8*p*m*a^5*((m + 1)⁻¹)*(a⁻¹) +
    36*m^2*a*((m + 1)⁻¹)*(a⁻¹) + 8*m^2*((m + 1)⁻¹) + 24*m*a^3*((m + 1)⁻¹)*(a⁻¹) - 8*a^2*((m + 1)⁻¹) +
    8*a^2) * unit1 +
    (4*p^2*m*a^5*(a⁻¹) - 4*p^2*a^5*(a⁻¹) + 4*p^2*a^4 + 152*p*m*a^3*(a⁻¹) + 24*p*m*a^2 + 136*p*a^5*(a⁻¹) -
    72*p*a^4 - 152*p*a^3*(a⁻¹) + 112*p*a^2 + 164*m*a*(a⁻¹) + 8*m + 152*a^3*(a⁻¹) - 96*a^2 - 164*a*(a⁻¹)
    - 8*(p⁻¹) + 124) * unit2 +
    (4*p^2*m*a^4 + 4*p^2*a^4*((m + 1)⁻¹) - 4*p^2*a^4 + 152*p*m*a^2 - 136*p*a^4*((m + 1)⁻¹) + 136*p*a^4 +
    152*p*a^2*((m + 1)⁻¹) - 152*p*a^2 + 164*m - 152*a^2*((m + 1)⁻¹) + 152*a^2 + 164*((m + 1)⁻¹) - 164) * unit5

theorem value113_2 (d : Factors m p a) :
    (a^2*p+1)*term113_2 m p a + term113_4 m p a*fifthT m p a +
      term113_6 m p a*eighthT m p a =
      (a^2*p+1)*(Balance.binary m p a 4).xtt*(2*a)^2 := by
  simp [term113_2, term113_4, term113_6, fifthT, eighthT, Balance.binary, Balance.primary, Balance.head,
    Balance.multipliers, Balance.column0]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit1 := mul_inv_cancel₀ d.hp
  have unit3 := mul_inv_cancel₀ d.jp
  have unit5 := mul_inv_cancel₀ d.ha
  linear_combination
    (-8*p*m*a^3*((p + 1)⁻¹) - 8*m*a*((p + 1)⁻¹)) * unit1 +
    (-8*p^2*m*a^7*(a⁻¹)^2 + 8*p^2*m*a^5 + 8*m*a^3*(a⁻¹)^2 - 8*m*a) * unit3 +
    (-8*p^2*m*a^6*(a⁻¹) - 8*p^2*m*a^5 + 8*m*a^2*(a⁻¹) + 8*m*a) * unit5

theorem value113_3 (d : Factors m p a) :
    (a^2*p+1)*term113_3 m p a + term113_5 m p a*fifthT m p a +
      term113_7 m p a*eighthT m p a =
      (a^2*p+1)*(Balance.binary m p a 4).ttt*(2*a)^3 := by
  simp [term113_3, term113_5, term113_7, fifthT, eighthT, Balance.binary, Balance.primary, Balance.head,
    Balance.multipliers, Balance.column0]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit1 := mul_inv_cancel₀ d.hp
  have unit3 := mul_inv_cancel₀ d.jp
  have unit5 := mul_inv_cancel₀ d.ha
  linear_combination
    (16*p^2*m*a^5*((p + 1)⁻¹)*(a⁻¹) + 64*p*m*a^3*((p + 1)⁻¹)*(a⁻¹) + 16*p*m*a^2*((p + 1)⁻¹) + 48*m*a*((p +
    1)⁻¹)*(a⁻¹) + 16*m*((p + 1)⁻¹)) * unit1 +
    (16*p*m*a^5*(a⁻¹) + 48*p*m*a^4 - 16*m*a^5*(a⁻¹) + 16*m*a^4 + 64*m*a^3*(a⁻¹)) * unit3 +
    (16*p*m*a^4 + 16*m*a^4*((p + 1)⁻¹) - 16*m*a^4 - 64*m*a^2*((p + 1)⁻¹) + 64*m*a^2 + 48*m*((p + 1)⁻¹)) * unit5

theorem match113 (d : Factors m p a) (x t : ℂ) :
    residual113 m p a x t (fifth m p a x t) (eighth m p a x t) =
      (Balance.binary m p a 4).value x (2*a*t) := by
  rw [collect113]
  exact substitute d _ _ _ _ _ _ _ _ _ (value113_0 d) (value113_1 d)
    (value113_2 d) (value113_3 d) x t

end
end Ericksen.AppendixJ.Third
