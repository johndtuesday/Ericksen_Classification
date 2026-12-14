import AppendixJ.ThirdCollect192

namespace Ericksen.AppendixJ.Third
noncomputable section
set_option maxHeartbeats 16000000
set_option maxRecDepth 16000
variable {m p a : ℂ}

theorem value192_3 (d : Factors m p a) :
    (a^2*p+1)*term192_3 m p a + term192_5 m p a*fifthT m p a +
      term192_7 m p a*eighthT m p a =
      (a^2*p+1)*(Balance.binary m p a 5).ttt*(2*a)^3 := by
  simp [term192_3, term192_5, term192_7, fifthT, eighthT, Balance.binary, Balance.xxx, Balance.xxt,
    Balance.xtt]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit1 := mul_inv_cancel₀ d.hp
  have unit3 := mul_inv_cancel₀ d.jp
  have unit5 := mul_inv_cancel₀ d.ha
  linear_combination
    (-18*p^4*a^7*((p + 1)⁻¹)*(a⁻¹)*((p*a^2 - 1)⁻¹) - 18*p^3*a^7*((p + 1)⁻¹)*(a⁻¹)*((p*a^2 - 1)⁻¹) -
    46*p^3*a^5*((p + 1)⁻¹)*(a⁻¹)*((p*a^2 - 1)⁻¹) - 6*p^3*a^5*((p + 1)⁻¹)*(a⁻¹) + 6*p^3*a^4*((p +
    1)⁻¹)*((p*a^2 - 1)⁻¹) - 46*p^2*a^5*((p + 1)⁻¹)*(a⁻¹)*((p*a^2 - 1)⁻¹) - 6*p^2*a^5*((p + 1)⁻¹)*(a⁻¹) +
    6*p^2*a^4*((p + 1)⁻¹)*((p*a^2 - 1)⁻¹) - 46*p^2*a^3*((p + 1)⁻¹)*(a⁻¹)*((p*a^2 - 1)⁻¹) + 8*p^2*a^2*((p
    + 1)⁻¹)*((p*a^2 - 1)⁻¹) - 46*p*a^3*((p + 1)⁻¹)*(a⁻¹)*((p*a^2 - 1)⁻¹) + 8*p*a^2*((p + 1)⁻¹)*((p*a^2 -
    1)⁻¹) - 6*p*a^2*((p + 1)⁻¹) - 18*p*a*((p + 1)⁻¹)*(a⁻¹)*((p*a^2 - 1)⁻¹) + 6*p*a*((p + 1)⁻¹)*(a⁻¹) +
    2*p*((p + 1)⁻¹)*((p*a^2 - 1)⁻¹) - 18*a*((p + 1)⁻¹)*(a⁻¹)*((p*a^2 - 1)⁻¹) + 6*a*((p + 1)⁻¹)*(a⁻¹) +
    2*((p + 1)⁻¹)*((p*a^2 - 1)⁻¹) - 6*((p + 1)⁻¹)) * unit1 +
    (-18*p^3*a^7*(a⁻¹)*((p*a^2 - 1)⁻¹) - 30*p^3*a^6*((p*a^2 - 1)⁻¹) - 48*p^2*a^6*((p*a^2 - 1)⁻¹) -
    46*p^2*a^5*(a⁻¹)*((p*a^2 - 1)⁻¹) - 6*p^2*a^5*(a⁻¹) - 18*p^2*a^4*((p*a^2 - 1)⁻¹) + 6*p^2*a^4 -
    64*p*a^4*((p*a^2 - 1)⁻¹) - 46*p*a^3*(a⁻¹)*((p*a^2 - 1)⁻¹) + 30*p*a^2*((p*a^2 - 1)⁻¹) -
    16*a^2*((p*a^2 - 1)⁻¹) - 18*a*(a⁻¹)*((p*a^2 - 1)⁻¹) + 6*a*(a⁻¹) + 18*((p*a^2 - 1)⁻¹) - 6) * unit3 +
    (-18*p^3*a^6*((p*a^2 - 1)⁻¹) - 46*p^2*a^4*((p*a^2 - 1)⁻¹) - 6*p^2*a^4 - 46*p*a^2*((p*a^2 - 1)⁻¹) -
    18*((p*a^2 - 1)⁻¹) + 6) * unit5

end
end Ericksen.AppendixJ.Third
