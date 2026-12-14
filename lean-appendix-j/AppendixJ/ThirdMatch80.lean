import AppendixJ.ThirdCollect80

namespace Ericksen.AppendixJ.Third
noncomputable section
set_option maxHeartbeats 16000000
set_option maxRecDepth 16000
variable {m p a : ℂ}

theorem value80_0 (_d : Factors m p a) :
    (a^2*p+1)*term80_0 m p a + term80_4 m p a*fifthX m p a +
      term80_6 m p a*eighthX m p a =
      (a^2*p+1)*(Balance.binary m p a 3).xxx := by
  simp [term80_0, term80_4, term80_6, fifthX, eighthX, Balance.binary, Balance.primary, Balance.head,
    Balance.multipliers, Balance.column0]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]

theorem value80_1 (d : Factors m p a) :
    (a^2*p+1)*term80_1 m p a + term80_5 m p a*fifthX m p a +
      term80_7 m p a*eighthX m p a =
      (a^2*p+1)*(Balance.binary m p a 3).xxt*(2*a) := by
  simp [term80_1, term80_5, term80_7, fifthX, eighthX, Balance.binary, Balance.primary, Balance.head,
    Balance.multipliers, Balance.column0]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit2 := mul_inv_cancel₀ d.jm
  linear_combination
    (-128*p*a^3 - 128*a) * unit2

theorem value80_2 (_d : Factors m p a) :
    (a^2*p+1)*term80_2 m p a + term80_4 m p a*fifthT m p a +
      term80_6 m p a*eighthT m p a =
      (a^2*p+1)*(Balance.binary m p a 3).xtt*(2*a)^2 := by
  simp [term80_2, term80_4, term80_6, fifthT, eighthT, Balance.binary, Balance.primary, Balance.head,
    Balance.multipliers, Balance.column0]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]

theorem value80_3 (_d : Factors m p a) :
    (a^2*p+1)*term80_3 m p a + term80_5 m p a*fifthT m p a +
      term80_7 m p a*eighthT m p a =
      (a^2*p+1)*(Balance.binary m p a 3).ttt*(2*a)^3 := by
  simp [term80_3, term80_5, term80_7, fifthT, eighthT, Balance.binary, Balance.primary, Balance.head,
    Balance.multipliers, Balance.column0]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]

theorem match80 (d : Factors m p a) (x t : ℂ) :
    residual80 m p a x t (fifth m p a x t) (eighth m p a x t) =
      (Balance.binary m p a 3).value x (2*a*t) := by
  rw [collect80]
  exact substitute d _ _ _ _ _ _ _ _ _ (value80_0 d) (value80_1 d)
    (value80_2 d) (value80_3 d) x t

end
end Ericksen.AppendixJ.Third
