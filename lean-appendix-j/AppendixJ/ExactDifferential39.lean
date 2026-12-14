import AppendixJ.ExactDomain
import AppendixJ.MinusFlat3
import AppendixJ.NormalSeed
import AppendixJ.PencilLinear

namespace Ericksen.AppendixJ.Exact
open MvPolynomial Jet Section Pivot Normal Minus
noncomputable section
set_option maxHeartbeats 42000000
set_option maxRecDepth 24000
set_option synthInstance.maxHeartbeats 300000
local notation "P" => MvPolynomial (Fin 17) ℂ
local notation "V" => Fin 17 → ℂ
variable {s u a r : ℂ}

variable (c : Domain s u a) (hr : radius s a = r)
include c hr

def HL39 (a r : ℂ) (z : V) : ℂ :=
      (((-2*a^(2:ℕ)*z 3 +
      (-2*a^(3:ℕ))/(r)*z 4) +
      (-2*a*z 6 +
      ((-2*a^(2:ℕ))/(r)*z 7 +
      -4*a*z 10))) +
      (((6*a^(2:ℕ)*r-2*a^(2:ℕ))/(r)*z 11 +
      4*a^(2:ℕ)*z 12) +
      (-2*a*z 14 +
      (2*a*z 15 +
      (a^(2:ℕ)+r)/(a)*z 16))))

theorem readHL39 (z : V) :
    varC a z (condition s u 39) =
      HL39 a r z := by
  rw [variation46 c.spec]
  simp [HL39,mul_one]
  have good : Regular a r := regular c hr
  try simp only [flipScale,neg_neg]
  try simp only [scaleDifference c hr,scaleNegative c hr,flipDifference u,flipDifference s]
  try simp only [scaleValue c hr,c.m,c.p,hr]
  try simp only [leftDifference c hr,rightDifference c hr,difference c hr]
  try simp only [spectrumLeft c hr,spectrumRight c hr]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  jet_ring good z

end
end Ericksen.AppendixJ.Exact
