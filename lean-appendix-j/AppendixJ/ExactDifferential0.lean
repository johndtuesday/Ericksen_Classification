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

def HL0 (a r : ℂ) (z : V) : ℂ :=
      (((-8*a^(2:ℕ)*z 3 +
      (-8*a^(3:ℕ))/(r)*z 4) +
      (-8*a*z 6 +
      ((-8*a^(2:ℕ))/(r)*z 7 +
      -4*a*z 10))) +
      (((-12*a^(2:ℕ)*r-8*a^(2:ℕ))/(r)*z 11 +
      -8*a^(2:ℕ)*z 12) +
      (4*a*z 14 +
      (-4*a*z 15 +
      (-2*a^(2:ℕ)-2*r)/(a)*z 16))))

theorem readHL0 (z : V) :
    varC a z (condition s u 0) =
      HL0 a r z := by
  rw [row7 c.spec (Normal.forcing c.spec a)]
  simp [HL0,profile,Pivot.first,delta]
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
