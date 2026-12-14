import AppendixJ.ExactDomain
import AppendixJ.MinusTerminal
import AppendixJ.NormalEnd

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

def TL2_0 (a r : ℂ) (z : V) : ℂ :=
      ((-3*a^(3:ℕ)-3*a)*z 5 +
      ((-a^(2:ℕ)-1)*z 8 +
      (a^(4:ℕ)+7*a^(2:ℕ)*r-a^(2:ℕ)+r)/(2*a^(2:ℕ))*z 13))

theorem readTL2_0 (z : V) :
    varC a z (lastField (metric s u) bx qx tx 2 0) =
      TL2_0 a r z := by
  rw [end20 c.spec]
  simp only [terminalLin,tail20,TL2_0]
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
