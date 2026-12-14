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

def TL0_0 (a _r : ℂ) (z : V) : ℂ :=
      ((-2*a*z 3 +
      2*a^(2:ℕ)*z 4) +
      (z 10 +
      (-a*z 11 +
      3*z 15)))

theorem readTL0_0 (z : V) :
    varC a z (lastField (metric s u) bx qx tx 0 0) =
      TL0_0 a r z := by
  rw [Normal.end00 c.spec (Normal.forcing c.spec a)]
  simp only [terminalLin,tail20,TL0_0]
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
