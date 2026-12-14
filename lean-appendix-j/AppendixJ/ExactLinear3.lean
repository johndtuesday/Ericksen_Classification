import AppendixJ.ExactDomain
import AppendixJ.NormalForcing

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

def L3 (a _r : ℂ) (z : V) : ℂ :=
      ((-a*z 3 +
      (a^(2:ℕ)*z 4 +
      z 6)) +
      ((-a*z 7 +
      -2*z 10) +
      (-2*a*z 11 +
      -a*z 12)))

theorem readL3 (z : V) :
    varC a z (forceAt (metric s u) bx qx 3) =
      L3 a r z := by
  rw [Normal.forcing c.spec a z 3]
  simp only [forceLin,L3]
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
