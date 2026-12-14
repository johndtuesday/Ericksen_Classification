import AppendixJ.UnmixDomain
import AppendixJ.MinusTerminal
import AppendixJ.NormalEnd
import AppendixJ.QuadTerminal

namespace Ericksen.AppendixJ.Unmixed
open MvPolynomial Jet Section Pivot Normal Quadratic Minus
noncomputable section
set_option maxHeartbeats 42000000
set_option maxRecDepth 24000
set_option synthInstance.maxHeartbeats 300000
local notation "P" => MvPolynomial (Fin 17) ℂ
local notation "V" => Fin 17 → ℂ
variable {s u h : ℂ}

variable (spec : Angle.Simple s u) (e : Pivot.scale s u = h)
include spec e

def TL1_0 (h s : ℂ) (z : V) : ℂ :=
      ((2)/(h-1)*z 7 +
      ((2)/(h-1)*z 11 +
      (1-h)/(s)*z 12))

theorem readTL1_0 (z : V) :
    varC 0 z (lastField (metric s u) bx qx tx 1 0) =
      TL1_0 h s z := by
  rw [Normal.end10 spec (Normal.forcing spec 0)]
  simp [terminalLin,tail20,TL1_0]
  have good : Check.Regular h s := regular spec e
  try simp only [flipScale,neg_neg]
  try simp only [gapValue spec e,ratioValue spec e,e,flipNegative h,flipDifference u,flipDifference s]
  try simp only [rightDifference spec e,difference spec e]
  try simp only [spectrumRight spec e]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  unmixed_ring good z

end
end Ericksen.AppendixJ.Unmixed
