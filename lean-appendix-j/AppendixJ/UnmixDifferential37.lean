import AppendixJ.UnmixDomain
import AppendixJ.MinusSeed
import AppendixJ.EndptSpecial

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

def HL37 (h s : ℂ) (z : V) : ℂ :=
      (2*h+2*s-2)/(s)*z 5

theorem readHL37 (z : V) :
    varC 0 z (condition s u 37) =
      HL37 h s z := by
  change varC 0 z (Minus.source s u 44) = _
  rw [(Minus.seed44 spec 0).2 z]
  simp [Minus.diff,Minus.slope,Pencil.v51,HL37]
  have good : Check.Regular h s := regular spec e
  try simp only [flipScale,neg_neg]
  try simp only [gapValue spec e,ratioValue spec e,e,flipNegative h,flipDifference u,flipDifference s]
  try simp only [rightDifference spec e,difference spec e]
  try simp only [spectrumRight spec e]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  unmixed_ring good z

end
end Ericksen.AppendixJ.Unmixed
