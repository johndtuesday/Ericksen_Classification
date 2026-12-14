import AppendixJ.UnmixDomain
import AppendixJ.NormalForcing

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

def L2 (h _s : ℂ) (z : V) : ℂ :=
      ((-2*h)/(h-1)*z 3 +
      ((-4*h)/(h-1)*z 7 +
      (-8*h)/(h-1)*z 11))

theorem readL2 (z : V) :
    varC 0 z (forceAt (metric s u) bx qx 2) =
      L2 h s z := by
  rw [Normal.forcing spec 0 z 2]
  simp [forceLin,L2]
  have good : Check.Regular h s := regular spec e
  try simp only [flipScale,neg_neg]
  try simp only [gapValue spec e,ratioValue spec e,e,flipNegative h,flipDifference u,flipDifference s]
  try simp only [rightDifference spec e,difference spec e]
  try simp only [spectrumRight spec e]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  unmixed_ring good z

end
end Ericksen.AppendixJ.Unmixed
