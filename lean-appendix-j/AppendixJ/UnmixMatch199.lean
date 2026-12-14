import AppendixJ.EndptEntry
import AppendixJ.UnmixSpatial0_40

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

theorem corrected199 (z : V) :
    quad 0 z (Ends.corrected s u 0 199) = Dv0_40 h s z :=
  readDv0_40 spec e z

open Radix
omit spec e in
theorem comparison199 {s u : ℝ} (spec : Angle.Simple s u) : Ends.Entry s u 38 := by
  intro z
  change Ends.co (Gap.polynomial [[0,-1,1]]) (Ends.height s u) u *
    quad 0 (Ends.plane (Ends.half s u) z) (Ends.corrected s u 0 199) =
    (1) * Ends.value (Ends.height s u) u z Ends.q199
  rw [corrected199 spec rfl]
  simp [Ends.co,Ends.value,Ends.q199,Gap.polynomial,Gap.horner,Gap.integer,Form.read,
    Ends.height_cast,Ends.plane,Ends.half,Dv0_40]
  generalize e : Pivot.scale (s : ℂ) u = h
  have good : Check.Regular h (s : ℂ) := regular spec e
  try simp only [flipScale,neg_neg]
  try simp only [gapValue spec e,ratioValue spec e,e,flipNegative h,flipDifference (u : ℂ),flipDifference (s : ℂ)]
  try simp only [rightDifference spec e,difference spec e]
  try simp only [spectrumRight spec e]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  unmixed_ring good z

end
end Ericksen.AppendixJ.Unmixed
