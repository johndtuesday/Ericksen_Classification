import AppendixJ.FlashScalars

namespace Ericksen.AppendixJ.Collision
open MvPolynomial Jet Section Radix
noncomputable section
set_option maxHeartbeats 40000000
set_option maxRecDepth 32000
set_option synthInstance.maxHeartbeats 260000
variable {s u : ℝ} {a : ℂ}

theorem eq72 (b : Place s u a) : w72.read a = (1/(2*(-labelRatio (ascending s u))) : ℂ) := by
  have n := b.nz
  have p := b.plus
  have g := b.gap
  have d := b.diff
  try simp only [b.shift,b.complement,b.wide,b.left,b.right]
  try simp only [b.ratio,b.first,b.last]
  simp only [Ratio.read,w72,base,Form.read,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero,
    div_eq_mul_inv,mul_inv_rev,inv_neg,inv_inv,neg_neg,← inv_pow]
  first | ring1 | (field_simp [n,p,d,g]; all_goals ring)

end
end Ericksen.AppendixJ.Collision
