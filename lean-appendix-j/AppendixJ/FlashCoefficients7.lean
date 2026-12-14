import AppendixJ.FlashScalars

namespace Ericksen.AppendixJ.Collision
open MvPolynomial Jet Section Radix
noncomputable section
set_option maxHeartbeats 40000000
set_option maxRecDepth 32000
set_option synthInstance.maxHeartbeats 260000
variable {s u : ℝ} {a : ℂ}

theorem eq63 (b : Place s u a) : w63.read a = (-1/((-labelRatio (ascending s u)) - 1) : ℂ) := by
  have n := b.nz
  have p := b.plus
  have g := b.gap
  have d := b.diff
  try simp only [b.shift,b.complement,b.wide,b.left,b.right]
  try simp only [b.ratio,b.first,b.last]
  simp only [Ratio.read,w63,base,Form.read,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero,
    div_eq_mul_inv,mul_inv_rev,inv_neg,inv_inv,neg_neg,← inv_pow]
  ring

theorem eq64 (b : Place s u a) : w64.read a = (((-labelRatio (ascending s u)) - 1)/(-labelRatio (ascending s u)) : ℂ) := by
  have n := b.nz
  have p := b.plus
  have g := b.gap
  have d := b.diff
  try simp only [b.shift,b.complement,b.wide,b.left,b.right]
  try simp only [b.ratio,b.first,b.last]
  simp only [Ratio.read,w64,base,Form.read,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero,
    div_eq_mul_inv,mul_inv_rev,inv_neg,inv_inv,neg_neg,← inv_pow]
  first | ring1 | (field_simp [n,p,d,g]; all_goals ring)

theorem eq65 (b : Place s u a) : w65.read a = (-2*((-labelRatio (ascending s u)) - 1)/(-labelRatio (ascending s u)) : ℂ) := by
  have n := b.nz
  have p := b.plus
  have g := b.gap
  have d := b.diff
  try simp only [b.shift,b.complement,b.wide,b.left,b.right]
  try simp only [b.ratio,b.first,b.last]
  simp only [Ratio.read,w65,base,Form.read,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero,
    div_eq_mul_inv,mul_inv_rev,inv_neg,inv_inv,neg_neg,← inv_pow]
  first | ring1 | (field_simp [n,p,d,g]; all_goals ring)

theorem eq66 (b : Place s u a) : w66.read a = (2*(-labelRatio (ascending s u))/((-labelRatio (ascending s u)) - 1) : ℂ) := by
  have n := b.nz
  have p := b.plus
  have g := b.gap
  have d := b.diff
  try simp only [b.shift,b.complement,b.wide,b.left,b.right]
  try simp only [b.ratio,b.first,b.last]
  simp only [Ratio.read,w66,base,Form.read,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero,
    div_eq_mul_inv,mul_inv_rev,inv_neg,inv_inv,neg_neg,← inv_pow]
  first | ring1 | (field_simp [n,p,d,g]; all_goals ring)

theorem eq67 (b : Place s u a) : w67.read a = (-1/(2*(-labelRatio (ascending s u))) : ℂ) := by
  have n := b.nz
  have p := b.plus
  have g := b.gap
  have d := b.diff
  try simp only [b.shift,b.complement,b.wide,b.left,b.right]
  try simp only [b.ratio,b.first,b.last]
  simp only [Ratio.read,w67,base,Form.read,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero,
    div_eq_mul_inv,mul_inv_rev,inv_neg,inv_inv,neg_neg,← inv_pow]
  first | ring1 | (field_simp [n,p,d,g]; all_goals ring)

theorem eq68 (b : Place s u a) : w68.read a = (2*((-labelRatio (ascending s u)) - 1)/(-labelRatio (ascending s u)) : ℂ) := by
  have n := b.nz
  have p := b.plus
  have g := b.gap
  have d := b.diff
  try simp only [b.shift,b.complement,b.wide,b.left,b.right]
  try simp only [b.ratio,b.first,b.last]
  simp only [Ratio.read,w68,base,Form.read,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero,
    div_eq_mul_inv,mul_inv_rev,inv_neg,inv_inv,neg_neg,← inv_pow]
  first | ring1 | (field_simp [n,p,d,g]; all_goals ring)

theorem eq69 (b : Place s u a) : w69.read a = (2/((-labelRatio (ascending s u)) - 1) : ℂ) := by
  have n := b.nz
  have p := b.plus
  have g := b.gap
  have d := b.diff
  try simp only [b.shift,b.complement,b.wide,b.left,b.right]
  try simp only [b.ratio,b.first,b.last]
  simp only [Ratio.read,w69,base,Form.read,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero,
    div_eq_mul_inv,mul_inv_rev,inv_neg,inv_inv,neg_neg,← inv_pow]
  ring

theorem eq70 (b : Place s u a) : w70.read a = (((-labelRatio (ascending s u)) - 1)/(2*(-labelRatio (ascending s u))) : ℂ) := by
  have n := b.nz
  have p := b.plus
  have g := b.gap
  have d := b.diff
  try simp only [b.shift,b.complement,b.wide,b.left,b.right]
  try simp only [b.ratio,b.first,b.last]
  simp only [Ratio.read,w70,base,Form.read,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero,
    div_eq_mul_inv,mul_inv_rev,inv_neg,inv_inv,neg_neg,← inv_pow]
  first | ring1 | (field_simp [n,p,d,g]; all_goals ring)

theorem eq71 (b : Place s u a) : w71.read a = (1/(2*((-labelRatio (ascending s u)) - 1)) : ℂ) := by
  have n := b.nz
  have p := b.plus
  have g := b.gap
  have d := b.diff
  try simp only [b.shift,b.complement,b.wide,b.left,b.right]
  try simp only [b.ratio,b.first,b.last]
  simp only [Ratio.read,w71,base,Form.read,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero,
    div_eq_mul_inv,mul_inv_rev,inv_neg,inv_inv,neg_neg,← inv_pow]
  first | ring1 | (field_simp [n,p,d,g]; all_goals ring)

end
end Ericksen.AppendixJ.Collision
