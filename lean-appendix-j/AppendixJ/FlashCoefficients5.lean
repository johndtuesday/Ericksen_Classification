import AppendixJ.FlashScalars

namespace Ericksen.AppendixJ.Collision
open MvPolynomial Jet Section Radix
noncomputable section
set_option maxHeartbeats 40000000
set_option maxRecDepth 32000
set_option synthInstance.maxHeartbeats 260000
variable {s u : ℝ} {a : ℂ}

theorem eq45 (b : Place s u a) : w45.read a = (-2*(labelRatio (ascending s u)) : ℂ) := by
  have n := b.nz
  have p := b.plus
  have g := b.gap
  have d := b.diff
  try simp only [b.shift,b.complement,b.wide,b.left,b.right]
  try simp only [b.ratio,b.first,b.last]
  simp only [Ratio.read,w45,base,Form.read,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero,
    div_eq_mul_inv,mul_inv_rev,inv_neg,inv_inv,neg_neg,← inv_pow]
  first | ring1 | (field_simp [n,p,d,g]; all_goals ring)

theorem eq46 (b : Place s u a) : w46.read a = (2*((labelRatio (ascending s u)) + 1) : ℂ) := by
  have n := b.nz
  have p := b.plus
  have g := b.gap
  have d := b.diff
  try simp only [b.shift,b.complement,b.wide,b.left,b.right]
  try simp only [b.ratio,b.first,b.last]
  simp only [Ratio.read,w46,base,Form.read,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero,
    div_eq_mul_inv,mul_inv_rev,inv_neg,inv_inv,neg_neg,← inv_pow]
  first | ring1 | (field_simp [n,p,d,g]; all_goals ring)

theorem eq47 (b : Place s u a) : w47.read a = (-1 : ℂ) := by
  have n := b.nz
  have p := b.plus
  have g := b.gap
  have d := b.diff
  try simp only [b.shift,b.complement,b.wide,b.left,b.right]
  try simp only [b.ratio,b.first,b.last]
  simp only [Ratio.read,w47,base,Form.read,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero,
    div_eq_mul_inv,mul_inv_rev,inv_neg,inv_inv,neg_neg,← inv_pow]
  ring

theorem eq48 (b : Place s u a) : w48.read a = (2*(labelRatio (ascending s u))/((labelRatio (ascending s u)) + 1) : ℂ) := by
  have n := b.nz
  have p := b.plus
  have g := b.gap
  have d := b.diff
  try simp only [b.shift,b.complement,b.wide,b.left,b.right]
  try simp only [b.ratio,b.first,b.last]
  simp only [Ratio.read,w48,base,Form.read,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero,
    div_eq_mul_inv,mul_inv_rev,inv_neg,inv_inv,neg_neg,← inv_pow]
  first | ring1 | (field_simp [n,p,d,g]; all_goals ring)

theorem eq49 (b : Place s u a) : w49.read a = (-2/((labelRatio (ascending s u)) + 1) : ℂ) := by
  have n := b.nz
  have p := b.plus
  have g := b.gap
  have d := b.diff
  try simp only [b.shift,b.complement,b.wide,b.left,b.right]
  try simp only [b.ratio,b.first,b.last]
  simp only [Ratio.read,w49,base,Form.read,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero,
    div_eq_mul_inv,mul_inv_rev,inv_neg,inv_inv,neg_neg,← inv_pow]
  ring

theorem eq50 (b : Place s u a) : w50.read a = (-(labelRatio (ascending s u)) - 1 : ℂ) := by
  have n := b.nz
  have p := b.plus
  have g := b.gap
  have d := b.diff
  try simp only [b.shift,b.complement,b.wide,b.left,b.right]
  try simp only [b.ratio,b.first,b.last]
  simp only [Ratio.read,w50,base,Form.read,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero,
    div_eq_mul_inv,mul_inv_rev,inv_neg,inv_inv,neg_neg,← inv_pow]
  first | ring1 | (field_simp [n,p,d,g]; all_goals ring)

theorem eq51 (b : Place s u a) : w51.read a = (-((labelRatio (ascending s u)) + 1)/(2*(labelRatio (ascending s u))) : ℂ) := by
  have n := b.nz
  have p := b.plus
  have g := b.gap
  have d := b.diff
  try simp only [b.shift,b.complement,b.wide,b.left,b.right]
  try simp only [b.ratio,b.first,b.last]
  simp only [Ratio.read,w51,base,Form.read,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero,
    div_eq_mul_inv,mul_inv_rev,inv_neg,inv_inv,neg_neg,← inv_pow]
  first | ring1 | (field_simp [n,p,d,g]; all_goals ring)

theorem eq52 (b : Place s u a) : w52.read a = (-1/2 : ℂ) := by
  have n := b.nz
  have p := b.plus
  have g := b.gap
  have d := b.diff
  try simp only [b.shift,b.complement,b.wide,b.left,b.right]
  try simp only [b.ratio,b.first,b.last]
  simp only [Ratio.read,w52,base,Form.read,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero,
    div_eq_mul_inv,mul_inv_rev,inv_neg,inv_inv,neg_neg,← inv_pow]
  first | ring1 | (field_simp [n,p,d,g]; all_goals ring)

theorem eq53 (b : Place s u a) : w53.read a = (2/(labelRatio (ascending s u)) : ℂ) := by
  have n := b.nz
  have p := b.plus
  have g := b.gap
  have d := b.diff
  try simp only [b.shift,b.complement,b.wide,b.left,b.right]
  try simp only [b.ratio,b.first,b.last]
  simp only [Ratio.read,w53,base,Form.read,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero,
    div_eq_mul_inv,mul_inv_rev,inv_neg,inv_inv,neg_neg,← inv_pow]
  first | ring1 | (field_simp [n,p,d,g]; all_goals ring)

end
end Ericksen.AppendixJ.Collision
