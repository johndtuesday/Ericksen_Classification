import AppendixJ.FlashScalars

namespace Ericksen.AppendixJ.Collision
open MvPolynomial Jet Section Radix
noncomputable section
set_option maxHeartbeats 40000000
set_option maxRecDepth 32000
set_option synthInstance.maxHeartbeats 260000
variable {s u : ℝ} {a : ℂ}

theorem eq9 (b : Place s u a) : w9.read a = (((((s:ℂ)) * (((u:ℂ)))⁻¹ * ((((s:ℂ)) - ((1:ℂ))))⁻¹ * (((s:ℂ)) - ((u:ℂ)))) / 4) : ℂ) := by
  have n := b.nz
  have p := b.plus
  have g := b.gap
  have d := b.diff
  try simp only [b.shift,b.complement,b.wide,b.left,b.right]
  try simp only [b.ratio,b.first,b.last]
  simp only [Ratio.read,w9,base,Form.read,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero,
    div_eq_mul_inv,mul_inv_rev,inv_neg,inv_inv,neg_neg,← inv_pow]
  first | ring1 | (field_simp [n,p,d,g]; all_goals ring)

theorem eq10 (b : Place s u a) : w10.read a = ((((((1:ℂ)) - ((u:ℂ))))⁻¹ * ((-(2 * ((s:ℂ)))) + (2 * ((1:ℂ))))) : ℂ) := by
  have n := b.nz
  have p := b.plus
  have g := b.gap
  have d := b.diff
  try simp only [b.shift,b.complement,b.wide,b.left,b.right]
  try simp only [b.ratio,b.first,b.last]
  simp only [Ratio.read,w10,base,Form.read,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero,
    div_eq_mul_inv,mul_inv_rev,inv_neg,inv_inv,neg_neg,← inv_pow]
  first | ring1 | (field_simp [n,p,d,g]; all_goals ring)

theorem eq11 (b : Place s u a) : w11.read a = ((((((1:ℂ)) - ((u:ℂ))))⁻¹ * ((2 * ((s:ℂ))) - (2 * ((u:ℂ))))) : ℂ) := by
  have n := b.nz
  have p := b.plus
  have g := b.gap
  have d := b.diff
  try simp only [b.shift,b.complement,b.wide,b.left,b.right]
  try simp only [b.ratio,b.first,b.last]
  simp only [Ratio.read,w11,base,Form.read,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero,
    div_eq_mul_inv,mul_inv_rev,inv_neg,inv_inv,neg_neg,← inv_pow]
  first | ring1 | (field_simp [n,p,d,g]; all_goals ring)

theorem eq12 (b : Place s u a) : w12.read a = ((-(((s:ℂ)) * (((1:ℂ)))⁻¹ * ((((s:ℂ)) - ((u:ℂ))))⁻¹ * (((1:ℂ)) - ((u:ℂ))))) : ℂ) := by
  have n := b.nz
  have p := b.plus
  have g := b.gap
  have d := b.diff
  try simp only [b.shift,b.complement,b.wide,b.left,b.right]
  try simp only [b.ratio,b.first,b.last]
  simp only [Ratio.read,w12,base,Form.read,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero,
    div_eq_mul_inv,mul_inv_rev,inv_neg,inv_inv,neg_neg,← inv_pow]
  first | ring1 | (field_simp [n,p,d,g]; all_goals ring)

theorem eq13 (b : Place s u a) : w13.read a = (((((1:ℂ)))⁻¹ * ((((s:ℂ)) - ((u:ℂ))))⁻¹ * (((-(((s:ℂ)) * ((1:ℂ)))) / 4) + ((((u:ℂ)) ^ 2) / 4))) : ℂ) := by
  have n := b.nz
  have p := b.plus
  have g := b.gap
  have d := b.diff
  try simp only [b.shift,b.complement,b.wide,b.left,b.right]
  try simp only [b.ratio,b.first,b.last]
  simp only [Ratio.read,w13,base,Form.read,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero,
    div_eq_mul_inv,mul_inv_rev,inv_neg,inv_inv,neg_neg,← inv_pow]
  ring

theorem eq14 (b : Place s u a) : w14.read a = (((((s:ℂ)) * (((1:ℂ)))⁻¹ * ((((s:ℂ)) - ((u:ℂ))))⁻¹ * (((1:ℂ)) - ((u:ℂ)))) / 2) : ℂ) := by
  have n := b.nz
  have p := b.plus
  have g := b.gap
  have d := b.diff
  try simp only [b.shift,b.complement,b.wide,b.left,b.right]
  try simp only [b.ratio,b.first,b.last]
  simp only [Ratio.read,w14,base,Form.read,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero,
    div_eq_mul_inv,mul_inv_rev,inv_neg,inv_inv,neg_neg,← inv_pow]
  first | ring1 | (field_simp [n,p,d,g]; all_goals ring)

theorem eq15 (b : Place s u a) : w15.read a = ((((((s:ℂ)) - ((u:ℂ))))⁻¹ * (((3 * ((s:ℂ))) / 4) - ((3 * ((1:ℂ))) / 4))) : ℂ) := by
  have n := b.nz
  have p := b.plus
  have g := b.gap
  have d := b.diff
  try simp only [b.shift,b.complement,b.wide,b.left,b.right]
  try simp only [b.ratio,b.first,b.last]
  simp only [Ratio.read,w15,base,Form.read,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero,
    div_eq_mul_inv,mul_inv_rev,inv_neg,inv_inv,neg_neg,← inv_pow]
  first | ring1 | (field_simp [n,p,d,g]; all_goals ring)

theorem eq16 (b : Place s u a) : w16.read a = (((((s:ℂ)) * (((1:ℂ)))⁻¹ * ((((s:ℂ)) - ((u:ℂ))))⁻¹ * (((s:ℂ)) - ((1:ℂ)))) / 4) : ℂ) := by
  have n := b.nz
  have p := b.plus
  have g := b.gap
  have d := b.diff
  try simp only [b.shift,b.complement,b.wide,b.left,b.right]
  try simp only [b.ratio,b.first,b.last]
  simp only [Ratio.read,w16,base,Form.read,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero,
    div_eq_mul_inv,mul_inv_rev,inv_neg,inv_inv,neg_neg,← inv_pow]
  first | ring1 | (field_simp [n,p,d,g]; all_goals ring)

theorem eq17 (b : Place s u a) : w17.read a = ((((((s:ℂ)) - ((1:ℂ))))⁻¹ * (((3 * ((1:ℂ))) / 4) - ((3 * ((u:ℂ))) / 4))) : ℂ) := by
  have n := b.nz
  have p := b.plus
  have g := b.gap
  have d := b.diff
  try simp only [b.shift,b.complement,b.wide,b.left,b.right]
  try simp only [b.ratio,b.first,b.last]
  simp only [Ratio.read,w17,base,Form.read,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero,
    div_eq_mul_inv,mul_inv_rev,inv_neg,inv_inv,neg_neg,← inv_pow]
  first | ring1 | (field_simp [n,p,d,g]; all_goals ring)

end
end Ericksen.AppendixJ.Collision
