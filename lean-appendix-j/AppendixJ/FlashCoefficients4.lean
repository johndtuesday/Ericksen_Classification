import AppendixJ.FlashScalars

namespace Ericksen.AppendixJ.Collision
open MvPolynomial Jet Section Radix
noncomputable section
set_option maxHeartbeats 40000000
set_option maxRecDepth 32000
set_option synthInstance.maxHeartbeats 260000
variable {s u : ℝ} {a : ℂ}

theorem eq36 (b : Place s u a) : w36.read a = ((((((s:ℂ)) - ((u:ℂ))))⁻¹ * (((-(3 * ((1:ℂ)))) / 4) + ((3 * ((u:ℂ))) / 4))) : ℂ) := by
  have n := b.nz
  have p := b.plus
  have g := b.gap
  have d := b.diff
  try simp only [b.shift,b.complement,b.wide,b.left,b.right]
  try simp only [b.ratio,b.first,b.last]
  simp only [Ratio.read,w36,base,Form.read,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero,
    div_eq_mul_inv,mul_inv_rev,inv_neg,inv_inv,neg_neg,← inv_pow]
  first | ring1 | (field_simp [n,p,d,g]; all_goals ring)

theorem eq37 (b : Place s u a) : w37.read a = (((((1:ℂ)))⁻¹ * ((((s:ℂ)) - ((u:ℂ))))⁻¹ * (((((s:ℂ)) ^ 2) / 4) - ((((1:ℂ)) * ((u:ℂ))) / 4))) : ℂ) := by
  have n := b.nz
  have p := b.plus
  have g := b.gap
  have d := b.diff
  try simp only [b.shift,b.complement,b.wide,b.left,b.right]
  try simp only [b.ratio,b.first,b.last]
  simp only [Ratio.read,w37,base,Form.read,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero,
    div_eq_mul_inv,mul_inv_rev,inv_neg,inv_inv,neg_neg,← inv_pow]
  first | ring1 | (field_simp [n,p,d,g]; all_goals ring)

theorem eq38 (b : Place s u a) : w38.read a = ((((((1:ℂ)) - ((u:ℂ))))⁻¹ * ((-(2 * ((s:ℂ)))) + (2 * ((u:ℂ))))) : ℂ) := by
  have n := b.nz
  have p := b.plus
  have g := b.gap
  have d := b.diff
  try simp only [b.shift,b.complement,b.wide,b.left,b.right]
  try simp only [b.ratio,b.first,b.last]
  simp only [Ratio.read,w38,base,Form.read,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero,
    div_eq_mul_inv,mul_inv_rev,inv_neg,inv_inv,neg_neg,← inv_pow]
  first | ring1 | (field_simp [n,p,d,g]; all_goals ring)

theorem eq39 (b : Place s u a) : w39.read a = ((((u:ℂ)) * (((s:ℂ)))⁻¹ * ((((1:ℂ)) - ((u:ℂ))))⁻¹ * (((s:ℂ)) - ((1:ℂ)))) : ℂ) := by
  have n := b.nz
  have p := b.plus
  have g := b.gap
  have d := b.diff
  try simp only [b.shift,b.complement,b.wide,b.left,b.right]
  try simp only [b.ratio,b.first,b.last]
  simp only [Ratio.read,w39,base,Form.read,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero,
    div_eq_mul_inv,mul_inv_rev,inv_neg,inv_inv,neg_neg,← inv_pow]
  first | ring1 | (field_simp [n,p,d,g]; all_goals ring)

theorem eq40 (b : Place s u a) : w40.read a = (((-(((u:ℂ)) * (((s:ℂ)))⁻¹ * ((((1:ℂ)) - ((u:ℂ))))⁻¹ * (((s:ℂ)) - ((u:ℂ))))) / 4) : ℂ) := by
  have n := b.nz
  have p := b.plus
  have g := b.gap
  have d := b.diff
  try simp only [b.shift,b.complement,b.wide,b.left,b.right]
  try simp only [b.ratio,b.first,b.last]
  simp only [Ratio.read,w40,base,Form.read,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero,
    div_eq_mul_inv,mul_inv_rev,inv_neg,inv_inv,neg_neg,← inv_pow]
  first | ring1 | (field_simp [n,p,d,g]; all_goals ring)

theorem eq41 (b : Place s u a) : w41.read a = (((-(((u:ℂ)) * (((s:ℂ)))⁻¹ * ((((1:ℂ)) - ((u:ℂ))))⁻¹ * (((s:ℂ)) - ((1:ℂ))))) / 2) : ℂ) := by
  have n := b.nz
  have p := b.plus
  have g := b.gap
  have d := b.diff
  try simp only [b.shift,b.complement,b.wide,b.left,b.right]
  try simp only [b.ratio,b.first,b.last]
  simp only [Ratio.read,w41,base,Form.read,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero,
    div_eq_mul_inv,mul_inv_rev,inv_neg,inv_inv,neg_neg,← inv_pow]
  first | ring1 | (field_simp [n,p,d,g]; all_goals ring)

theorem eq42 (b : Place s u a) : w42.read a = (((((s:ℂ)))⁻¹ * ((((1:ℂ)) - ((u:ℂ))))⁻¹ * (((-(((s:ℂ)) * ((u:ℂ)))) / 4) + ((((1:ℂ)) ^ 2) / 4))) : ℂ) := by
  have n := b.nz
  have p := b.plus
  have g := b.gap
  have d := b.diff
  try simp only [b.shift,b.complement,b.wide,b.left,b.right]
  try simp only [b.ratio,b.first,b.last]
  simp only [Ratio.read,w42,base,Form.read,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero,
    div_eq_mul_inv,mul_inv_rev,inv_neg,inv_inv,neg_neg,← inv_pow]
  field_simp [n,p,d,g]
  ring_nf
  have z : a ^ 6 * 16 + a ^ 8 * 16 ≠ 0 := by
    rw [show a ^ 6 * 16 + a ^ 8 * 16 = a^6*16*(a^2+1) by ring]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ n) (by norm_num)) p
  field_simp [z]
  ring

theorem eq43 (b : Place s u a) : w43.read a = ((((((1:ℂ)) - ((u:ℂ))))⁻¹ * (((-(3 * ((s:ℂ)))) / 4) + ((3 * ((u:ℂ))) / 4))) : ℂ) := by
  have n := b.nz
  have p := b.plus
  have g := b.gap
  have d := b.diff
  try simp only [b.shift,b.complement,b.wide,b.left,b.right]
  try simp only [b.ratio,b.first,b.last]
  simp only [Ratio.read,w43,base,Form.read,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero,
    div_eq_mul_inv,mul_inv_rev,inv_neg,inv_inv,neg_neg,← inv_pow]
  first | ring1 | (field_simp [n,p,d,g]; all_goals ring)

theorem eq44 (b : Place s u a) : w44.read a = (-(labelRatio (ascending s u))/2 : ℂ) := by
  have n := b.nz
  have p := b.plus
  have g := b.gap
  have d := b.diff
  try simp only [b.shift,b.complement,b.wide,b.left,b.right]
  try simp only [b.ratio,b.first,b.last]
  simp only [Ratio.read,w44,base,Form.read,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero,
    div_eq_mul_inv,mul_inv_rev,inv_neg,inv_inv,neg_neg,← inv_pow]
  first | ring1 | (field_simp [n,p,d,g]; all_goals ring)

end
end Ericksen.AppendixJ.Collision
