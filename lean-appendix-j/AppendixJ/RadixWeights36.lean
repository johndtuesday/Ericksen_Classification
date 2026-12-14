import AppendixJ.RadixDomain

namespace Ericksen.AppendixJ.Radix
noncomputable section
set_option maxHeartbeats 6400000
set_option maxRecDepth 14000

variable {s h u : ℝ}

def c36 : Form := (.mul (.mul (.mul (.c 3) .h) .u) (.add (.sub (.mul .h .u) .h) (.c 1)))

theorem den36 (ok : Domain s h u) :
    val h u c36 = weight s h u * (((((s:ℂ) - (u:ℂ)))⁻¹ * (((-(3 * (1:ℂ))) / 4) + ((3 * (u:ℂ)) / 4)))) := by
  simp only [c36,val_add,val_mul,val_neg,val_sub,val_pow,val_h,val_u,val_nat,weight,
    Nat.cast_ofNat,Nat.cast_one]
  field_simp [ok.s0,ok.s1,ok.su,ok.u0,ok.u1,ok.h0,ok.h1,ok.rh]
  all_goals rw [ok.eq]
  all_goals ring

def c37 : Form := (.mul (.mul (.mul .h .u) (.add (.sub (.mul .h .u) .h) (.c 1))) (.sub (.add (.sub (.mul (.pow .h 2) .u) (.pow .h 2)) (.mul (.c 2) .h)) (.c 1)))

theorem den37 (ok : Domain s h u) :
    val h u c37 = weight s h u * ((((1:ℂ))⁻¹ * (((s:ℂ) - (u:ℂ)))⁻¹ * ((((s:ℂ) ^ 2) / 4) - (((1:ℂ) * (u:ℂ)) / 4)))) := by
  simp only [c37,val_add,val_mul,val_neg,val_sub,val_pow,val_h,val_u,val_nat,weight,
    Nat.cast_ofNat,Nat.cast_one]
  field_simp [ok.s0,ok.s1,ok.su,ok.u0,ok.u1,ok.h0,ok.h1,ok.rh]
  all_goals rw [ok.eq]
  all_goals ring

def c38 : Form := (.mul (.mul (.mul (.mul (.c 8) .h) .u) (.pow (.sub .h (.c 1)) 2)) (.add (.sub (.mul .h .u) .h) (.c 1)))

theorem den38 (ok : Domain s h u) :
    val h u c38 = weight s h u * (((((1:ℂ) - (u:ℂ)))⁻¹ * ((-(2 * (s:ℂ))) + (2 * (u:ℂ))))) := by
  simp only [c38,val_add,val_mul,val_neg,val_sub,val_pow,val_h,val_u,val_nat,weight,
    Nat.cast_ofNat,Nat.cast_one]
  field_simp [ok.s0,ok.s1,ok.su,ok.u0,ok.u1,ok.h0,ok.h1,ok.rh]
  all_goals rw [ok.eq]
  all_goals ring

def c39 : Form := (.mul (.mul (.mul (.opp (.c 4)) (.pow .h 2)) (.pow .u 2)) (.sub .h (.c 1)))

theorem den39 (ok : Domain s h u) :
    val h u c39 = weight s h u * (((u:ℂ) * ((s:ℂ))⁻¹ * (((1:ℂ) - (u:ℂ)))⁻¹ * ((s:ℂ) - (1:ℂ)))) := by
  simp only [c39,val_add,val_mul,val_neg,val_sub,val_pow,val_h,val_u,val_nat,weight,
    Nat.cast_ofNat,Nat.cast_one]
  field_simp [ok.s0,ok.s1,ok.su,ok.u0,ok.u1,ok.h0,ok.h1,ok.rh]
  all_goals rw [ok.eq]
  all_goals ring

def c40 : Form := (.mul (.mul .h (.pow .u 2)) (.pow (.sub .h (.c 1)) 2))

theorem den40 (ok : Domain s h u) :
    val h u c40 = weight s h u * (((-((u:ℂ) * ((s:ℂ))⁻¹ * (((1:ℂ) - (u:ℂ)))⁻¹ * ((s:ℂ) - (u:ℂ)))) / 4)) := by
  simp only [c40,val_add,val_mul,val_neg,val_sub,val_pow,val_h,val_u,val_nat,weight,
    Nat.cast_ofNat,Nat.cast_one]
  field_simp [ok.s0,ok.s1,ok.su,ok.u0,ok.u1,ok.h0,ok.h1,ok.rh]
  all_goals rw [ok.eq]
  all_goals ring

def c41 : Form := (.mul (.mul (.mul (.c 2) (.pow .h 2)) (.pow .u 2)) (.sub .h (.c 1)))

theorem den41 (ok : Domain s h u) :
    val h u c41 = weight s h u * (((-((u:ℂ) * ((s:ℂ))⁻¹ * (((1:ℂ) - (u:ℂ)))⁻¹ * ((s:ℂ) - (1:ℂ)))) / 2)) := by
  simp only [c41,val_add,val_mul,val_neg,val_sub,val_pow,val_h,val_u,val_nat,weight,
    Nat.cast_ofNat,Nat.cast_one]
  field_simp [ok.s0,ok.s1,ok.su,ok.u0,ok.u1,ok.h0,ok.h1,ok.rh]
  all_goals rw [ok.eq]
  all_goals ring

def c42 : Form := (.mul (.mul (.mul .h .u) (.sub .h (.c 1))) (.add (.mul .h .u) (.c 1)))

theorem den42 (ok : Domain s h u) :
    val h u c42 = weight s h u * ((((s:ℂ))⁻¹ * (((1:ℂ) - (u:ℂ)))⁻¹ * (((-((s:ℂ) * (u:ℂ))) / 4) + (((1:ℂ) ^ 2) / 4)))) := by
  simp only [c42,val_add,val_mul,val_neg,val_sub,val_pow,val_h,val_u,val_nat,weight,
    Nat.cast_ofNat,Nat.cast_one]
  field_simp [ok.s0,ok.s1,ok.su,ok.u0,ok.u1,ok.h0,ok.h1,ok.rh]
  all_goals rw [ok.eq]
  all_goals ring

def c43 : Form := (.mul (.mul (.mul (.mul (.c 3) .h) .u) (.pow (.sub .h (.c 1)) 2)) (.add (.sub (.mul .h .u) .h) (.c 1)))

theorem den43 (ok : Domain s h u) :
    val h u c43 = weight s h u * (((((1:ℂ) - (u:ℂ)))⁻¹ * (((-(3 * (s:ℂ))) / 4) + ((3 * (u:ℂ)) / 4)))) := by
  simp only [c43,val_add,val_mul,val_neg,val_sub,val_pow,val_h,val_u,val_nat,weight,
    Nat.cast_ofNat,Nat.cast_one]
  field_simp [ok.s0,ok.s1,ok.su,ok.u0,ok.u1,ok.h0,ok.h1,ok.rh]
  all_goals rw [ok.eq]
  all_goals ring

def c44 : Form := (.mul (.mul (.mul (.mul (.c 2) (.pow .h 2)) .u) (.sub .h (.c 1))) (.add (.sub (.mul .h .u) .h) (.c 1)))

theorem den44 (ok : Domain s h u) :
    val h u c44 = weight s h u * (-(-(h:ℂ))/2) := by
  simp only [c44,val_add,val_mul,val_neg,val_sub,val_pow,val_h,val_u,val_nat,weight,
    Nat.cast_ofNat,Nat.cast_one]
  field_simp [ok.s0,ok.s1,ok.su,ok.u0,ok.u1,ok.h0,ok.h1,ok.rh]
  all_goals rw [ok.eq]
  all_goals ring

end
end Ericksen.AppendixJ.Radix
