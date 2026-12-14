import AppendixJ.RadixDomain

namespace Ericksen.AppendixJ.Radix
noncomputable section
set_option maxHeartbeats 6400000
set_option maxRecDepth 14000

variable {s h u : ℝ}

def c27 : Form := (.mul (.mul (.mul (.opp (.c 4)) .h) .u) (.pow (.sub .h (.c 1)) 2))

theorem den27 (ok : Domain s h u) :
    val h u c27 = weight s h u * (((1:ℂ) * ((s:ℂ))⁻¹ * (((1:ℂ) - (u:ℂ)))⁻¹ * ((s:ℂ) - (u:ℂ)))) := by
  simp only [c27,val_add,val_mul,val_neg,val_sub,val_pow,val_h,val_u,val_nat,weight,
    Nat.cast_ofNat,Nat.cast_one]
  field_simp [ok.s0,ok.s1,ok.su,ok.u0,ok.u1,ok.h0,ok.h1,ok.rh]
  all_goals rw [ok.eq]
  all_goals ring

def c28 : Form := (.mul (.mul (.mul (.opp .h) .u) (.sub .h (.c 1))) (.add (.add (.opp .h) .u) (.c 1)))

theorem den28 (ok : Domain s h u) :
    val h u c28 = weight s h u * ((((s:ℂ))⁻¹ * (((1:ℂ) - (u:ℂ)))⁻¹ * (((-((s:ℂ) * (1:ℂ))) / 4) + (((u:ℂ) ^ 2) / 4)))) := by
  simp only [c28,val_add,val_mul,val_neg,val_sub,val_pow,val_h,val_u,val_nat,weight,
    Nat.cast_ofNat,Nat.cast_one]
  field_simp [ok.s0,ok.s1,ok.su,ok.u0,ok.u1,ok.h0,ok.h1,ok.rh]
  all_goals rw [ok.eq]
  all_goals ring

def c29 : Form := (.mul (.mul (.mul (.c 2) .h) .u) (.pow (.sub .h (.c 1)) 2))

theorem den29 (ok : Domain s h u) :
    val h u c29 = weight s h u * (((-((1:ℂ) * ((s:ℂ))⁻¹ * (((1:ℂ) - (u:ℂ)))⁻¹ * ((s:ℂ) - (u:ℂ)))) / 2)) := by
  simp only [c29,val_add,val_mul,val_neg,val_sub,val_pow,val_h,val_u,val_nat,weight,
    Nat.cast_ofNat,Nat.cast_one]
  field_simp [ok.s0,ok.s1,ok.su,ok.u0,ok.u1,ok.h0,ok.h1,ok.rh]
  all_goals rw [ok.eq]
  all_goals ring

def c30 : Form := (.mul (.mul (.mul (.mul (.opp (.c 2)) .h) .u) (.sub .h (.c 1))) (.add (.sub (.mul .h .u) .h) (.c 1)))

theorem den30 (ok : Domain s h u) :
    val h u c30 = weight s h u * ((-1/2)) := by
  simp only [c30,val_add,val_mul,val_neg,val_sub,val_pow,val_h,val_u,val_nat,weight,
    Nat.cast_ofNat,Nat.cast_one]
  field_simp [ok.s0,ok.s1,ok.su,ok.u0,ok.u1,ok.h0,ok.h1,ok.rh]
  all_goals rw [ok.eq]
  all_goals ring

def c31 : Form := (.mul (.mul (.pow .h 2) .u) (.sub .h (.c 1)))

theorem den31 (ok : Domain s h u) :
    val h u c31 = weight s h u * (((-((1:ℂ) * ((s:ℂ))⁻¹ * (((1:ℂ) - (u:ℂ)))⁻¹ * ((s:ℂ) - (1:ℂ)))) / 4)) := by
  simp only [c31,val_add,val_mul,val_neg,val_sub,val_pow,val_h,val_u,val_nat,weight,
    Nat.cast_ofNat,Nat.cast_one]
  field_simp [ok.s0,ok.s1,ok.su,ok.u0,ok.u1,ok.h0,ok.h1,ok.rh]
  all_goals rw [ok.eq]
  all_goals ring

def c32 : Form := (.mul (.mul (.mul (.mul (.c 3) (.pow .h 2)) .u) (.sub .h (.c 1))) (.add (.sub (.mul .h .u) .h) (.c 1)))

theorem den32 (ok : Domain s h u) :
    val h u c32 = weight s h u * (((((1:ℂ) - (u:ℂ)))⁻¹ * (((-(3 * (s:ℂ))) / 4) + ((3 * (1:ℂ)) / 4)))) := by
  simp only [c32,val_add,val_mul,val_neg,val_sub,val_pow,val_h,val_u,val_nat,weight,
    Nat.cast_ofNat,Nat.cast_one]
  field_simp [ok.s0,ok.s1,ok.su,ok.u0,ok.u1,ok.h0,ok.h1,ok.rh]
  all_goals rw [ok.eq]
  all_goals ring

def c33 : Form := (.mul (.mul (.mul (.c 4) (.pow .h 2)) (.pow .u 2)) (.add (.sub (.mul .h .u) .h) (.c 1)))

theorem den33 (ok : Domain s h u) :
    val h u c33 = weight s h u * (((u:ℂ) * ((1:ℂ))⁻¹ * (((s:ℂ) - (u:ℂ)))⁻¹ * ((s:ℂ) - (1:ℂ)))) := by
  simp only [c33,val_add,val_mul,val_neg,val_sub,val_pow,val_h,val_u,val_nat,weight,
    Nat.cast_ofNat,Nat.cast_one]
  field_simp [ok.s0,ok.s1,ok.su,ok.u0,ok.u1,ok.h0,ok.h1,ok.rh]
  all_goals rw [ok.eq]
  all_goals ring

def c34 : Form := (.mul (.mul .h (.pow .u 2)) (.add (.sub (.mul .h .u) .h) (.c 1)))

theorem den34 (ok : Domain s h u) :
    val h u c34 = weight s h u * (((-((u:ℂ) * ((1:ℂ))⁻¹ * (((s:ℂ) - (u:ℂ)))⁻¹ * ((1:ℂ) - (u:ℂ)))) / 4)) := by
  simp only [c34,val_add,val_mul,val_neg,val_sub,val_pow,val_h,val_u,val_nat,weight,
    Nat.cast_ofNat,Nat.cast_one]
  field_simp [ok.s0,ok.s1,ok.su,ok.u0,ok.u1,ok.h0,ok.h1,ok.rh]
  all_goals rw [ok.eq]
  all_goals ring

def c35 : Form := (.mul (.mul (.mul (.opp (.c 2)) (.pow .h 2)) (.pow .u 2)) (.add (.sub (.mul .h .u) .h) (.c 1)))

theorem den35 (ok : Domain s h u) :
    val h u c35 = weight s h u * (((-((u:ℂ) * ((1:ℂ))⁻¹ * (((s:ℂ) - (u:ℂ)))⁻¹ * ((s:ℂ) - (1:ℂ)))) / 2)) := by
  simp only [c35,val_add,val_mul,val_neg,val_sub,val_pow,val_h,val_u,val_nat,weight,
    Nat.cast_ofNat,Nat.cast_one]
  field_simp [ok.s0,ok.s1,ok.su,ok.u0,ok.u1,ok.h0,ok.h1,ok.rh]
  all_goals rw [ok.eq]
  all_goals ring

end
end Ericksen.AppendixJ.Radix
