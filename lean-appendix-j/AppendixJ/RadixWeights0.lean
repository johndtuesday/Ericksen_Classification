import AppendixJ.RadixDomain

namespace Ericksen.AppendixJ.Radix
noncomputable section
set_option maxHeartbeats 6400000
set_option maxRecDepth 14000

variable {s h u : ℝ}

def c0 : Form := (.mul (.mul (.mul (.mul (.c 8) .h) .u) (.sub .h (.c 1))) (.add (.sub (.mul .h .u) .h) (.c 1)))

theorem den0 (ok : Domain s h u) :
    val h u c0 = weight s h u * (2) := by
  simp only [c0,val_add,val_mul,val_neg,val_sub,val_pow,val_h,val_u,val_nat,weight,
    Nat.cast_ofNat,Nat.cast_one]
  all_goals rw [ok.eq]
  all_goals ring

def c1 : Form := (.mul (.mul (.mul (.mul (.c 4) .h) .u) (.sub .h (.c 1))) (.add (.sub (.mul .h .u) .h) (.c 1)))

theorem den1 (ok : Domain s h u) :
    val h u c1 = weight s h u * (1) := by
  simp only [c1,val_add,val_mul,val_neg,val_sub,val_pow,val_h,val_u,val_nat,weight,
    Nat.cast_ofNat,Nat.cast_one]
  field_simp [ok.s0,ok.s1,ok.su,ok.u0,ok.u1,ok.h0,ok.h1,ok.rh]
  all_goals rw [ok.eq]
  all_goals ring

def c2 : Form := (.mul (.mul (.mul (.mul (.opp (.c 4)) .h) .u) (.sub .h (.c 1))) (.add (.sub (.mul .h .u) .h) (.c 1)))

theorem den2 (ok : Domain s h u) :
    val h u c2 = weight s h u * ((-1)) := by
  simp only [c2,val_add,val_mul,val_neg,val_sub,val_pow,val_h,val_u,val_nat,weight,
    Nat.cast_ofNat,Nat.cast_one]
  field_simp [ok.s0,ok.s1,ok.su,ok.u0,ok.u1,ok.h0,ok.h1,ok.rh]
  all_goals rw [ok.eq]
  all_goals ring

def c3 : Form := (.mul (.mul (.mul (.mul (.c 4) (.pow .h 2)) .u) (.sub .h (.c 1))) (.add (.sub (.mul .h .u) .h) (.c 1)))

theorem den3 (ok : Domain s h u) :
    val h u c3 = weight s h u * (((((1:ℂ) - (u:ℂ)))⁻¹ * ((-(s:ℂ)) + (1:ℂ)))) := by
  simp only [c3,val_add,val_mul,val_neg,val_sub,val_pow,val_h,val_u,val_nat,weight,
    Nat.cast_ofNat,Nat.cast_one]
  field_simp [ok.s0,ok.s1,ok.su,ok.u0,ok.u1,ok.h0,ok.h1,ok.rh]
  all_goals rw [ok.eq]
  all_goals ring

def c4 : Form := (.mul (.mul (.mul (.c 3) .u) (.pow (.sub .h (.c 1)) 2)) (.add (.sub (.mul .h .u) .h) (.c 1)))

theorem den4 (ok : Domain s h u) :
    val h u c4 = weight s h u * (((((s:ℂ) - (1:ℂ)))⁻¹ * (((3 * (s:ℂ)) / 4) - ((3 * (u:ℂ)) / 4)))) := by
  simp only [c4,val_add,val_mul,val_neg,val_sub,val_pow,val_h,val_u,val_nat,weight,
    Nat.cast_ofNat,Nat.cast_one]
  field_simp [ok.s0,ok.s1,ok.su,ok.u0,ok.u1,ok.h0,ok.h1,ok.rh]
  all_goals rw [ok.eq]
  all_goals ring

def c5 : Form := (.mul (.mul (.mul (.mul (.c 2) .h) .u) (.sub .h (.c 1))) (.add (.sub (.mul .h .u) .h) (.c 1)))

theorem den5 (ok : Domain s h u) :
    val h u c5 = weight s h u * (1/2) := by
  simp only [c5,val_add,val_mul,val_neg,val_sub,val_pow,val_h,val_u,val_nat,weight,
    Nat.cast_ofNat,Nat.cast_one]
  field_simp [ok.s0,ok.s1,ok.su,ok.u0,ok.u1,ok.h0,ok.h1,ok.rh]
  all_goals rw [ok.eq]
  all_goals ring

def c6 : Form := (.mul (.mul (.c 4) (.sub .h (.c 1))) (.pow (.add (.sub (.mul .h .u) .h) (.c 1)) 2))

theorem den6 (ok : Domain s h u) :
    val h u c6 = weight s h u * ((-((s:ℂ) * ((u:ℂ))⁻¹ * (((s:ℂ) - (1:ℂ)))⁻¹ * ((1:ℂ) - (u:ℂ))))) := by
  simp only [c6,val_add,val_mul,val_neg,val_sub,val_pow,val_h,val_u,val_nat,weight,
    Nat.cast_ofNat,Nat.cast_one]
  field_simp [ok.s0,ok.s1,ok.su,ok.u0,ok.u1,ok.h0,ok.h1,ok.rh]
  all_goals rw [ok.eq]
  all_goals ring

def c7 : Form := (.mul (.mul (.opp (.sub .h (.c 1))) (.add (.mul .h .u) (.c 1))) (.add (.sub (.mul .h .u) .h) (.c 1)))

theorem den7 (ok : Domain s h u) :
    val h u c7 = weight s h u * ((((u:ℂ))⁻¹ * (((s:ℂ) - (1:ℂ)))⁻¹ * (((-((s:ℂ) * (u:ℂ))) / 4) + (((1:ℂ) ^ 2) / 4)))) := by
  simp only [c7,val_add,val_mul,val_neg,val_sub,val_pow,val_h,val_u,val_nat,weight,
    Nat.cast_ofNat,Nat.cast_one]
  field_simp [ok.s0,ok.s1,ok.su,ok.u0,ok.u1,ok.h0,ok.h1,ok.rh]
  all_goals rw [ok.eq]
  all_goals ring

def c8 : Form := (.mul (.mul (.opp (.c 2)) (.sub .h (.c 1))) (.pow (.add (.sub (.mul .h .u) .h) (.c 1)) 2))

theorem den8 (ok : Domain s h u) :
    val h u c8 = weight s h u * ((((s:ℂ) * ((u:ℂ))⁻¹ * (((s:ℂ) - (1:ℂ)))⁻¹ * ((1:ℂ) - (u:ℂ))) / 2)) := by
  simp only [c8,val_add,val_mul,val_neg,val_sub,val_pow,val_h,val_u,val_nat,weight,
    Nat.cast_ofNat,Nat.cast_one]
  field_simp [ok.s0,ok.s1,ok.su,ok.u0,ok.u1,ok.h0,ok.h1,ok.rh]
  all_goals rw [ok.eq]
  all_goals ring

end
end Ericksen.AppendixJ.Radix
