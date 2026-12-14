import AppendixJ.RadixDomain

namespace Ericksen.AppendixJ.Radix
noncomputable section
set_option maxHeartbeats 6400000
set_option maxRecDepth 14000

variable {s h u : ℝ}

def c18 : Form := (.mul (.mul (.opp (.c 4)) (.pow (.sub .h (.c 1)) 2)) (.add (.sub (.mul .h .u) .h) (.c 1)))

theorem den18 (ok : Domain s h u) :
    val h u c18 = weight s h u * ((-((1:ℂ) * ((u:ℂ))⁻¹ * (((s:ℂ) - (1:ℂ)))⁻¹ * ((s:ℂ) - (u:ℂ))))) := by
  simp only [c18,val_add,val_mul,val_neg,val_sub,val_pow,val_h,val_u,val_nat,weight,
    Nat.cast_ofNat,Nat.cast_one]
  field_simp [ok.s0,ok.s1,ok.su,ok.u0,ok.u1,ok.h0,ok.h1,ok.rh]
  all_goals rw [ok.eq]
  all_goals ring

def c19 : Form := (.mul (.opp (.sub .h (.c 1))) (.add (.sub (.mul .h .u) .h) (.c 1)))

theorem den19 (ok : Domain s h u) :
    val h u c19 = weight s h u * ((((1:ℂ) * ((u:ℂ))⁻¹ * (((s:ℂ) - (1:ℂ)))⁻¹ * ((1:ℂ) - (u:ℂ))) / 4)) := by
  simp only [c19,val_add,val_mul,val_neg,val_sub,val_pow,val_h,val_u,val_nat,weight,
    Nat.cast_ofNat,Nat.cast_one]
  field_simp [ok.s0,ok.s1,ok.su,ok.u0,ok.u1,ok.h0,ok.h1,ok.rh]
  all_goals rw [ok.eq]
  all_goals ring

def c20 : Form := (.mul (.mul (.c 2) (.pow (.sub .h (.c 1)) 2)) (.add (.sub (.mul .h .u) .h) (.c 1)))

theorem den20 (ok : Domain s h u) :
    val h u c20 = weight s h u * ((((1:ℂ) * ((u:ℂ))⁻¹ * (((s:ℂ) - (1:ℂ)))⁻¹ * ((s:ℂ) - (u:ℂ))) / 2)) := by
  simp only [c20,val_add,val_mul,val_neg,val_sub,val_pow,val_h,val_u,val_nat,weight,
    Nat.cast_ofNat,Nat.cast_one]
  field_simp [ok.s0,ok.s1,ok.su,ok.u0,ok.u1,ok.h0,ok.h1,ok.rh]
  all_goals rw [ok.eq]
  all_goals ring

def c21 : Form := (.mul (.mul (.sub .h (.c 1)) (.add (.sub (.mul .h .u) .h) (.c 1))) (.sub (.add (.sub (.mul (.pow .h 2) .u) (.pow .h 2)) (.mul (.c 2) .h)) (.c 1)))

theorem den21 (ok : Domain s h u) :
    val h u c21 = weight s h u * ((((u:ℂ))⁻¹ * (((s:ℂ) - (1:ℂ)))⁻¹ * ((((s:ℂ) ^ 2) / 4) - (((1:ℂ) * (u:ℂ)) / 4)))) := by
  simp only [c21,val_add,val_mul,val_neg,val_sub,val_pow,val_h,val_u,val_nat,weight,
    Nat.cast_ofNat,Nat.cast_one]
  field_simp [ok.s0,ok.s1,ok.su,ok.u0,ok.u1,ok.h0,ok.h1,ok.rh]
  all_goals rw [ok.eq]
  all_goals ring

def c22 : Form := (.mul (.mul (.mul (.c 8) (.pow .h 2)) .u) (.add (.sub (.mul .h .u) .h) (.c 1)))

theorem den22 (ok : Domain s h u) :
    val h u c22 = weight s h u * (((((s:ℂ) - (u:ℂ)))⁻¹ * ((2 * (s:ℂ)) - (2 * (1:ℂ))))) := by
  simp only [c22,val_add,val_mul,val_neg,val_sub,val_pow,val_h,val_u,val_nat,weight,
    Nat.cast_ofNat,Nat.cast_one]
  field_simp [ok.s0,ok.s1,ok.su,ok.u0,ok.u1,ok.h0,ok.h1,ok.rh]
  all_goals rw [ok.eq]
  all_goals ring

def c23 : Form := (.mul (.mul (.mul (.opp (.c 8)) (.pow .h 2)) .u) (.add (.sub (.mul .h .u) .h) (.c 1)))

theorem den23 (ok : Domain s h u) :
    val h u c23 = weight s h u * (((((s:ℂ) - (u:ℂ)))⁻¹ * ((-(2 * (s:ℂ))) + (2 * (1:ℂ))))) := by
  simp only [c23,val_add,val_mul,val_neg,val_sub,val_pow,val_h,val_u,val_nat,weight,
    Nat.cast_ofNat,Nat.cast_one]
  field_simp [ok.s0,ok.s1,ok.su,ok.u0,ok.u1,ok.h0,ok.h1,ok.rh]
  all_goals rw [ok.eq]
  all_goals ring

def c24 : Form := (.mul (.mul (.mul (.mul (.opp (.c 8)) .h) .u) (.sub .h (.c 1))) (.add (.sub (.mul .h .u) .h) (.c 1)))

theorem den24 (ok : Domain s h u) :
    val h u c24 = weight s h u * ((-2)) := by
  simp only [c24,val_add,val_mul,val_neg,val_sub,val_pow,val_h,val_u,val_nat,weight,
    Nat.cast_ofNat,Nat.cast_one]
  field_simp [ok.s0,ok.s1,ok.su,ok.u0,ok.u1,ok.h0,ok.h1,ok.rh]
  all_goals rw [ok.eq]
  all_goals ring

def c25 : Form := (.mul (.mul (.mul (.c 8) .h) .u) (.add (.sub (.mul .h .u) .h) (.c 1)))

theorem den25 (ok : Domain s h u) :
    val h u c25 = weight s h u * (((((s:ℂ) - (u:ℂ)))⁻¹ * ((-(2 * (1:ℂ))) + (2 * (u:ℂ))))) := by
  simp only [c25,val_add,val_mul,val_neg,val_sub,val_pow,val_h,val_u,val_nat,weight,
    Nat.cast_ofNat,Nat.cast_one]
  field_simp [ok.s0,ok.s1,ok.su,ok.u0,ok.u1,ok.h0,ok.h1,ok.rh]
  all_goals rw [ok.eq]
  all_goals ring

def c26 : Form := (.mul (.mul (.mul (.opp (.c 8)) .h) .u) (.add (.sub (.mul .h .u) .h) (.c 1)))

theorem den26 (ok : Domain s h u) :
    val h u c26 = weight s h u * (((((s:ℂ) - (u:ℂ)))⁻¹ * ((2 * (1:ℂ)) - (2 * (u:ℂ))))) := by
  simp only [c26,val_add,val_mul,val_neg,val_sub,val_pow,val_h,val_u,val_nat,weight,
    Nat.cast_ofNat,Nat.cast_one]
  field_simp [ok.s0,ok.s1,ok.su,ok.u0,ok.u1,ok.h0,ok.h1,ok.rh]
  all_goals rw [ok.eq]
  all_goals ring

end
end Ericksen.AppendixJ.Radix
