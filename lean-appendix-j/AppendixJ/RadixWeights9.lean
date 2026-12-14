import AppendixJ.RadixDomain

namespace Ericksen.AppendixJ.Radix
noncomputable section
set_option maxHeartbeats 6400000
set_option maxRecDepth 14000

variable {s h u : ℝ}

def c9 : Form := (.mul (.pow (.sub .h (.c 1)) 2) (.pow (.add (.sub (.mul .h .u) .h) (.c 1)) 2))

theorem den9 (ok : Domain s h u) :
    val h u c9 = weight s h u * ((((s:ℂ) * ((u:ℂ))⁻¹ * (((s:ℂ) - (1:ℂ)))⁻¹ * ((s:ℂ) - (u:ℂ))) / 4)) := by
  simp only [c9,val_add,val_mul,val_neg,val_sub,val_pow,val_h,val_u,val_nat,weight,
    Nat.cast_ofNat,Nat.cast_one]
  field_simp [ok.s0,ok.s1,ok.su,ok.u0,ok.u1,ok.h0,ok.h1,ok.rh]
  all_goals rw [ok.eq]
  all_goals ring

def c10 : Form := (.mul (.mul (.mul (.mul (.c 8) (.pow .h 2)) .u) (.sub .h (.c 1))) (.add (.sub (.mul .h .u) .h) (.c 1)))

theorem den10 (ok : Domain s h u) :
    val h u c10 = weight s h u * (((((1:ℂ) - (u:ℂ)))⁻¹ * ((-(2 * (s:ℂ))) + (2 * (1:ℂ))))) := by
  simp only [c10,val_add,val_mul,val_neg,val_sub,val_pow,val_h,val_u,val_nat,weight,
    Nat.cast_ofNat,Nat.cast_one]
  field_simp [ok.s0,ok.s1,ok.su,ok.u0,ok.u1,ok.h0,ok.h1,ok.rh]
  all_goals rw [ok.eq]
  all_goals ring

def c11 : Form := (.mul (.mul (.mul (.mul (.opp (.c 8)) .h) .u) (.pow (.sub .h (.c 1)) 2)) (.add (.sub (.mul .h .u) .h) (.c 1)))

theorem den11 (ok : Domain s h u) :
    val h u c11 = weight s h u * (((((1:ℂ) - (u:ℂ)))⁻¹ * ((2 * (s:ℂ)) - (2 * (u:ℂ))))) := by
  simp only [c11,val_add,val_mul,val_neg,val_sub,val_pow,val_h,val_u,val_nat,weight,
    Nat.cast_ofNat,Nat.cast_one]
  field_simp [ok.s0,ok.s1,ok.su,ok.u0,ok.u1,ok.h0,ok.h1,ok.rh]
  all_goals rw [ok.eq]
  all_goals ring

def c12 : Form := (.mul (.mul (.mul (.c 4) .h) .u) (.pow (.add (.sub (.mul .h .u) .h) (.c 1)) 2))

theorem den12 (ok : Domain s h u) :
    val h u c12 = weight s h u * ((-((s:ℂ) * ((1:ℂ))⁻¹ * (((s:ℂ) - (u:ℂ)))⁻¹ * ((1:ℂ) - (u:ℂ))))) := by
  simp only [c12,val_add,val_mul,val_neg,val_sub,val_pow,val_h,val_u,val_nat,weight,
    Nat.cast_ofNat,Nat.cast_one]
  field_simp [ok.s0,ok.s1,ok.su,ok.u0,ok.u1,ok.h0,ok.h1,ok.rh]
  all_goals rw [ok.eq]
  all_goals ring

def c13 : Form := (.mul (.mul (.mul .h .u) (.add (.add (.opp .h) .u) (.c 1))) (.add (.sub (.mul .h .u) .h) (.c 1)))

theorem den13 (ok : Domain s h u) :
    val h u c13 = weight s h u * ((((1:ℂ))⁻¹ * (((s:ℂ) - (u:ℂ)))⁻¹ * (((-((s:ℂ) * (1:ℂ))) / 4) + (((u:ℂ) ^ 2) / 4)))) := by
  simp only [c13,val_add,val_mul,val_neg,val_sub,val_pow,val_h,val_u,val_nat,weight,
    Nat.cast_ofNat,Nat.cast_one]
  field_simp [ok.s0,ok.s1,ok.su,ok.u0,ok.u1,ok.h0,ok.h1,ok.rh]
  all_goals rw [ok.eq]
  all_goals ring

def c14 : Form := (.mul (.mul (.mul (.opp (.c 2)) .h) .u) (.pow (.add (.sub (.mul .h .u) .h) (.c 1)) 2))

theorem den14 (ok : Domain s h u) :
    val h u c14 = weight s h u * ((((s:ℂ) * ((1:ℂ))⁻¹ * (((s:ℂ) - (u:ℂ)))⁻¹ * ((1:ℂ) - (u:ℂ))) / 2)) := by
  simp only [c14,val_add,val_mul,val_neg,val_sub,val_pow,val_h,val_u,val_nat,weight,
    Nat.cast_ofNat,Nat.cast_one]
  field_simp [ok.s0,ok.s1,ok.su,ok.u0,ok.u1,ok.h0,ok.h1,ok.rh]
  all_goals rw [ok.eq]
  all_goals ring

def c15 : Form := (.mul (.mul (.mul (.c 3) (.pow .h 2)) .u) (.add (.sub (.mul .h .u) .h) (.c 1)))

theorem den15 (ok : Domain s h u) :
    val h u c15 = weight s h u * (((((s:ℂ) - (u:ℂ)))⁻¹ * (((3 * (s:ℂ)) / 4) - ((3 * (1:ℂ)) / 4)))) := by
  simp only [c15,val_add,val_mul,val_neg,val_sub,val_pow,val_h,val_u,val_nat,weight,
    Nat.cast_ofNat,Nat.cast_one]
  field_simp [ok.s0,ok.s1,ok.su,ok.u0,ok.u1,ok.h0,ok.h1,ok.rh]
  all_goals rw [ok.eq]
  all_goals ring

def c16 : Form := (.mul (.mul (.pow .h 2) .u) (.pow (.add (.sub (.mul .h .u) .h) (.c 1)) 2))

theorem den16 (ok : Domain s h u) :
    val h u c16 = weight s h u * ((((s:ℂ) * ((1:ℂ))⁻¹ * (((s:ℂ) - (u:ℂ)))⁻¹ * ((s:ℂ) - (1:ℂ))) / 4)) := by
  simp only [c16,val_add,val_mul,val_neg,val_sub,val_pow,val_h,val_u,val_nat,weight,
    Nat.cast_ofNat,Nat.cast_one]
  field_simp [ok.s0,ok.s1,ok.su,ok.u0,ok.u1,ok.h0,ok.h1,ok.rh]
  all_goals rw [ok.eq]
  all_goals ring

def c17 : Form := (.mul (.mul (.mul (.opp (.c 3)) .u) (.sub .h (.c 1))) (.add (.sub (.mul .h .u) .h) (.c 1)))

theorem den17 (ok : Domain s h u) :
    val h u c17 = weight s h u * (((((s:ℂ) - (1:ℂ)))⁻¹ * (((3 * (1:ℂ)) / 4) - ((3 * (u:ℂ)) / 4)))) := by
  simp only [c17,val_add,val_mul,val_neg,val_sub,val_pow,val_h,val_u,val_nat,weight,
    Nat.cast_ofNat,Nat.cast_one]
  field_simp [ok.s0,ok.s1,ok.su,ok.u0,ok.u1,ok.h0,ok.h1,ok.rh]
  all_goals rw [ok.eq]
  all_goals ring

end
end Ericksen.AppendixJ.Radix
