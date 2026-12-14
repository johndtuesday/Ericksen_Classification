import AppendixJ.RadixDomain

namespace Ericksen.AppendixJ.Radix
noncomputable section
set_option maxHeartbeats 6400000
set_option maxRecDepth 14000

variable {s h u : ℝ}

def c54 : Form := (.mul (.mul (.mul (.opp (.c 2)) .h) .u) (.add (.sub (.mul .h .u) .h) (.c 1)))

theorem den54 (ok : Domain s h u) :
    val h u c54 = weight s h u * (1/(2*((-(h:ℂ)) + 1))) := by
  simp only [c54,val_add,val_mul,val_neg,val_sub,val_pow,val_h,val_u,val_nat,weight,
    Nat.cast_ofNat,Nat.cast_one]
  field_simp [ok.s0,ok.s1,ok.su,ok.u0,ok.u1,ok.h0,ok.h1,ok.rh]
  all_goals rw [ok.eq]
  all_goals ring

def c55 : Form := (.mul (.mul (.mul (.c 8) .u) (.sub .h (.c 1))) (.add (.sub (.mul .h .u) .h) (.c 1)))

theorem den55 (ok : Domain s h u) :
    val h u c55 = weight s h u * (-2/(-(h:ℂ))) := by
  simp only [c55,val_add,val_mul,val_neg,val_sub,val_pow,val_h,val_u,val_nat,weight,
    Nat.cast_ofNat,Nat.cast_one]
  field_simp [ok.s0,ok.s1,ok.su,ok.u0,ok.u1,ok.h0,ok.h1,ok.rh]
  all_goals rw [ok.eq]
  all_goals ring

def c56 : Form := (.mul (.mul (.mul (.c 2) .u) (.sub .h (.c 1))) (.add (.sub (.mul .h .u) .h) (.c 1)))

theorem den56 (ok : Domain s h u) :
    val h u c56 = weight s h u * (-1/(2*(-(h:ℂ)))) := by
  simp only [c56,val_add,val_mul,val_neg,val_sub,val_pow,val_h,val_u,val_nat,weight,
    Nat.cast_ofNat,Nat.cast_one]
  field_simp [ok.s0,ok.s1,ok.su,ok.u0,ok.u1,ok.h0,ok.h1,ok.rh]
  all_goals rw [ok.eq]
  all_goals ring

def c57 : Form := (.mul (.mul (.mul (.opp (.c 4)) .u) (.sub .h (.c 1))) (.add (.sub (.mul .h .u) .h) (.c 1)))

theorem den57 (ok : Domain s h u) :
    val h u c57 = weight s h u * (-1/(h:ℂ)) := by
  simp only [c57,val_add,val_mul,val_neg,val_sub,val_pow,val_h,val_u,val_nat,weight,
    Nat.cast_ofNat,Nat.cast_one]
  field_simp [ok.s0,ok.s1,ok.su,ok.u0,ok.u1,ok.h0,ok.h1,ok.rh]
  all_goals rw [ok.eq]
  all_goals ring

def c58 : Form := (.mul (.mul (.mul (.opp (.c 4)) .h) .u) (.add (.sub (.mul .h .u) .h) (.c 1)))

theorem den58 (ok : Domain s h u) :
    val h u c58 = weight s h u * (-1/((h:ℂ) - 1)) := by
  simp only [c58,val_add,val_mul,val_neg,val_sub,val_pow,val_h,val_u,val_nat,weight,
    Nat.cast_ofNat,Nat.cast_one]
  field_simp [ok.s0,ok.s1,ok.su,ok.u0,ok.u1,ok.h0,ok.h1,ok.rh]
  all_goals rw [ok.eq]
  all_goals ring

def c59 : Form := (.mul (.mul (.mul (.opp (.c 2)) .u) (.pow (.sub .h (.c 1)) 2)) (.add (.sub (.mul .h .u) .h) (.c 1)))

theorem den59 (ok : Domain s h u) :
    val h u c59 = weight s h u * (-((h:ℂ) - 1)/(2*(h:ℂ))) := by
  simp only [c59,val_add,val_mul,val_neg,val_sub,val_pow,val_h,val_u,val_nat,weight,
    Nat.cast_ofNat,Nat.cast_one]
  field_simp [ok.s0,ok.s1,ok.su,ok.u0,ok.u1,ok.h0,ok.h1,ok.rh]
  all_goals rw [ok.eq]
  all_goals ring

def c60 : Form := (.mul (.mul (.mul (.c 4) .u) (.pow (.sub .h (.c 1)) 2)) (.add (.sub (.mul .h .u) .h) (.c 1)))

theorem den60 (ok : Domain s h u) :
    val h u c60 = weight s h u * (((h:ℂ) - 1)/(h:ℂ)) := by
  simp only [c60,val_add,val_mul,val_neg,val_sub,val_pow,val_h,val_u,val_nat,weight,
    Nat.cast_ofNat,Nat.cast_one]
  field_simp [ok.s0,ok.s1,ok.su,ok.u0,ok.u1,ok.h0,ok.h1,ok.rh]
  all_goals rw [ok.eq]
  all_goals ring

def c61 : Form := (.mul (.mul (.mul (.opp (.c 8)) .u) (.pow (.sub .h (.c 1)) 2)) (.add (.sub (.mul .h .u) .h) (.c 1)))

theorem den61 (ok : Domain s h u) :
    val h u c61 = weight s h u * (-2*((h:ℂ) - 1)/(h:ℂ)) := by
  simp only [c61,val_add,val_mul,val_neg,val_sub,val_pow,val_h,val_u,val_nat,weight,
    Nat.cast_ofNat,Nat.cast_one]
  field_simp [ok.s0,ok.s1,ok.su,ok.u0,ok.u1,ok.h0,ok.h1,ok.rh]
  all_goals rw [ok.eq]
  all_goals ring

def c62 : Form := (.mul (.mul (.mul (.opp (.c 8)) .u) (.sub .h (.c 1))) (.add (.sub (.mul .h .u) .h) (.c 1)))

theorem den62 (ok : Domain s h u) :
    val h u c62 = weight s h u * (-2/(h:ℂ)) := by
  simp only [c62,val_add,val_mul,val_neg,val_sub,val_pow,val_h,val_u,val_nat,weight,
    Nat.cast_ofNat,Nat.cast_one]
  field_simp [ok.s0,ok.s1,ok.su,ok.u0,ok.u1,ok.h0,ok.h1,ok.rh]
  all_goals rw [ok.eq]
  all_goals ring

end
end Ericksen.AppendixJ.Radix
