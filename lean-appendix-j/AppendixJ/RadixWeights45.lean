import AppendixJ.RadixDomain

namespace Ericksen.AppendixJ.Radix
noncomputable section
set_option maxHeartbeats 6400000
set_option maxRecDepth 14000

variable {s h u : ℝ}

def c45 : Form := (.mul (.mul (.mul (.mul (.c 8) (.pow .h 2)) .u) (.sub .h (.c 1))) (.add (.sub (.mul .h .u) .h) (.c 1)))

theorem den45 (ok : Domain s h u) :
    val h u c45 = weight s h u * (-2*(-(h:ℂ))) := by
  simp only [c45,val_add,val_mul,val_neg,val_sub,val_pow,val_h,val_u,val_nat,weight,
    Nat.cast_ofNat,Nat.cast_one]
  field_simp [ok.s0,ok.s1,ok.su,ok.u0,ok.u1,ok.h0,ok.h1,ok.rh]
  all_goals rw [ok.eq]
  all_goals ring

def c46 : Form := (.mul (.mul (.mul (.mul (.opp (.c 8)) .h) .u) (.pow (.sub .h (.c 1)) 2)) (.add (.sub (.mul .h .u) .h) (.c 1)))

theorem den46 (ok : Domain s h u) :
    val h u c46 = weight s h u * (2*((-(h:ℂ)) + 1)) := by
  simp only [c46,val_add,val_mul,val_neg,val_sub,val_pow,val_h,val_u,val_nat,weight,
    Nat.cast_ofNat,Nat.cast_one]
  field_simp [ok.s0,ok.s1,ok.su,ok.u0,ok.u1,ok.h0,ok.h1,ok.rh]
  all_goals rw [ok.eq]
  all_goals ring

def c47 : Form := (.mul (.mul (.mul (.mul (.opp (.c 4)) .h) .u) (.sub .h (.c 1))) (.add (.sub (.mul .h .u) .h) (.c 1)))

theorem den47 (ok : Domain s h u) :
    val h u c47 = weight s h u * (-1) := by
  simp only [c47,val_add,val_mul,val_neg,val_sub,val_pow,val_h,val_u,val_nat,weight,
    Nat.cast_ofNat,Nat.cast_one]
  field_simp [ok.s0,ok.s1,ok.su,ok.u0,ok.u1,ok.h0,ok.h1,ok.rh]
  all_goals rw [ok.eq]
  all_goals ring

def c48 : Form := (.mul (.mul (.mul (.c 8) (.pow .h 2)) .u) (.add (.sub (.mul .h .u) .h) (.c 1)))

theorem den48 (ok : Domain s h u) :
    val h u c48 = weight s h u * (2*(-(h:ℂ))/((-(h:ℂ)) + 1)) := by
  simp only [c48,val_add,val_mul,val_neg,val_sub,val_pow,val_h,val_u,val_nat,weight,
    Nat.cast_ofNat,Nat.cast_one]
  field_simp [ok.s0,ok.s1,ok.su,ok.u0,ok.u1,ok.h0,ok.h1,ok.rh]
  all_goals rw [ok.eq]
  all_goals ring

def c49 : Form := (.mul (.mul (.mul (.c 8) .h) .u) (.add (.sub (.mul .h .u) .h) (.c 1)))

theorem den49 (ok : Domain s h u) :
    val h u c49 = weight s h u * (-2/((-(h:ℂ)) + 1)) := by
  simp only [c49,val_add,val_mul,val_neg,val_sub,val_pow,val_h,val_u,val_nat,weight,
    Nat.cast_ofNat,Nat.cast_one]
  field_simp [ok.s0,ok.s1,ok.su,ok.u0,ok.u1,ok.h0,ok.h1,ok.rh]
  all_goals rw [ok.eq]
  all_goals ring

def c50 : Form := (.mul (.mul (.mul (.mul (.c 4) .h) .u) (.pow (.sub .h (.c 1)) 2)) (.add (.sub (.mul .h .u) .h) (.c 1)))

theorem den50 (ok : Domain s h u) :
    val h u c50 = weight s h u * (-(-(h:ℂ)) - 1) := by
  simp only [c50,val_add,val_mul,val_neg,val_sub,val_pow,val_h,val_u,val_nat,weight,
    Nat.cast_ofNat,Nat.cast_one]
  field_simp [ok.s0,ok.s1,ok.su,ok.u0,ok.u1,ok.h0,ok.h1,ok.rh]
  all_goals rw [ok.eq]
  all_goals ring

def c51 : Form := (.mul (.mul (.mul (.opp (.c 2)) .u) (.pow (.sub .h (.c 1)) 2)) (.add (.sub (.mul .h .u) .h) (.c 1)))

theorem den51 (ok : Domain s h u) :
    val h u c51 = weight s h u * (-((-(h:ℂ)) + 1)/(2*(-(h:ℂ)))) := by
  simp only [c51,val_add,val_mul,val_neg,val_sub,val_pow,val_h,val_u,val_nat,weight,
    Nat.cast_ofNat,Nat.cast_one]
  field_simp [ok.s0,ok.s1,ok.su,ok.u0,ok.u1,ok.h0,ok.h1,ok.rh]
  all_goals rw [ok.eq]
  all_goals ring

def c52 : Form := (.mul (.mul (.mul (.mul (.opp (.c 2)) .h) .u) (.sub .h (.c 1))) (.add (.sub (.mul .h .u) .h) (.c 1)))

theorem den52 (ok : Domain s h u) :
    val h u c52 = weight s h u * (-1/2) := by
  simp only [c52,val_add,val_mul,val_neg,val_sub,val_pow,val_h,val_u,val_nat,weight,
    Nat.cast_ofNat,Nat.cast_one]
  field_simp [ok.s0,ok.s1,ok.su,ok.u0,ok.u1,ok.h0,ok.h1,ok.rh]
  all_goals rw [ok.eq]
  all_goals ring

def c53 : Form := (.mul (.mul (.mul (.opp (.c 8)) .u) (.sub .h (.c 1))) (.add (.sub (.mul .h .u) .h) (.c 1)))

theorem den53 (ok : Domain s h u) :
    val h u c53 = weight s h u * (2/(-(h:ℂ))) := by
  simp only [c53,val_add,val_mul,val_neg,val_sub,val_pow,val_h,val_u,val_nat,weight,
    Nat.cast_ofNat,Nat.cast_one]
  field_simp [ok.s0,ok.s1,ok.su,ok.u0,ok.u1,ok.h0,ok.h1,ok.rh]
  all_goals rw [ok.eq]
  all_goals ring

end
end Ericksen.AppendixJ.Radix
