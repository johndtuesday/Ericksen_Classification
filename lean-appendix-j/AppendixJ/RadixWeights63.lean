import AppendixJ.RadixDomain

namespace Ericksen.AppendixJ.Radix
noncomputable section
set_option maxHeartbeats 6400000
set_option maxRecDepth 14000

variable {s h u : ℝ}

def c63 : Form := (.mul (.mul (.mul (.opp (.c 2)) .h) .u) (.add (.sub (.mul .h .u) .h) (.c 1)))

theorem den63 (ok : Domain s h u) :
    val h u c63 = weight s h u * (-1/(2*((h:ℂ) - 1))) := by
  simp only [c63,val_add,val_mul,val_neg,val_sub,val_pow,val_h,val_u,val_nat,weight,
    Nat.cast_ofNat,Nat.cast_one]
  field_simp [ok.s0,ok.s1,ok.su,ok.u0,ok.u1,ok.h0,ok.h1,ok.rh]
  all_goals rw [ok.eq]
  all_goals ring

def c64 : Form := (.mul (.mul (.mul (.c 8) (.pow .h 2)) .u) (.add (.sub (.mul .h .u) .h) (.c 1)))

theorem den64 (ok : Domain s h u) :
    val h u c64 = weight s h u * (2*(h:ℂ)/((h:ℂ) - 1)) := by
  simp only [c64,val_add,val_mul,val_neg,val_sub,val_pow,val_h,val_u,val_nat,weight,
    Nat.cast_ofNat,Nat.cast_one]
  field_simp [ok.s0,ok.s1,ok.su,ok.u0,ok.u1,ok.h0,ok.h1,ok.rh]
  all_goals rw [ok.eq]
  all_goals ring

def c65 : Form := (.mul (.mul (.mul (.opp (.c 2)) .u) (.sub .h (.c 1))) (.add (.sub (.mul .h .u) .h) (.c 1)))

theorem den65 (ok : Domain s h u) :
    val h u c65 = weight s h u * (-1/(2*(h:ℂ))) := by
  simp only [c65,val_add,val_mul,val_neg,val_sub,val_pow,val_h,val_u,val_nat,weight,
    Nat.cast_ofNat,Nat.cast_one]
  field_simp [ok.s0,ok.s1,ok.su,ok.u0,ok.u1,ok.h0,ok.h1,ok.rh]
  all_goals rw [ok.eq]
  all_goals ring

def c66 : Form := (.mul (.mul (.mul (.c 8) .u) (.pow (.sub .h (.c 1)) 2)) (.add (.sub (.mul .h .u) .h) (.c 1)))

theorem den66 (ok : Domain s h u) :
    val h u c66 = weight s h u * (2*((h:ℂ) - 1)/(h:ℂ)) := by
  simp only [c66,val_add,val_mul,val_neg,val_sub,val_pow,val_h,val_u,val_nat,weight,
    Nat.cast_ofNat,Nat.cast_one]
  field_simp [ok.s0,ok.s1,ok.su,ok.u0,ok.u1,ok.h0,ok.h1,ok.rh]
  all_goals rw [ok.eq]
  all_goals ring

def c67 : Form := (.mul (.mul (.mul (.c 8) .u) (.sub .h (.c 1))) (.add (.sub (.mul .h .u) .h) (.c 1)))

theorem den67 (ok : Domain s h u) :
    val h u c67 = weight s h u * (2/(h:ℂ)) := by
  simp only [c67,val_add,val_mul,val_neg,val_sub,val_pow,val_h,val_u,val_nat,weight,
    Nat.cast_ofNat,Nat.cast_one]
  field_simp [ok.s0,ok.s1,ok.su,ok.u0,ok.u1,ok.h0,ok.h1,ok.rh]
  all_goals rw [ok.eq]
  all_goals ring

def c68 : Form := (.mul (.mul (.mul (.c 8) .h) .u) (.add (.sub (.mul .h .u) .h) (.c 1)))

theorem den68 (ok : Domain s h u) :
    val h u c68 = weight s h u * (2/((h:ℂ) - 1)) := by
  simp only [c68,val_add,val_mul,val_neg,val_sub,val_pow,val_h,val_u,val_nat,weight,
    Nat.cast_ofNat,Nat.cast_one]
  field_simp [ok.s0,ok.s1,ok.su,ok.u0,ok.u1,ok.h0,ok.h1,ok.rh]
  all_goals rw [ok.eq]
  all_goals ring

def c69 : Form := (.mul (.mul (.mul (.c 2) .u) (.pow (.sub .h (.c 1)) 2)) (.add (.sub (.mul .h .u) .h) (.c 1)))

theorem den69 (ok : Domain s h u) :
    val h u c69 = weight s h u * (((h:ℂ) - 1)/(2*(h:ℂ))) := by
  simp only [c69,val_add,val_mul,val_neg,val_sub,val_pow,val_h,val_u,val_nat,weight,
    Nat.cast_ofNat,Nat.cast_one]
  field_simp [ok.s0,ok.s1,ok.su,ok.u0,ok.u1,ok.h0,ok.h1,ok.rh]
  all_goals rw [ok.eq]
  all_goals ring

def c70 : Form := (.mul (.mul (.mul (.c 2) .h) .u) (.add (.sub (.mul .h .u) .h) (.c 1)))

theorem den70 (ok : Domain s h u) :
    val h u c70 = weight s h u * (1/(2*((h:ℂ) - 1))) := by
  simp only [c70,val_add,val_mul,val_neg,val_sub,val_pow,val_h,val_u,val_nat,weight,
    Nat.cast_ofNat,Nat.cast_one]
  field_simp [ok.s0,ok.s1,ok.su,ok.u0,ok.u1,ok.h0,ok.h1,ok.rh]
  all_goals rw [ok.eq]
  all_goals ring

def c71 : Form := (.mul (.mul (.mul (.c 2) .u) (.sub .h (.c 1))) (.add (.sub (.mul .h .u) .h) (.c 1)))

theorem den71 (ok : Domain s h u) :
    val h u c71 = weight s h u * (1/(2*(h:ℂ))) := by
  simp only [c71,val_add,val_mul,val_neg,val_sub,val_pow,val_h,val_u,val_nat,weight,
    Nat.cast_ofNat,Nat.cast_one]
  field_simp [ok.s0,ok.s1,ok.su,ok.u0,ok.u1,ok.h0,ok.h1,ok.rh]
  all_goals rw [ok.eq]
  all_goals ring

end
end Ericksen.AppendixJ.Radix
