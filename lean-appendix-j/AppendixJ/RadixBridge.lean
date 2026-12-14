import AppendixJ.RadixAssemble
import AppendixJ.RadixDifference
import AppendixJ.RadixCharacters
import AppendixJ.RadixMatch
import AppendixJ.RadixCurveMatch
import AppendixJ.BalanceMinors

namespace Ericksen.AppendixJ.Radix
open Jet Balance
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

attribute [local irreducible] matrixOff matrixOn direct matrixAt rows heisenbergMinor

variable {s u : ℝ} {v w : ℂ} (hs : 0 < s) (lo : s < 1) (hi : 1 < u)
  (hv : v^2 = (((s-1)/(u-1) : ℝ) : ℂ) - 1) (hw : w^2 = -(((s-1)/(u-1) : ℝ) : ℂ))

include hs lo hi hv hw

theorem compare_entry (r : Fin 56) (k : Fin 17) (a b : Fin 4) (z p : Form)
    (e : read4 ((s-1)/(u-1)) u v w (difference r k a b z p) = 0) :
    val ((s-1)/(u-1)) u z * (character v w b *
      matrixAt (ascending s u) (heisenbergState v w) r k) =
      character v w a * val ((s-1)/(u-1)) u p := by
  have ok := domain hs lo hi
  have sp : SimpleRuler (s:ℂ) 1 u := ⟨ok.s0,one_ne_zero,ok.u0,sub_ne_zero.mp ok.s1,
    sub_ne_zero.mp ok.u1,(sub_ne_zero.mp ok.su).symm⟩
  have n := (null_squares hi).mpr ⟨hv,hw⟩
  rw [ascending,direct_matrix sp n]
  rw [difference,read_minus,read_times,read_times,read_twist hv hw,read_twist hv hw,
    raw_entry ok hv hw,val_pow,den1 ok,mul_one,read_inject,sub_eq_zero] at e
  apply mul_left_cancel₀ (pow_ne_zero (multiplicity r) ok.unit)
  rw [← e]
  unfold ascending
  ac_rfl

theorem off_entry {i j : Fin 14} (q : ordinaryCheck i j = true) :
    (offScale s ((s-1)/(u-1)) u i : ℂ) * (colOffSign v w j *
      matrixAt (ascending s u) (heisenbergState v w)
        (heisenbergOrdinaryRows i) (heisenbergOrdinaryColumns (.inl j))) =
      rowOffSign v w i * (matrixOff ((s-1)/(u-1)) u i j : ℂ) := by
  have z := test_zero (h := (s-1)/(u-1)) (u := u)
    (fun _ t => quiet_zero t _ _) (show vanishes quiet _ = true from q) v w
  have e := compare_entry hs lo hi hv hw _ _ _ _ _ _ z
  rw [off_scale (domain hs lo hi),off_row,off_col] at e
  exact e.trans (congrArg (fun p : ℝ => rowOffSign v w i * (p:ℂ)) (real_entry _ _ _ _))

theorem on_entry (on : s*u = 1) {i j : Fin 14} (q : specialCheck i j = true) :
    (onScale u i : ℂ) * (colOnSign v w j *
      matrixAt (ascending s u) (heisenbergState v w)
        (heisenbergProgressionRows i) (heisenbergProgressionColumns (.inl j))) =
      rowOnSign v w i * (matrixOn u i j : ℂ) := by
  have t : (s-1)/(u-1)*u = -1 := by
    obtain ⟨_,_,_,_,_,iff,_⟩ := heisenberg_chamber hs lo hi
    exact eq_neg_of_add_eq_zero_left (iff.mpr on)
  have z := test_zero (take_rev (domain hs lo hi).u0 t) (show vanishes quietRev _ = true from q) v w
  have e := compare_entry hs lo hi hv hw _ _ _ _ _ _ z
  rw [on_scale,on_row,on_col] at e
  exact e.trans (congrArg (fun p : ℝ => rowOnSign v w i * (p:ℂ)) (curve_entry _ _ _ _))

end
end Ericksen.AppendixJ.Radix
