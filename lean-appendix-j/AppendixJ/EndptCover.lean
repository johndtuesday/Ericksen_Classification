import AppendixJ.EndptPower

namespace Ericksen.AppendixJ.Ends
open Radix
noncomputable section

def basic : Form := .mul (.mul (.mul (.pow .h 3) (.pow (.sub .h (.c 1)) 3)) .u)
  (.add (.mul .h (.sub .u (.c 1))) (.c 1))

def gate : Cut → Form
  | .first => .mul basic Gap.d0
  | .second => .mul basic Gap.d1
  | .third => .mul basic (.pow Gap.d2 2)
  | .gap => .mul (.mul .u (.sub (.mul (.c 2) .u) (.c 1))) (.sub (.mul (.c 17447) .u) (.c 4688))

theorem denominator_ne (c : Cut) (h u : ℝ) {d t : Form} {n : ℕ}
    (nz : (gate c).read h u ≠ 0) (pos : 0 < n)
    (e : zeroTest (.sub (.mul d t) (.mul (.c n) (gate c))) = true) :
    d.read h u ≠ 0 := by
  have eq := vanishes e h u
  simp only [Form.read,sub_eq_zero] at eq
  intro bad
  rw [bad,zero_mul] at eq
  exact (mul_ne_zero (Nat.cast_ne_zero.mpr pos.ne') nz) eq.symm

end
end Ericksen.AppendixJ.Ends
