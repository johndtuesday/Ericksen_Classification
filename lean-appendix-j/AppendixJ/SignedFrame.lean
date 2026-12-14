import AppendixJ.SignJet0
import AppendixJ.SignJet1
import AppendixJ.SignJet2

namespace Ericksen.AppendixJ
noncomputable section
set_option maxHeartbeats 2000000
variable {A : Type} [CommRing A] [Algebra ℂ A] (F : LabelFrame A) (v : Bool)

def LabelFrame.signed : LabelFrame A where
  d := F.d
  simple := F.simple
  b := signNine v F.b
  D := signAxes v F.D
  first := by
    intro i
    fin_cases i
    · exact F.sign_first_0 v
    · exact F.sign_first_1 v
    · exact F.sign_first_2 v
  bracket := F.sign_bracket v

theorem LabelFrame.signed_twice : (F.signed v).signed v = F := by
  cases F
  simp only [signed,signAxes_twice,signNine_twice]

theorem LabelFrame.signed_range_le : (F.signed v).read.range ≤ F.read.range := by
  apply LabelFrame.range_le
  · intro k
    cases v <;> fin_cases k <;>
      first | exact F.b_mem _ | exact F.read.range.neg_mem (F.b_mem _)
  · intro i k
    cases v <;> fin_cases i <;> fin_cases k <;>
      dsimp [signed,signNine,signAxes] <;> (try simp only [Derivation.neg_apply,map_neg,neg_neg]) <;>
      first | exact F.db_mem _ _ | exact F.read.range.neg_mem (F.db_mem _ _)
  · intro i j k
    cases v <;> fin_cases i <;> fin_cases j <;> fin_cases k <;>
      dsimp [signed,signNine,signAxes] <;> (try simp only [Derivation.neg_apply,map_neg,neg_neg]) <;>
      first | exact F.ddb_mem _ _ _ | exact F.read.range.neg_mem (F.ddb_mem _ _ _)

theorem LabelFrame.signed_full (full : F.full) : (F.signed v).full := by
  have back := (F.signed v).signed_range_le v
  rw [F.signed_twice] at back
  exact fun x => back (show x ∈ F.read.range from full x)

end
end Ericksen.AppendixJ
