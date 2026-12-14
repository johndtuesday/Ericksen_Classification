import AppendixJ.ComponentLabels

namespace Ericksen.AppendixJ
noncomputable section
set_option maxHeartbeats 2400000

/-- The two orientation-preserving frame changes realizing the two
independent choices of square root. True switches the first root. -/
def signAxes {M : Type} [Neg M] (v : Bool) (x : Fin 3 → M) : Fin 3 → M :=
  if v then ![-x 0,x 1,-x 2] else ![-x 0,-x 1,x 2]

def signNine {M : Type} [Neg M] (v : Bool) (x : Fin 9 → M) : Fin 9 → M :=
  if v then ![x 0,-x 1,x 2,-x 3,x 4,-x 5,x 6,-x 7,x 8] else ![-x 0,-x 1,x 2,x 3,x 4,-x 5,x 6,x 7,-x 8]

variable {A : Type} [CommRing A] [Algebra ℂ A] (F : LabelFrame A) (v : Bool)

theorem LabelFrame.sign_bracket (i j : Fin 3) (f : A) :
    signAxes v F.D i (signAxes v F.D j f) - signAxes v F.D j (signAxes v F.D i f) =
      ∑ k, labelCoeff (signNine v F.b) i j k * signAxes v F.D k f := by
  have h := F.bracket i j f
  cases v <;> fin_cases i <;> fin_cases j <;>
    simp [signAxes,signNine,labelCoeff,Fin.sum_univ_three] at h ⊢ <;>
    first | linear_combination h | linear_combination -h

theorem signAxes_twice {M : Type} [AddCommGroup M] (x : Fin 3 → M) :
    signAxes v (signAxes v x) = x := by
  funext i
  cases v <;> fin_cases i <;> first | rfl | exact neg_neg _

theorem signNine_twice {M : Type} [AddCommGroup M] (x : Fin 9 → M) :
    signNine v (signNine v x) = x := by
  funext i
  cases v <;> fin_cases i <;> first | rfl | exact neg_neg _

end
end Ericksen.AppendixJ
