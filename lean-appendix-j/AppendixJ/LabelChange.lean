import AppendixJ.LabelFrame
import AppendixJ.ReverseJet0
import AppendixJ.ReverseJet1
import AppendixJ.ReverseJet2
import AppendixJ.PlanarJet0
import AppendixJ.PlanarJet1
import AppendixJ.PlanarJet2

namespace Ericksen.AppendixJ
noncomputable section
set_option maxHeartbeats 1600000

/-- True reverses the labels. False exchanges the two planar labels. -/
def changeAxis (rev : Bool) := if rev then reverseAxes else planarAxes

def changeNine {A : Type} [Neg A] (rev : Bool) (b : Fin 9 → A) :=
  if rev then reverseNine b else planarNine b

variable {A : Type} [CommRing A] [Algebra ℂ A] (F : LabelFrame A) (rev : Bool)

theorem changeAxis_twice (i : Fin 3) : changeAxis rev (changeAxis rev i) = i := by
  cases rev <;> fin_cases i <;> rfl

omit [Algebra ℂ A] in
theorem changeNine_twice (b : Fin 9 → A) : changeNine rev (changeNine rev b) = b := by
  funext j
  cases rev <;> fin_cases j <;> first | rfl | exact neg_neg _

omit [Algebra ℂ A] in
theorem changeNine_map {R : Type} [CommRing R] (g : A →+ R) (b : Fin 9 → A) :
    g ∘ changeNine rev b = changeNine rev (g ∘ b) := by
  funext j
  cases rev <;> fin_cases j <;> first | rfl | exact map_neg g _

theorem LabelFrame.change_first (i : Fin 3) (j : Fin 9) :
    F.D (changeAxis rev i) (changeNine rev F.b j) =
      labelJet (F.d ∘ changeAxis rev) (changeNine rev F.b)
        (readSix (F.D ∘ changeAxis rev) (changeNine rev F.b)) i j := by
  have e (k : Fin 3) : F.D k ∘ changeNine rev F.b =
      changeNine rev (labelJet F.d F.b F.q k) := by
    rw [← show F.D k ∘ F.b = labelJet F.d F.b F.q k from funext (F.first k)]
    exact changeNine_map rev (F.D k).toLinearMap.toAddMonoidHom F.b
  have s : readSix (F.D ∘ changeAxis rev) (changeNine rev F.b) =
      selectSix fun k => changeNine rev (labelJet F.d F.b F.q (changeAxis rev k)) :=
    congrArg selectSix (funext fun k => e (changeAxis rev k))
  rw [s,show F.D (changeAxis rev i) (changeNine rev F.b j) = _ from congrFun (e _) j]
  cases rev <;> fin_cases i
  · exact planar_jet_0 _ F.simple _ _ j
  · exact planar_jet_1 _ F.simple _ _ j
  · exact planar_jet_2 _ F.simple _ _ j
  · exact reverse_jet_0 _ F.simple _ _ j
  · exact reverse_jet_1 _ F.simple _ _ j
  · exact reverse_jet_2 _ F.simple _ _ j

theorem LabelFrame.change_bracket (i j : Fin 3) (f : A) :
    F.D (changeAxis rev i) (F.D (changeAxis rev j) f) -
      F.D (changeAxis rev j) (F.D (changeAxis rev i) f) =
    ∑ k, labelCoeff (changeNine rev F.b) i j k * F.D (changeAxis rev k) f := by
  rw [F.bracket]
  cases rev <;> fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_three,changeAxis,changeNine,reverseAxes,planarAxes,reverseNine,
      planarNine,labelCoeff] <;> ring

def LabelFrame.change : LabelFrame A where
  d := F.d ∘ changeAxis rev
  simple := by
    obtain ⟨h,k,l,a,b,c⟩ := F.simple
    cases rev
    · exact ⟨k,h,l,a.symm,c.symm,b.symm⟩
    · exact ⟨l,k,h,b.symm,a.symm,c.symm⟩
  b := changeNine rev F.b
  D := F.D ∘ changeAxis rev
  first := F.change_first rev
  bracket := F.change_bracket rev

end
end Ericksen.AppendixJ
