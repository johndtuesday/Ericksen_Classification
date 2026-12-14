import AppendixJ.FlashPairs0
import AppendixJ.FlashPairs1
import AppendixJ.FlashPairs2
import AppendixJ.FlashSymbol
import AppendixJ.FlashSystem

namespace Ericksen.AppendixJ.Collision
open MvPolynomial Jet Section Radix
noncomputable section
set_option maxHeartbeats 40000000
set_option maxRecDepth 32000
set_option synthInstance.maxHeartbeats 260000
variable {s u : ℝ} {a : ℂ}

variable (b : Place s u a)
include b

theorem part_eq (x : Fin 9 → Expr) (i : Fin 27) :
    (part x i).realize a = labelPart (ascending s u) (Expr.realize a ∘ x) i := by
  fin_cases i
  · exact part0 b x
  · exact part1 b x
  · exact part2 b x
  · exact part3 b x
  · exact part4 b x
  · exact part5 b x
  · exact part6 b x
  · exact part7 b x
  · exact part8 b x
  · exact part9 b x
  · exact part10 b x
  · exact part11 b x
  · exact partLabel12 b x
  · exact part13 b x
  · exact part14 b x
  · exact part15 b x
  · exact part16 b x
  · exact part17 b x
  · exact part18 b x
  · exact part19 b x
  · exact part20 b x
  · exact part21 b x
  · exact part22 b x
  · exact part23 b x
  · exact part24 b x
  · exact part25 b x
  · exact part26 b x

theorem pair_eq (x v : Fin 9 → Expr) (i : Fin 27) :
    (pair x v i).realize a = diff (Expr.realize a ∘ x) (Expr.realize a ∘ v)
      (labelPart (ascending s u) X i) := by
  fin_cases i
  · exact pair0 b x v
  · exact pair1 b x v
  · exact pair2 b x v
  · exact pair3 b x v
  · exact pair4 b x v
  · exact pair5 b x v
  · exact pair6 b x v
  · exact pair7 b x v
  · exact pair8 b x v
  · exact pair9 b x v
  · exact pair10 b x v
  · exact pair11 b x v
  · exact pair12 b x v
  · exact pair13 b x v
  · exact pair14 b x v
  · exact pair15 b x v
  · exact pair16 b x v
  · exact pair17 b x v
  · exact pair18 b x v
  · exact pair19 b x v
  · exact pair20 b x v
  · exact pair21 b x v
  · exact pair22 b x v
  · exact pair23 b x v
  · exact pair24 b x v
  · exact pair25 b x v
  · exact pair26 b x v

theorem first_eq (i : Fin 3) :
    Expr.realize a ∘ first i = labelJet (ascending s u) bx qx i := by
  funext j
  rw [Function.comp_apply,first,Expr.realize,Expr.realize,part_eq b,fromSymbol b]
  rfl

omit b in
theorem bracket_eq (p k : Fin 3) :
    (bracket p k).realize a = labelCoeff bx (left p) (right p) k := by
  fin_cases p <;> fin_cases k <;> rfl

omit b in
theorem cross_eq {n : ℕ} (v : Fin 3 → Fin n → Expr) (p : Fin 3) :
    Expr.realize a ∘ cross v p = transport bx (fun i => Expr.realize a ∘ v i) p := by
  funext k
  simp only [Function.comp_apply,cross,Expr.realize,bracket_eq,transport,Fin.sum_univ_three]

theorem force_eq :
    Expr.realize a ∘ force = forceAt (ascending s u) bx qx := by
  funext j
  simp only [Function.comp_apply,force,Expr.realize,negOne_read,neg_one_smul,pair_eq b,first_eq b]
  have e := congrFun (cross_eq (a:=a) first (pairAt j).1) (pairAt j).2
  simp only [Function.comp_apply] at e
  rw [e]
  simp only [first_eq b,forceAt,sub_eq_add_neg,Function.comp_apply]
  rfl

end
end Ericksen.AppendixJ.Collision
