import AppendixJ.FlashTables
import AppendixJ.FlashCoefficients0
import AppendixJ.FlashCoefficients1

namespace Ericksen.AppendixJ.Collision
open MvPolynomial Jet Section Radix
noncomputable section
set_option maxHeartbeats 40000000
set_option maxRecDepth 32000
set_option synthInstance.maxHeartbeats 260000
variable {s u : ℝ} {a : ℂ}

theorem part0 (b : Place s u a) (x : Fin 9 → Expr) :
    (part x 0).realize a = labelPart (ascending s u) (Expr.realize a ∘ x) 0 := by
  simp only [part,Expr.realize,eq0 b,eq1 b,eq2 b,eq3 b,labelPart,Function.comp_apply]
  rfl

theorem pair0 (b : Place s u a) (x v : Fin 9 → Expr) :
    (pair x v 0).realize a = diff (Expr.realize a ∘ x) (Expr.realize a ∘ v)
      (labelPart (ascending s u) X 0) := by
  simp only [pair,Expr.realize,eq0 b,eq1 b,eq2 b,eq3 b,labelPart,Pivot.diff_add,Pivot.diff_smul,Pivot.diff_pair,
    Function.comp_apply]
  rfl

theorem part1 (b : Place s u a) (x : Fin 9 → Expr) :
    (part x 1).realize a = labelPart (ascending s u) (Expr.realize a ∘ x) 1 := by
  simp only [part,Expr.realize,eq1 b,eq4 b,eq5 b,eq6 b,eq7 b,eq8 b,eq9 b,labelPart,Function.comp_apply]
  rfl

theorem pair1 (b : Place s u a) (x v : Fin 9 → Expr) :
    (pair x v 1).realize a = diff (Expr.realize a ∘ x) (Expr.realize a ∘ v)
      (labelPart (ascending s u) X 1) := by
  simp only [pair,Expr.realize,eq1 b,eq4 b,eq5 b,eq6 b,eq7 b,eq8 b,eq9 b,labelPart,Pivot.diff_add,Pivot.diff_smul,Pivot.diff_pair,
    Function.comp_apply]
  rfl

theorem part2 (b : Place s u a) (x : Fin 9 → Expr) :
    (part x 2).realize a = labelPart (ascending s u) (Expr.realize a ∘ x) 2 := by
  simp only [part,Expr.realize,eq0 b,eq10 b,labelPart,Function.comp_apply]
  rfl

theorem pair2 (b : Place s u a) (x v : Fin 9 → Expr) :
    (pair x v 2).realize a = diff (Expr.realize a ∘ x) (Expr.realize a ∘ v)
      (labelPart (ascending s u) X 2) := by
  simp only [pair,Expr.realize,eq0 b,eq10 b,labelPart,Pivot.diff_add,Pivot.diff_smul,Pivot.diff_pair,
    Function.comp_apply]
  rfl

theorem part3 (b : Place s u a) (x : Fin 9 → Expr) :
    (part x 3).realize a = labelPart (ascending s u) (Expr.realize a ∘ x) 3 := by
  simp only [part,Expr.realize,eq0 b,eq1 b,labelPart,Function.comp_apply]

theorem pair3 (b : Place s u a) (x v : Fin 9 → Expr) :
    (pair x v 3).realize a = diff (Expr.realize a ∘ x) (Expr.realize a ∘ v)
      (labelPart (ascending s u) X 3) := by
  simp only [pair,Expr.realize,eq0 b,eq1 b,labelPart,Pivot.diff_add,Pivot.diff_smul,Pivot.diff_pair,
    Function.comp_apply]

theorem part4 (b : Place s u a) (x : Fin 9 → Expr) :
    (part x 4).realize a = labelPart (ascending s u) (Expr.realize a ∘ x) 4 := by
  simp only [part,Expr.realize,eq0 b,eq11 b,labelPart,Function.comp_apply]
  rfl

theorem pair4 (b : Place s u a) (x v : Fin 9 → Expr) :
    (pair x v 4).realize a = diff (Expr.realize a ∘ x) (Expr.realize a ∘ v)
      (labelPart (ascending s u) X 4) := by
  simp only [pair,Expr.realize,eq0 b,eq11 b,labelPart,Pivot.diff_add,Pivot.diff_smul,Pivot.diff_pair,
    Function.comp_apply]
  rfl

theorem part5 (b : Place s u a) (x : Fin 9 → Expr) :
    (part x 5).realize a = labelPart (ascending s u) (Expr.realize a ∘ x) 5 := by
  simp only [part,Expr.realize,eq1 b,eq5 b,eq12 b,eq13 b,eq14 b,eq15 b,eq16 b,labelPart,Function.comp_apply]
  rfl

theorem pair5 (b : Place s u a) (x v : Fin 9 → Expr) :
    (pair x v 5).realize a = diff (Expr.realize a ∘ x) (Expr.realize a ∘ v)
      (labelPart (ascending s u) X 5) := by
  simp only [pair,Expr.realize,eq1 b,eq5 b,eq12 b,eq13 b,eq14 b,eq15 b,eq16 b,labelPart,Pivot.diff_add,Pivot.diff_smul,Pivot.diff_pair,
    Function.comp_apply]
  rfl

theorem part6 (b : Place s u a) (x : Fin 9 → Expr) :
    (part x 6).realize a = labelPart (ascending s u) (Expr.realize a ∘ x) 6 := by
  simp only [part,Expr.realize,eq0 b,labelPart,Function.comp_apply]

theorem pair6 (b : Place s u a) (x v : Fin 9 → Expr) :
    (pair x v 6).realize a = diff (Expr.realize a ∘ x) (Expr.realize a ∘ v)
      (labelPart (ascending s u) X 6) := by
  simp only [pair,Expr.realize,eq0 b,labelPart,Pivot.diff_add,Pivot.diff_smul,Pivot.diff_pair,
    Function.comp_apply]

theorem part7 (b : Place s u a) (x : Fin 9 → Expr) :
    (part x 7).realize a = labelPart (ascending s u) (Expr.realize a ∘ x) 7 := by
  simp only [part,Expr.realize,eq1 b,eq2 b,labelPart,Function.comp_apply]

theorem pair7 (b : Place s u a) (x v : Fin 9 → Expr) :
    (pair x v 7).realize a = diff (Expr.realize a ∘ x) (Expr.realize a ∘ v)
      (labelPart (ascending s u) X 7) := by
  simp only [pair,Expr.realize,eq1 b,eq2 b,labelPart,Pivot.diff_add,Pivot.diff_smul,Pivot.diff_pair,
    Function.comp_apply]

theorem part8 (b : Place s u a) (x : Fin 9 → Expr) :
    (part x 8).realize a = labelPart (ascending s u) (Expr.realize a ∘ x) 8 := by
  simp only [part,Expr.realize,eq1 b,eq3 b,labelPart,Function.comp_apply]
  rfl

theorem pair8 (b : Place s u a) (x v : Fin 9 → Expr) :
    (pair x v 8).realize a = diff (Expr.realize a ∘ x) (Expr.realize a ∘ v)
      (labelPart (ascending s u) X 8) := by
  simp only [pair,Expr.realize,eq1 b,eq3 b,labelPart,Pivot.diff_add,Pivot.diff_smul,Pivot.diff_pair,
    Function.comp_apply]
  rfl

end
end Ericksen.AppendixJ.Collision
