import AppendixJ.FlashTables
import AppendixJ.FlashCoefficients0
import AppendixJ.FlashCoefficients2
import AppendixJ.FlashCoefficients3
import AppendixJ.FlashCoefficients4

namespace Ericksen.AppendixJ.Collision
open MvPolynomial Jet Section Radix
noncomputable section
set_option maxHeartbeats 40000000
set_option maxRecDepth 32000
set_option synthInstance.maxHeartbeats 260000
variable {s u : ℝ} {a : ℂ}

theorem part18 (_b : Place s u a) (x : Fin 9 → Expr) :
    (part x 18).realize a = labelPart (ascending s u) (Expr.realize a ∘ x) 18 := by
  simp only [part,Expr.realize,labelPart,Function.comp_apply]

theorem pair18 (_b : Place s u a) (x v : Fin 9 → Expr) :
    (pair x v 18).realize a = diff (Expr.realize a ∘ x) (Expr.realize a ∘ v)
      (labelPart (ascending s u) X 18) := by
  simp only [pair,Expr.realize,labelPart,Pivot.diff_add,Pivot.diff_smul,Pivot.diff_pair,
    Function.comp_apply]
  simp [diff]

theorem part19 (_b : Place s u a) (x : Fin 9 → Expr) :
    (part x 19).realize a = labelPart (ascending s u) (Expr.realize a ∘ x) 19 := by
  simp only [part,Expr.realize,labelPart,Function.comp_apply]

theorem pair19 (_b : Place s u a) (x v : Fin 9 → Expr) :
    (pair x v 19).realize a = diff (Expr.realize a ∘ x) (Expr.realize a ∘ v)
      (labelPart (ascending s u) X 19) := by
  simp only [pair,Expr.realize,labelPart,Pivot.diff_add,Pivot.diff_smul,Pivot.diff_pair,
    Function.comp_apply]
  simp [diff]

theorem part20 (b : Place s u a) (x : Fin 9 → Expr) :
    (part x 20).realize a = labelPart (ascending s u) (Expr.realize a ∘ x) 20 := by
  simp only [part,Expr.realize,eq24 b,labelPart,Function.comp_apply]

theorem pair20 (b : Place s u a) (x v : Fin 9 → Expr) :
    (pair x v 20).realize a = diff (Expr.realize a ∘ x) (Expr.realize a ∘ v)
      (labelPart (ascending s u) X 20) := by
  simp only [pair,Expr.realize,eq24 b,labelPart,Pivot.diff_add,Pivot.diff_smul,Pivot.diff_pair,
    Function.comp_apply]

theorem part21 (b : Place s u a) (x : Fin 9 → Expr) :
    (part x 21).realize a = labelPart (ascending s u) (Expr.realize a ∘ x) 21 := by
  simp only [part,Expr.realize,eq2 b,eq30 b,eq33 b,eq34 b,eq35 b,eq36 b,eq37 b,labelPart,Function.comp_apply]
  rfl

theorem pair21 (b : Place s u a) (x v : Fin 9 → Expr) :
    (pair x v 21).realize a = diff (Expr.realize a ∘ x) (Expr.realize a ∘ v)
      (labelPart (ascending s u) X 21) := by
  simp only [pair,Expr.realize,eq2 b,eq30 b,eq33 b,eq34 b,eq35 b,eq36 b,eq37 b,labelPart,Pivot.diff_add,Pivot.diff_smul,Pivot.diff_pair,
    Function.comp_apply]
  rfl

theorem part22 (b : Place s u a) (x : Fin 9 → Expr) :
    (part x 22).realize a = labelPart (ascending s u) (Expr.realize a ∘ x) 22 := by
  simp only [part,Expr.realize,eq24 b,eq38 b,labelPart,Function.comp_apply]
  rfl

theorem pair22 (b : Place s u a) (x v : Fin 9 → Expr) :
    (pair x v 22).realize a = diff (Expr.realize a ∘ x) (Expr.realize a ∘ v)
      (labelPart (ascending s u) X 22) := by
  simp only [pair,Expr.realize,eq24 b,eq38 b,labelPart,Pivot.diff_add,Pivot.diff_smul,Pivot.diff_pair,
    Function.comp_apply]
  rfl

theorem part23 (_b : Place s u a) (x : Fin 9 → Expr) :
    (part x 23).realize a = labelPart (ascending s u) (Expr.realize a ∘ x) 23 := by
  simp only [part,Expr.realize,labelPart,Function.comp_apply]

theorem pair23 (_b : Place s u a) (x v : Fin 9 → Expr) :
    (pair x v 23).realize a = diff (Expr.realize a ∘ x) (Expr.realize a ∘ v)
      (labelPart (ascending s u) X 23) := by
  simp only [pair,Expr.realize,labelPart,Pivot.diff_add,Pivot.diff_smul,Pivot.diff_pair,
    Function.comp_apply]
  simp [diff]

theorem part24 (_b : Place s u a) (x : Fin 9 → Expr) :
    (part x 24).realize a = labelPart (ascending s u) (Expr.realize a ∘ x) 24 := by
  simp only [part,Expr.realize,labelPart,Function.comp_apply]

theorem pair24 (_b : Place s u a) (x v : Fin 9 → Expr) :
    (pair x v 24).realize a = diff (Expr.realize a ∘ x) (Expr.realize a ∘ v)
      (labelPart (ascending s u) X 24) := by
  simp only [pair,Expr.realize,labelPart,Pivot.diff_add,Pivot.diff_smul,Pivot.diff_pair,
    Function.comp_apply]
  simp [diff]

theorem part25 (b : Place s u a) (x : Fin 9 → Expr) :
    (part x 25).realize a = labelPart (ascending s u) (Expr.realize a ∘ x) 25 := by
  simp only [part,Expr.realize,eq2 b,eq30 b,eq39 b,eq40 b,eq41 b,eq42 b,eq43 b,labelPart,Function.comp_apply]
  rfl

theorem pair25 (b : Place s u a) (x v : Fin 9 → Expr) :
    (pair x v 25).realize a = diff (Expr.realize a ∘ x) (Expr.realize a ∘ v)
      (labelPart (ascending s u) X 25) := by
  simp only [pair,Expr.realize,eq2 b,eq30 b,eq39 b,eq40 b,eq41 b,eq42 b,eq43 b,labelPart,Pivot.diff_add,Pivot.diff_smul,Pivot.diff_pair,
    Function.comp_apply]
  rfl

theorem part26 (_b : Place s u a) (x : Fin 9 → Expr) :
    (part x 26).realize a = labelPart (ascending s u) (Expr.realize a ∘ x) 26 := by
  simp only [part,Expr.realize,labelPart,Function.comp_apply]

theorem pair26 (_b : Place s u a) (x v : Fin 9 → Expr) :
    (pair x v 26).realize a = diff (Expr.realize a ∘ x) (Expr.realize a ∘ v)
      (labelPart (ascending s u) X 26) := by
  simp only [pair,Expr.realize,labelPart,Pivot.diff_add,Pivot.diff_smul,Pivot.diff_pair,
    Function.comp_apply]
  simp [diff]

end
end Ericksen.AppendixJ.Collision
