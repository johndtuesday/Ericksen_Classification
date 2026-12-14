import AppendixJ.FlashTables
import AppendixJ.FlashCoefficients0
import AppendixJ.FlashCoefficients1
import AppendixJ.FlashCoefficients2
import AppendixJ.FlashCoefficients3

namespace Ericksen.AppendixJ.Collision
open MvPolynomial Jet Section Radix
noncomputable section
set_option maxHeartbeats 40000000
set_option maxRecDepth 32000
set_option synthInstance.maxHeartbeats 260000
variable {s u : ℝ} {a : ℂ}

theorem part9 (b : Place s u a) (x : Fin 9 → Expr) :
    (part x 9).realize a = labelPart (ascending s u) (Expr.realize a ∘ x) 9 := by
  simp only [part,Expr.realize,eq2 b,eq5 b,eq17 b,eq18 b,eq19 b,eq20 b,eq21 b,labelPart,Function.comp_apply]
  rfl

theorem pair9 (b : Place s u a) (x v : Fin 9 → Expr) :
    (pair x v 9).realize a = diff (Expr.realize a ∘ x) (Expr.realize a ∘ v)
      (labelPart (ascending s u) X 9) := by
  simp only [pair,Expr.realize,eq2 b,eq5 b,eq17 b,eq18 b,eq19 b,eq20 b,eq21 b,labelPart,Pivot.diff_add,Pivot.diff_smul,Pivot.diff_pair,
    Function.comp_apply]
  rfl

theorem part10 (_b : Place s u a) (x : Fin 9 → Expr) :
    (part x 10).realize a = labelPart (ascending s u) (Expr.realize a ∘ x) 10 := by
  simp only [part,Expr.realize,labelPart,Function.comp_apply]

theorem pair10 (_b : Place s u a) (x v : Fin 9 → Expr) :
    (pair x v 10).realize a = diff (Expr.realize a ∘ x) (Expr.realize a ∘ v)
      (labelPart (ascending s u) X 10) := by
  simp only [pair,Expr.realize,labelPart,Pivot.diff_add,Pivot.diff_smul,Pivot.diff_pair,
    Function.comp_apply]
  simp [diff]

theorem part11 (b : Place s u a) (x : Fin 9 → Expr) :
    (part x 11).realize a = labelPart (ascending s u) (Expr.realize a ∘ x) 11 := by
  simp only [part,Expr.realize,eq0 b,eq22 b,eq23 b,labelPart,Function.comp_apply]
  rfl

theorem pair11 (b : Place s u a) (x v : Fin 9 → Expr) :
    (pair x v 11).realize a = diff (Expr.realize a ∘ x) (Expr.realize a ∘ v)
      (labelPart (ascending s u) X 11) := by
  simp only [pair,Expr.realize,eq0 b,eq22 b,eq23 b,labelPart,Pivot.diff_add,Pivot.diff_smul,Pivot.diff_pair,
    Function.comp_apply]
  rfl

theorem partLabel12 (b : Place s u a) (x : Fin 9 → Expr) :
    (part x 12).realize a = labelPart (ascending s u) (Expr.realize a ∘ x) 12 := by
  simp only [part,Expr.realize,eq1 b,labelPart,Function.comp_apply]

theorem pair12 (b : Place s u a) (x v : Fin 9 → Expr) :
    (pair x v 12).realize a = diff (Expr.realize a ∘ x) (Expr.realize a ∘ v)
      (labelPart (ascending s u) X 12) := by
  simp only [pair,Expr.realize,eq1 b,labelPart,Pivot.diff_add,Pivot.diff_smul,Pivot.diff_pair,
    Function.comp_apply]

theorem part13 (b : Place s u a) (x : Fin 9 → Expr) :
    (part x 13).realize a = labelPart (ascending s u) (Expr.realize a ∘ x) 13 := by
  simp only [part,Expr.realize,eq0 b,eq24 b,labelPart,Function.comp_apply]

theorem pair13 (b : Place s u a) (x v : Fin 9 → Expr) :
    (pair x v 13).realize a = diff (Expr.realize a ∘ x) (Expr.realize a ∘ v)
      (labelPart (ascending s u) X 13) := by
  simp only [pair,Expr.realize,eq0 b,eq24 b,labelPart,Pivot.diff_add,Pivot.diff_smul,Pivot.diff_pair,
    Function.comp_apply]

theorem part14 (b : Place s u a) (x : Fin 9 → Expr) :
    (part x 14).realize a = labelPart (ascending s u) (Expr.realize a ∘ x) 14 := by
  simp only [part,Expr.realize,eq1 b,eq2 b,eq3 b,labelPart,Function.comp_apply]
  rfl

theorem pair14 (b : Place s u a) (x v : Fin 9 → Expr) :
    (pair x v 14).realize a = diff (Expr.realize a ∘ x) (Expr.realize a ∘ v)
      (labelPart (ascending s u) X 14) := by
  simp only [pair,Expr.realize,eq1 b,eq2 b,eq3 b,labelPart,Pivot.diff_add,Pivot.diff_smul,Pivot.diff_pair,
    Function.comp_apply]
  rfl

theorem part15 (b : Place s u a) (x : Fin 9 → Expr) :
    (part x 15).realize a = labelPart (ascending s u) (Expr.realize a ∘ x) 15 := by
  simp only [part,Expr.realize,eq24 b,eq25 b,eq26 b,labelPart,Function.comp_apply]
  rfl

theorem pair15 (b : Place s u a) (x v : Fin 9 → Expr) :
    (pair x v 15).realize a = diff (Expr.realize a ∘ x) (Expr.realize a ∘ v)
      (labelPart (ascending s u) X 15) := by
  simp only [pair,Expr.realize,eq24 b,eq25 b,eq26 b,labelPart,Pivot.diff_add,Pivot.diff_smul,Pivot.diff_pair,
    Function.comp_apply]
  rfl

theorem part16 (b : Place s u a) (x : Fin 9 → Expr) :
    (part x 16).realize a = labelPart (ascending s u) (Expr.realize a ∘ x) 16 := by
  simp only [part,Expr.realize,eq0 b,eq2 b,labelPart,Function.comp_apply]

theorem pair16 (b : Place s u a) (x v : Fin 9 → Expr) :
    (pair x v 16).realize a = diff (Expr.realize a ∘ x) (Expr.realize a ∘ v)
      (labelPart (ascending s u) X 16) := by
  simp only [pair,Expr.realize,eq0 b,eq2 b,labelPart,Pivot.diff_add,Pivot.diff_smul,Pivot.diff_pair,
    Function.comp_apply]

theorem part17 (b : Place s u a) (x : Fin 9 → Expr) :
    (part x 17).realize a = labelPart (ascending s u) (Expr.realize a ∘ x) 17 := by
  simp only [part,Expr.realize,eq1 b,eq27 b,eq28 b,eq29 b,eq30 b,eq31 b,eq32 b,labelPart,Function.comp_apply]
  rfl

theorem pair17 (b : Place s u a) (x v : Fin 9 → Expr) :
    (pair x v 17).realize a = diff (Expr.realize a ∘ x) (Expr.realize a ∘ v)
      (labelPart (ascending s u) X 17) := by
  simp only [pair,Expr.realize,eq1 b,eq27 b,eq28 b,eq29 b,eq30 b,eq31 b,eq32 b,labelPart,Pivot.diff_add,Pivot.diff_smul,Pivot.diff_pair,
    Function.comp_apply]
  rfl

end
end Ericksen.AppendixJ.Collision
