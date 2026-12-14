import AppendixJ.FlashFrame
import AppendixJ.FlashRestore
import AppendixJ.FlashTerminal

namespace Ericksen.AppendixJ.Collision
open MvPolynomial Jet Section Radix
noncomputable section
set_option maxHeartbeats 12000000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 280000

variable {s u : ℝ} {a : ℂ}
variable (b : Place s u a)
include b

theorem middle_eq (i : Fin 3) :
    Expr.realize a ∘ middle i = second (ascending s u) bx qx tx i := by
  funext j
  rw [Function.comp_apply,middle,Expr.realize,fromRestore b,force_eq b]
  rfl

theorem preliminary_eq (i : Fin 3) (j : Fin 17) :
    (preliminary i j).realize a = Normal.flow (ascending s u) i 0 (X j) := by
  rw [Normal.flow,mkDerivation_X]
  change (Expr.realize a ∘ preliminary i) j = _
  simp only [preliminary,map_join,first_eq b,middle_eq b]
  rfl

theorem upper_eq (i : Fin 3) :
    Expr.realize a ∘ upper i = top (ascending s u) bx qx (second (ascending s u) bx qx tx) i := by
  funext j
  rw [Function.comp_apply,upper,Expr.realize,derivative _ (preliminary_eq b i),Normal.flow_top]
  exact congrArg _ (congrFun (force_eq b) j)

theorem crossed :
    (fun i => Expr.realize a ∘ cross middle i) =
      transport bx (second (ascending s u) bx qx tx) := by
  simp only [cross_eq,middle_eq b]

theorem last_eq (i : Fin 3) :
    Expr.realize a ∘ finalField i = lastField (ascending s u) bx qx tx i := by
  funext j
  rw [Function.comp_apply,finalField,Expr.realize,fromTerminal b,crossed b]
  simp only [upper_eq b]
  rfl

theorem vel_eq (i : Fin 3) (j : Fin 17) :
    (vel i j).realize a = spatial (ascending s u) i (X j) := by
  rw [spatial_X]
  change (Expr.realize a ∘ vel i) j = _
  simp only [vel,map_join,first_eq b,middle_eq b,last_eq b]
  rfl

theorem step_eq (i : Fin 3) (e : Expr) :
    (spatialStep i e).realize a = spatial (ascending s u) i (e.realize a) :=
  derivative _ (vel_eq b i) e

end
end Ericksen.AppendixJ.Collision
