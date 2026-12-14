import AppendixJ.ArcsJoin
import AppendixJ.ArcsLift

namespace Ericksen.AppendixJ.ArcJet
open MvPolynomial Jet Section Radix Collision
noncomputable section
set_option maxHeartbeats 28000000
set_option maxRecDepth 30000
set_option synthInstance.maxHeartbeats 280000
variable {s u : ℝ} {a : ℂ}

open Axial (Y Source PivotGraph Entry extend pull source)

/-- Data needed on the collision plane even when a row occurs directly. -/
def PlaneValues (H : PivotGraph s u a) (r : Source) : Prop :=
  (∀ x t : ℂ, Polar.sample 3 (collisionPlane a x t) (row H r) =
    2*a*r.planeCoeff.read a 0*(x^2*t)) ∧
  (∀ x t : ℂ, x*t = 0 → Polar.sample 4 (collisionPlane a x t) (row H r) =
    Axial.read a (Axial.binary x t) r.axesValues)

def QuadValue (H : PivotGraph s u a) (r : Source) : Prop :=
  ∀ y : Y, Polar.sample 2 y (row H r) = Axial.read a (Axial.monomial y) r.quadratic

def PlaneChecks (r : Source) : Prop :=
  flat r = true ∧ smallCube r = true ∧ left r = true ∧ right r = true

theorem checked_plane (b : Place s u a) (H : PivotGraph s u a)
    (i : Fin 21) (h : PlaneChecks (source i)) : PlaneValues H (source i) := by
  let r := source i
  obtain ⟨z,c,x,y⟩ := h
  refine ⟨?_,fourth_value b pivots_checked H r z (ends_only i) x y⟩
  intro x t
  obtain ⟨m,n,o⟩ := lifted_cuts a x t
  rw [row,pull,Polar.sample_scale,
    Axial.coefficient H (by decide) (plane_works b ready x t) (vanishes_twice b r z),
    ← plane_value a x t]
  exact compare_test b.toRegular (plane_ok a x t) m n o r 3 _ c

theorem checked_quad (b : Place s u a) (H : PivotGraph s u a)
    (r : Source) (z : flat r = true) (t : second r = true) : QuadValue H r := by
  intro y
  obtain ⟨m,n,o⟩ := line_cuts a y
  rw [row,pull,Polar.sample_scale,
    Axial.coefficient H (by decide) (line_works b ready y) (vanishes_twice b r z)]
  exact compare_test b.toRegular (line_ok a y) m n o r 2 r.quadratic t

theorem joined (b : Place s u a) (H : PivotGraph s u a) (i : Fin 21)
    (p : PlaneChecks (source i)) (q : QuadValue H (source i)) (c : CubicValue H (source i)) :
    Entry (extend H) i := by
  obtain ⟨u,v⟩ := checked_plane b H i p
  exact ⟨difference a (source i).index,vanishes_twice b _ p.1,differs b _,q,
    fun _ => c,u,fun _ => v⟩

end
end Ericksen.AppendixJ.ArcJet
