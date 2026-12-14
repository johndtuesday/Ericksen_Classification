import AppendixJ.ArcsRapid

namespace Ericksen.AppendixJ.ArcJet
open MvPolynomial Jet Section Radix Collision
noncomputable section
set_option maxHeartbeats 28000000
set_option maxRecDepth 30000
set_option synthInstance.maxHeartbeats 280000
variable {s u : ℝ} {a : ℂ}

open Axial (PivotGraph Source pull extend)
theorem third_value (b : Place s u a) (p : PivotChecks) (H : PivotGraph s u a)
    (r : Source) (z : flat r = true) (ok : cubed r = true) (y : Axial.Y) :
    Polar.sample 3 y (row H r) = Axial.read a (Axial.monomial y) r.cubic := by
  obtain ⟨c,d,e⟩ := curve_cuts a y
  rw [row,pull,Polar.sample_scale,Axial.coefficient H (by decide) (curve_works b p y)
    (vanishes_twice b r z)]
  exact compare_test b.toRegular (curve_ok a y) c d e r 3 _ ok

theorem fourth_value (b : Place s u a) (p : PivotChecks) (H : PivotGraph s u a)
    (r : Source) (z : flat r = true) (ends : extreme r.axesValues = true)
    (okX : left r = true) (okT : right r = true) (x t : ℂ) (ht : x*t = 0) :
    Polar.sample 4 (collisionPlane a x t) (row H r) = Axial.read a (Axial.binary x t) r.axesValues := by
  have hz := vanishes_twice b r z
  obtain ⟨u,v⟩ := edge_values ends a x t
  rcases mul_eq_zero.mp ht with rfl | rfl
  · obtain ⟨c,d,e⟩ := t_cuts a t
    rw [row,pull,Polar.sample_scale,Axial.coefficient H (by decide) (t_works b p t) hz,← v]
    exact compare_test b.toRegular (t_ok a t) c d e r 4 _ okT
  · obtain ⟨c,d,e⟩ := x_cuts a x
    rw [row,pull,Polar.sample_scale,Axial.coefficient H (by decide) (x_works b p x) hz,← u]
    exact compare_test b.toRegular (x_ok a x) c d e r 4 _ okX



def Full (r : Source) :=
  flat r = true ∧ second r = true ∧ smallCube r = true ∧
    cubed r = true ∧ left r = true ∧ right r = true

theorem checked_entry (b : Place s u a) (p : PivotChecks) (H : PivotGraph s u a)
    (i : Fin 21) (h : Full (Axial.source i)) : Axial.Entry (extend H) i := by
  let r := Axial.source i
  obtain ⟨z,t,c,l,x,y⟩ := h
  have hi := vanishes_twice b r z
  refine ⟨difference a r.index,hi,differs b r.index,?_,fun _ => third_value b p H r z l,
    ?_,fun _ => fourth_value b p H r z (ends_only i) x y⟩
  · intro y
    obtain ⟨m,n,o⟩ := line_cuts a y
    rw [pull,Polar.sample_scale,Axial.coefficient H (by decide) (line_works b ready y) hi]
    exact compare_test b.toRegular (line_ok a y) m n o r 2 r.quadratic t
  · intro x t
    obtain ⟨m,n,o⟩ := lifted_cuts a x t
    rw [pull,Polar.sample_scale,Axial.coefficient H (by decide) (plane_works b ready x t) hi,
      ← plane_value a x t]
    exact compare_test b.toRegular (plane_ok a x t) m n o r 3 _ c

end
end Ericksen.AppendixJ.ArcJet
