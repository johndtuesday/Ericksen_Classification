import AppendixJ.ArcsComplete

namespace Ericksen.AppendixJ.ArcJet
open MvPolynomial Jet Section Radix Collision
noncomputable section
set_option maxHeartbeats 28000000
set_option maxRecDepth 30000
set_option synthInstance.maxHeartbeats 280000
variable {s u : ℝ} {a : ℂ}

open Axial (Source Entry PivotGraph pull extend)
def CubicValue (H : PivotGraph s u a) (r : Source) :=
  ∀ y, Polar.sample 3 y (row H r) = Axial.read a (Axial.monomial y) r.cubic

def OutsideCubic (r : Source) :=
  flat r = true ∧ second r = true ∧ smallCube r = true ∧ left r = true ∧ right r = true

theorem add_cubic (b : Place s u a) (p : PivotChecks) (H : PivotGraph s u a)
    (i : Fin 21) (h : OutsideCubic (Axial.source i))
    (thirdEq : CubicValue H (Axial.source i)) : Axial.Entry (extend H) i := by
  let r := Axial.source i
  obtain ⟨z,t,c,x,y⟩ := h
  have hi := vanishes_twice b r z
  refine ⟨difference a r.index,hi,differs b r.index,?_,fun _ => thirdEq,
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

theorem from_panels (b : Place s u a) (p : PivotChecks) (H : PivotGraph s u a)
    (i : Fin 21) (h : OutsideCubic (Axial.source i)) (extra : Panels (Axial.source i)) :
    Entry (extend H) i :=
  add_cubic b p H i h (pieces_value b p H _ h.1 (all_cubic i) extra)

end
end Ericksen.AppendixJ.ArcJet
