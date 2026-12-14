import Ericksen.RealizedPoleCoverGerm

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

open Meridian

/-- The spatial spiral in a realized chart uses a Cartesian origin at its mark.
After restoring the original physical origin, its whole centerline is the missing
line of the lifted cover. The germ hypothesis has exactly the recentered form
produced by the moving-mark compactness theorem. -/
theorem recentered_spatial_centerline {c : Chart} {u v : V} (m : AlignedCylinder c u v)
    (L : V→(Fin 3→V)) (an : AnalyticOnNhd ℝ L univ) (x : V) (base : placed c c.base.coords=0)
    (germ : L =ᶠ[𝓝 x] fun y=>spatialB c (tubeLogPosition y-tubeLogPosition x)) :
    Set.range (fun h=>m.h.act (cyl 0 0 h)+tubeLogPosition x)={y : V | y 0=0 ∧ y 1=0} := by
  let b:=tubeLogPosition x
  let p:=targetSpiralLabel m.toMarkedCylinder m.o
  let A:=logShearBlock m.A m.M m.K m.E
  let g : Motion:={m.h with offset:=m.h.offset+b}
  have act (y : V) : g.act y=m.h.act y+b:=by simp only [g,Motion.act,add_assoc]
  have pt : m.h.act (F3.source p)=0:=by rw [←base,←m.mark];exact m.row.self_of_nhds.symm
  have sym : (A*A.transpose) 1 0=(A*A.transpose) 0 1:=congrArg (fun B : Mat=>B 0 1) (show (A*A.transpose).transpose=A*A.transpose by simp)
  have form:=target_cylinder_strain_angle m.toMarkedCylinder
  have iden:=pole_cylinder_cleared_germ g (A*A.transpose) p x (mul_pos m.positive m.regular) (by rw [act,pt,zero_add])
    (fun y=>spatialB c (y-b)) L germ (by filter_upwards [form] with q h;rw [act,add_sub_cancel_right];exact h)
  exact (show Set.range (fun h=>m.h.act (cyl 0 0 h)+b)=Set.range (fun h=>g.act (cyl 0 0 h)) by simp only [act]).trans
    (pole_spiral_axis_range g (pole_spiral_axis_contained g _ sym (nonaffine_spiral_blocks m).2 L an x iden))

end
end Ericksen.Plane.Dilation
