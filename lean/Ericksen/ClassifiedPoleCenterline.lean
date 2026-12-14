import Ericksen.PoleMissingLine
import Ericksen.PhysicalPoleCoverLimit

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

open Meridian

/-- The marked local cylindrical formula is enough for both polynomial identities
on a neighborhood in the angular cover. The lift only needs to agree there with
the actual Cartesian tensor. -/
theorem pole_cylinder_cleared_germ (g : Motion) (M : Mat) (o x : V) (po : 0<o 0)
    (base : g.act (F3.source o)=tubeLogPosition x) (B : V→Mat) (L : V→(Fin 3→V))
    (ag : L =ᶠ[𝓝 x] fun y=>B (tubeLogPosition y))
    (rot : ∀ᶠ p in 𝓝 o,B (g.act (F3.source p))=BlockStress.conjugate (posedPolarFrame g (p 1)) M) :
    ∀ᶠ y in 𝓝 x,∀ i,let z:=g.undo (tubeLogPosition y)
      (z 0^2+z 1^2)*poleBlockEntry g (L y) i=poleBlockNumerator M (z 0) (z 1) i := by
  have atMark : ∀ᶠ y in 𝓝 (tubeLogPosition x),∀ i,let z:=g.undo y
      (z 0^2+z 1^2)*poleBlockEntry g (B y) i=poleBlockNumerator M (z 0) (z 1) i:=by
    have mp : map (g.act ∘ F3.source) (𝓝 o)=𝓝 (tubeLogPosition x):=by
      rw [←Filter.map_map,F3.source_map_nhds _ po,g.map_act,base]
    rw [←mp,Filter.eventually_map]
    filter_upwards [rot] with p hp i
    dsimp only [Function.comp_apply];rw [g.undo_act,hp]
    exact pole_block_polynomial g M _ _ i
  filter_upwards [(pole_log_position_analytic x).continuousAt.eventually atMark,ag] with y hy eq
  rw [eq];exact hy

/-- If a lifted analytic pole-distance limit agrees at a mark with the source
strain of a classified nonaffine spiral, its source centerline is exactly the
missing axis. No prior parallelism or periodicity is assumed. -/
theorem classified_source_centerline {c : Chart} {u v : V} (m : AlignedCylinder c u v)
    (L : V→(Fin 3→V)) (an : AnalyticOnNhd ℝ L univ) (x : V) (base : c.base.coords=tubeLogPosition x)
    (germ : L =ᶠ[𝓝 x] fun y=>pullMetric (placed c) (tubeLogPosition y)) :
    Set.range (fun h=>m.g.act (cyl 0 0 h))={y : V | y 0=0 ∧ y 1=0} := by
  let A:=logShearBlock m.A m.M m.K m.E
  have sym : (A.transpose*A) 1 0=(A.transpose*A) 0 1:=congrArg (fun B : Mat=>B 0 1) (show (A.transpose*A).transpose=A.transpose*A by simp)
  exact pole_spiral_axis_range _ (pole_spiral_axis_contained m.g _ sym (nonaffine_spiral_blocks m).1 L an x
    (pole_cylinder_cleared_germ m.g _ m.o x m.regular (m.mark.trans base) _ L germ (cylinder_strain_angle m.toMarkedCylinder)))

/-- Spatial-ruler version of the centerline identification, including the case
where the developed pole tube is read from reciprocal frames. -/
theorem classified_spatial_centerline {c : Chart} {u v : V} (m : AlignedCylinder c u v)
    (L : V→(Fin 3→V)) (an : AnalyticOnNhd ℝ L univ) (x : V) (base : placed c c.base.coords=tubeLogPosition x)
    (germ : L =ᶠ[𝓝 x] fun y=>spatialB c (tubeLogPosition y)) :
    Set.range (fun h=>m.h.act (cyl 0 0 h))={y : V | y 0=0 ∧ y 1=0} := by
  let A:=logShearBlock m.A m.M m.K m.E
  let p:=targetSpiralLabel m.toMarkedCylinder m.o
  have pt : m.h.act (F3.source p)=tubeLogPosition x:=by rw [←base,←m.mark];exact m.row.self_of_nhds.symm
  have sym : (A*A.transpose) 1 0=(A*A.transpose) 0 1:=congrArg (fun B : Mat=>B 0 1) (show (A*A.transpose).transpose=A*A.transpose by simp)
  exact pole_spiral_axis_range _ (pole_spiral_axis_contained m.h _ sym (nonaffine_spiral_blocks m).2 L an x
    (pole_cylinder_cleared_germ m.h _ p x (mul_pos m.positive m.regular) pt _ L germ (target_cylinder_strain_angle m.toMarkedCylinder)))

end
end Ericksen.Plane.Dilation
