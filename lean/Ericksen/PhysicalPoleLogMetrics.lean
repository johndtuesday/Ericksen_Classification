import Ericksen.PolePhysicalLogRuler
import Ericksen.SpiralCylinderMap

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

open Meridian

/-- The horizontal block in the original log coordinates accounts for the angular
orientation by changing only the sign of the spiral shear. -/
theorem pole_oriented_metric_block (g : Motion) (A M K E : ℝ) (sq : polePlanarSign g^2=1) :
    let H:=logShearBlock A M K E;let B:=H*H.transpose
    (fun i j : Fin 2=>(BlockStress.conjugate (poleOrientation g) B.adjugate) i.castSucc j.castSucc)=
      poleMetricBlock A M (polePlanarSign g*K) E := by
  intro H B
  have f (i j : Fin 2) : B.adjugate i.castSucc j.castSucc=poleMetricBlock A M K E i j:=
    congrFun (congrFun (pole_metric_block_eq A M K E) i) j
  have row (i j : Fin 2) : (BlockStress.conjugate (poleOrientation g) B.adjugate) i.castSucc j.castSucc=
      (![1,polePlanarSign g] : Fin 2→ℝ) i*B.adjugate i.castSucc j.castSucc*(![1,polePlanarSign g] : Fin 2→ℝ) j:=by
    fin_cases i <;> fin_cases j <;> simp [BlockStress.conjugate,poleOrientation,Matrix.mul_apply,Fin.sum_univ_three,Matrix.diagonal]
  ext i j;rw [row,f];fin_cases i <;> fin_cases j <;> simp [poleMetricBlock,mul_pow,sq] <;>
    first | ring1 | linear_combination E^2*A^2*sq

/-- On every sheet the limiting reciprocal metric and Euclidean metric, evaluated
on the coordinate derivatives of the original log-radius and longitude, have
one common conformal factor and a fixed positive matrix with distinct relative eigenvalues. -/
def PhysicalPoleMetrics (L : V→(Fin 3→V)) : Prop :=
  ∃ N : Matrix (Fin 2) (Fin 2) ℝ,N.transpose=N ∧
    (∀ w : Fin 2→ℝ,w≠0 → 0<dotProduct w (N.mulVec w)) ∧
    (∃ a b : ℝ,0<a ∧ a<b ∧ ∀ t : ℝ,(N-t • (1:Matrix (Fin 2) (Fin 2) ℝ)).det=0 ↔ t=a ∨ t=b) ∧
    ∀ x : V,Matrix.det (L x : Mat)=1 ∧ poleHorizontalMetric polePhysicalPose 1 x=Real.exp (2*x 0) • 1 ∧
      poleHorizontalMetric polePhysicalPose (Inv.inv (α:=Mat) (L x)) x=Real.exp (2*x 0) • N

/-- The final paired transverse metric conclusion of §I.5.5 in the physical
log coordinates, obtained from the actual classified local chart and analytic strain. -/
theorem classified_physical_pole_metrics {c : Chart} {u v : V} (m : AlignedCylinder c u v)
    (L : V→(Fin 3→V)) (an : AnalyticOnNhd ℝ L univ) (o : V) (base : placed c c.base.coords=0)
    (germ : L =ᶠ[𝓝 o] fun y=>spatialB c (tubeLogPosition y-tubeLogPosition o)) :
    PhysicalPoleMetrics L ∧ ∀ x : V,∀ k : ℤ,L ![x 0,x 1+(k:ℝ)*(2*Real.pi),x 2]=L x := by
  let g:=poleCenteredPose m.h o
  let A:=logShearBlock m.A m.M m.K m.E
  let B:=A*A.transpose
  have act (z) : g.act z=m.h.act z+tubeLogPosition o:=by simp only [g,poleCenteredPose,Motion.act,add_assoc]
  have axis : Set.range (fun s=>g.act (cyl 0 0 s))={y : V | y 0=0 ∧ y 1=0}:=by simp only [act];exact recentered_spatial_centerline m L an o base germ
  have globalEq : L=poleCoverTensor g B:=recentered_spiral_tensor m L an o base germ
  refine ⟨?_,fun x k=>by rw [globalEq];exact pole_cover_tensor_return g B x k⟩
  have sq:=pole_planar_sign_square g axis
  have nz : polePlanarSign g≠0:=by intro z;rw [z] at sq;norm_num at sq
  let K:=polePlanarSign g*m.K
  let N:=poleMetricBlock m.A m.M K m.E
  have anis : K≠0 ∨ m.M^2≠1:=m.nonaffine.imp (mul_ne_zero nz) id
  have sym : N.transpose=N:=by ext i j;fin_cases i <;> fin_cases j <;> rfl
  refine ⟨N,sym,pole_metric_positive _ _ _ _ m.positive m.volume,
    pole_metric_parameter_spectrum _ _ _ _ m.positive m.volume anis,?_⟩
  intro x
  let w:=g.undo (tubeLogPosition x)
  have rad : 0<radiusSq w:=by rw [show radiusSq w=_ from pole_axis_undo_radius g axis x];positivity
  obtain ⟨p,pp,eq⟩:=positive_cylinder_rep w rad
  let v : V:=![Real.log (p 0),p 1,p 2]
  have pt : tubeLogPosition x=g.act (tubeLogPosition v):=by
    rw [show tubeLogPosition v=F3.source p by simp [tubeLogPosition,v,F3.source,Real.exp_log pp],←eq];exact (g.act_undo _).symm
  have det:=(pole_spiral_log_metrics m L an o base germ x v pt).2.2.1
  have px:=pole_log_metric_block polePhysicalPose (1:Mat) x
  have ii : (fun i j : Fin 2=>(1:Mat) i.castSucc j.castSucc)=(1:Matrix (Fin 2) (Fin 2) ℝ):=by ext i j;fin_cases i <;> fin_cases j <;> rfl
  have un : BlockStress.conjugate (posedPolarFrame polePhysicalPose (x 1)) 1=1:=by
    simp [BlockStress.conjugate,mul_eq_one_comm.mp (posed_polar_frame_orthogonal polePhysicalPose (x 1))]
  refine ⟨det,by simpa only [un,ii] using px,?_⟩
  have orth : (poleCoverAxes g x).transpose*poleCoverAxes g x=1:=by
    rw [(pole_cover_axes_at g axis (Real.exp_pos _) pt).2];exact posed_polar_frame_orthogonal ..
  have inv : Inv.inv (α:=Mat) (L x)=poleCoverTensor g B.adjugate x:=by
    rw [Matrix.inv_def,det,Ring.inverse_one,one_smul,globalEq];exact BlockStress.adjugate_conj _ _ orth
  rw [inv,pole_physical_log_block g axis,pole_oriented_metric_block g m.A m.M m.K m.E sq]

end
end Ericksen.Plane.Dilation
