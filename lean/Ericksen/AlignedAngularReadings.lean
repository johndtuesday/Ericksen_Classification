import Ericksen.GradientAlignedShape

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes

/-- Parallel-frame expressions for the two inverse flux components and the
two components of the metric work in (A). These follow from the volume and
trace data throughout the regular part, with both signs of M allowed. -/
theorem regular_angular_readings (G : Mat) (L K : ℝ) (sym : G.transpose=G) (vol : G.det=1)
    (tr : G.trace=L) (inv : G.adjugate.trace=K) (nu : G 0 0≠0) (ns : gradientSquare G≠0) :
    let u:=G 0 0
    let s:=gradientSquare G
    let w:=angularCovector G
    let x:=w 0
    let y:=w 1
    let D:=transverseShape L K u s
    let A:=longitudinalShape L K u s
    let M:=signedAngularShear G
    G.adjugate 0 0=1/u+s*D/4 ∧
    G.adjugate 0 1= -(u/2)*(D*x+M*y) ∧ G.adjugate 0 2= -(u/2)*(D*y-M*x) ∧
    angularMetricWork G 0=(u/2)*(A*x-M*y) ∧ angularMetricWork G 1=(u/2)*(A*y+M*x) ∧
    weightedShape G 1 0=u*((A-D)*x*y+M*(x^2-y^2))/s ∧
    weightedShape G 1 1=u*(A*y^2+2*M*x*y+D*x^2)/s := by
  intro u s w x y D A M
  have rot:=regular_parallel_shape G L K sym vol tr inv nu ns
  let H:=angularShape G
  have e : H 1 0=H 0 1 := by
    have h:=congrArg (fun m : Mat=>m 1 2) sym
    change G 2 1=G 1 2 at h
    simp [H,angularShape,h,mul_comm]
  have h00 : H 0 0=(A*x^2-2*M*x*y+D*y^2)/s:=rot.2.1
  have h01 : H 0 1=((A-D)*x*y+M*(x^2-y^2))/s:=rot.2.2.1
  have h11 : H 1 1=(A*y^2+2*M*x*y+D*x^2)/s:=rot.2.2.2
  have ss : x^2+y^2=s:=by simp [x,y,w,s,gradientSquare,Fin.sum_univ_two]
  have nxy : x^2+y^2≠0 := by rw [ss];exact ns
  have row:=radial_adjugate_readings G sym vol nu
  have wt:=transverse_shape_reading G sym vol nu ns
  rw [tr,inv] at wt
  refine ⟨row.1.trans (by rw [wt]),?_,?_,?_,?_,?_,?_⟩
  · rw [show G.adjugate 0 1=_ from row.2 0];change -(u/2)*(H 1 1*x-H 0 1*y)=_
    rw [h11,h01,←ss];field_simp [nxy];ring
  · rw [show G.adjugate 0 2=_ from row.2 1];change -(u/2)*(H 0 0*y-H 0 1*x)=_
    rw [h00,h01,←ss];field_simp [nxy];ring
  · change u/2*(∑ j : Fin 2,H 0 j*w j)=_
    rw [Fin.sum_univ_two,h00,h01];change _*( _*x+_*y)=_
    rw [←ss];field_simp [nxy];ring
  · change u/2*(∑ j : Fin 2,H 1 j*w j)=_
    rw [Fin.sum_univ_two,e,h01,h11];change _*( _*x+_*y)=_
    rw [←ss];field_simp [nxy];ring
  · change u*H 1 0=_;rw [e,h01];ring
  · change u*H 1 1=_;rw [h11];ring

/-- Entrywise differentiability of the great-circle Gram in its moving parallel frame. -/
theorem parallel_curve_differentiable (T : V → Mat) (p : V) (r : ℝ) (E : Mat) (a : Fin 2)
    (reg : ∀ i j,DifferentiableAt ℝ (fun z=>T z i j) (p+r • E 0)) (i j : Fin 3) :
    DifferentiableAt ℝ (fun t=>circleGram T p r E a t i j) 0 := by
  have rows (i : Fin 3) : DifferentiableAt ℝ (fun t=>circleRuler E a t i) 0 := by
    refine Fin.cases ?_ (fun b=>?_) i
    · exact (((Real.hasDerivAt_cos 0).smul_const (E 0)).add ((Real.hasDerivAt_sin 0).smul_const (E a.succ))).differentiableAt
    · exact (circle_parallel_velocity E a.succ b.succ).differentiableAt
  simp only [circleGram,conjugate_reading]
  exact (curve_tensor_derivative (T:=T) (by simpa [coneCircle] using reg)
    (cone_circle_velocity p r E a.succ) (rows i).hasDerivAt (rows j).hasDerivAt).differentiableAt

end
end Ericksen.Plane.Dilation
