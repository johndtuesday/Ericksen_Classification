import Ericksen.CenteredCoverTensor

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

open Meridian

/-- The radial and angular log-coordinate columns have the same positive length. -/
def poleLogScale (r : ℝ) : Mat := !![r,0,0;0,r,0;0,0,1]

/-- Cartesian Jacobian of the posed log-cylinder coordinate map. -/
theorem pole_log_jacobian (g : Motion) (w : V) :
    jac (g.act ∘ tubeLogPosition) w=posedPolarFrame g (w 1)*poleLogScale (Real.exp (w 0)) := by
  rw [jac_comp _ _ _ (g.act_deriv _).differentiableAt (tube_log_position_smooth.differentiable (by simp) w),g.jac_act]
  have p (i : Fin 3):=(ContinuousLinearMap.proj i : V→L[ℝ]ℝ).hasFDerivAt (x:=w)
  have f:=F3.cylJac (fun z : V=>Real.exp (z 0)) (fun z=>z 1) (fun z=>z 2) w ((Real.hasDerivAt_exp _).comp_hasFDerivAt _ (p 0)) (p 1) (p 2)
  change jac tubeLogPosition w=_ at f
  rw [f,posedPolarFrame,Matrix.mul_assoc];congr 2
  ext i j;fin_cases i <;> fin_cases j <;> simp [poleLogScale,basisVector,Matrix.cons_val_two]

/-- The horizontal block of the covariant metric computed using the actual Cartesian derivative. -/
def poleHorizontalMetric (g : Motion) (M : Mat) (w : V) : Matrix (Fin 2) (Fin 2) ℝ :=
  let J:=jac (g.act ∘ tubeLogPosition) w
  fun i j=>(J.transpose*M*J) i.castSucc j.castSucc

/-- A constant orthonormal polar tensor pulls back to its horizontal block times exp(2l). -/
theorem pole_log_metric_block (g : Motion) (M : Mat) (w : V) :
    poleHorizontalMetric g (BlockStress.conjugate (posedPolarFrame g (w 1)) M) w=
      Real.exp (2*w 0) • (fun i j : Fin 2=>M i.castSucc j.castSucc : Matrix (Fin 2) (Fin 2) ℝ) := by
  let Q:=posedPolarFrame g (w 1);let R:=poleLogScale (Real.exp (w 0))
  have ort : Q.transpose*Q=1:=posed_polar_frame_orthogonal .. 
  have eq : (Q*R).transpose*(Q*M*Q.transpose)*(Q*R)=R.transpose*M*R:=by
    simp only [transpose_mul,Matrix.mul_assoc,←Matrix.mul_assoc Q.transpose Q,ort,one_mul]
  ext i j
  change ((jac (g.act ∘ tubeLogPosition) w).transpose*(Q*M*Q.transpose)*jac (g.act ∘ tubeLogPosition) w) i.castSucc j.castSucc=_
  rw [pole_log_jacobian,eq,
    two_mul,Real.exp_add]
  fin_cases i <;> fin_cases j <;> simp [R,poleLogScale,Matrix.mul_apply,Fin.sum_univ_three] <;> ring

/-- Full Cartesian tensor identity for the physically classified, recentered spiral limit. -/
theorem recentered_spiral_tensor {c : Chart} {u v : V} (m : AlignedCylinder c u v)
    (L : V→(Fin 3→V)) (an : AnalyticOnNhd ℝ L univ) (x : V) (base : placed c c.base.coords=0)
    (germ : L =ᶠ[𝓝 x] fun y=>spatialB c (tubeLogPosition y-tubeLogPosition x)) :
    let g:=poleCenteredPose m.h x;let A:=logShearBlock m.A m.M m.K m.E
    L=poleCoverTensor g (A*A.transpose) := by
  intro g A
  have act (y) : g.act y=m.h.act y+tubeLogPosition x:=by simp only [g,poleCenteredPose,Motion.act,add_assoc]
  have axis : Set.range (fun s=>g.act (cyl 0 0 s))={y : V | y 0=0 ∧ y 1=0}:=by
    simp only [act];exact recentered_spatial_centerline m L an x base germ
  let o:=targetSpiralLabel m.toMarkedCylinder m.o
  have atMark : g.act (F3.source o)=tubeLogPosition x:=by
    have row : m.h.act (F3.source o)=placed c c.base.coords:=by rw [←m.mark];exact m.row.self_of_nhds.symm
    rw [act,row,base,zero_add]
  exact pole_cover_tensor_global g _ axis (fun y=>spatialB c (y-tubeLogPosition x)) L an x o
    (mul_pos m.positive m.regular) atMark germ ((target_cylinder_strain_angle m.toMarkedCylinder).mono
      (fun p hp=>by dsimp only;rw [act,add_sub_cancel_right];exact hp))

/-- In the posed horizontal log coordinates the Euclidean metric and the reciprocal
strain metric have the same conformal factor. The Cartesian strain is unit-volume. -/
theorem pole_spiral_log_metrics {c : Chart} {u v : V} (m : AlignedCylinder c u v)
    (L : V→(Fin 3→V)) (an : AnalyticOnNhd ℝ L univ) (x : V) (base : placed c c.base.coords=0)
    (germ : L =ᶠ[𝓝 x] fun y=>spatialB c (tubeLogPosition y-tubeLogPosition x)) :
    let g:=poleCenteredPose m.h x;let A:=logShearBlock m.A m.M m.K m.E;let B:=A*A.transpose
    ∀ y w : V,tubeLogPosition y=g.act (tubeLogPosition w) →
      y 0=w 0 ∧ poleHorizontalMetric g 1 w=Real.exp (2*w 0) • 1 ∧
      Matrix.det (L y : Mat)=1 ∧ poleHorizontalMetric g (Inv.inv (α:=Mat) (L y)) w=
        Real.exp (2*w 0) • (fun i j : Fin 2=>B.adjugate i.castSucc j.castSucc : Matrix (Fin 2) (Fin 2) ℝ) := by
  intro g A B y w pt
  have act (z) : g.act z=m.h.act z+tubeLogPosition x:=by simp only [g,poleCenteredPose,Motion.act,add_assoc]
  have axis : Set.range (fun s=>g.act (cyl 0 0 s))={y : V | y 0=0 ∧ y 1=0}:=by simp only [act];exact recentered_spatial_centerline m L an x base germ
  obtain ⟨rad,frame⟩:=pole_cover_axes_at g axis (Real.exp_pos _) pt
  let Q:=posedPolarFrame g (w 1)
  have ort : Q.transpose*Q=1:=posed_polar_frame_orthogonal ..
  have eq : (L y : Mat)=BlockStress.conjugate Q B:=by rw [recentered_spiral_tensor m L an x base germ];exact congrArg (fun T=>BlockStress.conjugate T B) frame
  have da : A.det=1:=by
    change (logShearBlock m.A m.M m.K m.E).det=1
    simp [logShearBlock,det_fin_three];linear_combination m.volume
  have db : B.det=1:=by simp [B,det_mul,da]
  have det : Matrix.det (L y : Mat)=1:=by
    rw [eq,BlockStress.conjugate,det_mul,det_mul,det_transpose,db,mul_one,BlockStress.det_square Q ort]
  have id : BlockStress.conjugate Q 1=1:=by simp [BlockStress.conjugate,mul_eq_one_comm.mp ort]
  have ii : (fun i j : Fin 2=>(1:Mat) i.castSucc j.castSucc)=(1:Matrix (Fin 2) (Fin 2) ℝ):=by ext i j;fin_cases i <;> fin_cases j <;> rfl
  refine ⟨Real.exp_injective rad,?_,det,?_⟩
  · rw [←id,pole_log_metric_block,ii]
  · rw [Matrix.inv_def,det];simp only [Ring.inverse_one,one_smul]
    rw [eq,BlockStress.adjugate_conj _ _ ort];exact pole_log_metric_block ..

end
end Ericksen.Plane.Dilation
