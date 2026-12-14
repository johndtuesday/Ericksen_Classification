import Ericksen.AxialScalarTransport

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes KillingFlow

/-- The normalized proper velocity follows its own centered axial rotation
under the orthogonal differential of that rotation at every real time. -/
theorem mixed_velocity_transport (Y : Generator 1) (q x : V) (cen : Y.field q=0) (t : ℝ) :
    let g:=sphereRotation q Y.spin
    Y.field (act g t x)=linearPart g t (Y.field x) := by
  intro g
  have fixed : g.field q=0:=by rw [sphere_rotation_field,sub_self,map_zero]
  have split (z : V) : Y.field z=(z-q)+g.field z:=by
    rw [proper_centered_velocity Y q z cen,sphere_rotation_field,Y.rotation_eq_cross]
  rw [split,split,map_add,velocity_transport]
  rw [rotation_about_center g q fixed t x];simp

/-- Every directional reading of half the squared-radius differential is
the Euclidean pairing with the actual material column B Y. -/
theorem mixed_column_reading {G : V → V} (Y : Generator 1) (x p v : V)
    (df : DifferentiableAt ℝ G x) (e : fderiv ℝ G x (Y.field x)=G x-p) :
    fderiv ℝ (fun y=>dot (G y-p) (G y-p)) x v=2*dotProduct ((pullMetric G x).mulVec (Y.field x)) v := by
  rw [differential_basis_sum];change (∑ i,partialD i _ x*v i)=_
  simp only [mixed_radius_gradient p x Y df e,dotProduct,Finset.mul_sum,mul_assoc]

/-- A vector is determined by its pairings with the rotated test directions. -/
theorem column_from_dual_transport (R : Mat) (u v : V)
    (h : ∀ w : V,dotProduct u (R.mulVec w)=dotProduct v w) : R.transpose.mulVec u=v := by
  ext i
  have z:=h (basisVector i)
  rw [dotProduct_mulVec,←mulVec_transpose] at z
  simpa [dotProduct,basisVector] using z

/-- In coordinates rotating with the source axis, the non-normalized
column B Y is fixed for every sufficiently small orbit time. -/
theorem mixed_column_transport {G : V → V} (Y : Generator 1) (x p q : V) (cen : Y.field q=0)
    (law : ∀ᶠ y in 𝓝 x,DifferentiableAt ℝ G y ∧ fderiv ℝ G y (Y.field y)=G y-p)
    (ax : ∀ᶠ y in 𝓝 x,fderiv ℝ (fun z=>dot (G z-p) (G z-p)) y ((sphereRotation q Y.spin).field y)=0) :
    let g:=sphereRotation q Y.spin
    ∀ᶠ t in 𝓝 (0:ℝ),let R:=rotationMatrix g t
      (R.transpose*pullMetric G (act g t x)*R).mulVec (Y.field x)=(pullMetric G x).mulVec (Y.field x) := by
  intro g
  let Q:=fun z=>dot (G z-p) (G z-p)
  have dq : ∀ᶠ y in 𝓝 x,DifferentiableAt ℝ Q y ∧ fderiv ℝ Q y (g.field y)=0 := by
    filter_upwards [law,ax] with y h a
    have dd:=h.1.sub_const p
    exact ⟨DifferentiableAt.sum fun i _=>(differentiableAt_pi.mp dd i).mul (differentiableAt_pi.mp dd i),a⟩
  have slice : Tendsto (fun t : ℝ=>(x,t)) (𝓝 0) (𝓝 (x,0)):=tendsto_const_nhds.prodMk_nhds continuousAt_id.tendsto
  have near : Tendsto (fun t=>act g t x) (𝓝 0) (𝓝 x):=by simpa only [act_zero] using (act_time g 0 x).continuousAt.tendsto
  filter_upwards [slice.eventually (axial_covector_joint g Q x dq),near.eventually law] with t cov move
  let R:=rotationMatrix g t;let b:=(pullMetric G (act g t x)).mulVec (Y.field (act g t x))
  have pr (v : V) : dotProduct b (R.mulVec v)=dotProduct ((pullMetric G x).mulVec (Y.field x)) v := by
    have a:=mixed_column_reading (G:=G) Y (act g t x) p (linearPart g t v) move.1 move.2
    have e:=mixed_column_reading (G:=G) Y x p v law.self_of_nhds.1 law.self_of_nhds.2
    change dotProduct b ((rotationMatrix g t).mulVec v)=_
    rw [matrix_action]
    exact mul_left_cancel₀ (by norm_num : (2:ℝ)≠0) (a.symm.trans ((cov v).trans e))
  have rv : R.mulVec (Y.field x)=Y.field (act g t x):=(matrix_action g t (Y.field x)).trans (mixed_velocity_transport Y q x cen t).symm
  change (R.transpose*pullMetric G (act g t x)*R).mulVec (Y.field x)=_
  simp only [←mulVec_mulVec,rv]
  exact column_from_dual_transport R b _ pr

end
end Ericksen.Plane.Dilation
