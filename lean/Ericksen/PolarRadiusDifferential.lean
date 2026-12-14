import Ericksen.PolarSpinSpeeds

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix Compatibility CylinderModes ScrewExterior AmbientGerm

/-- Squared centered radius of a Cartesian development. -/
def placedRadiusSq (F : V→V) (p x : V) : ℝ := dot (F x-p) (F x-p)

/-- This scalar is differentiable wherever the placement is differentiable. -/
theorem placed_radius_differentiable {F : V→V} (p : V) {x : V} (df : DifferentiableAt ℝ F x) :
    DifferentiableAt ℝ (placedRadiusSq F p) x := by
  change DifferentiableAt ℝ (fun y=>∑ i,(F y-p) i*(F y-p) i) x
  exact DifferentiableAt.sum fun i _=>(differentiableAt_pi.mp (df.sub_const p) i).mul (differentiableAt_pi.mp (df.sub_const p) i)

/-- The spherical radius differential uses the actual derivative of the chart.
Removing an arbitrary scalar stretch leaves a strain defect and the two spin terms. -/
theorem tangential_radius_identity {d} (f : BasedFrame d) (Y D : Generator 1) (q p w : V) (b : ℝ)
    (cy : Y.field q=0) (cd : D.field p=0) (tan : dot w (f.chart.base.coords-q)=0)
    (law : fderiv ℝ (placed f.chart) f.chart.base.coords (Y.field f.chart.base.coords)=D.field f.point) :
    let x:=f.chart.base.coords;let F:=placed f.chart;let v:=Y.field x
    let C:=pullMetric F x;let J:=fderiv ℝ F x
    fderiv ℝ (placedRadiusSq F p) x w=
      2*(dot w (C.mulVec v-b • v)+b*dot w (Y.rotation (x-q))-dot (J w) (D.rotation (f.point-p))) := by
  intro x F v C J
  have df : DifferentiableAt ℝ F x:=(f.chart.smooth.contDiffAt (f.chart.openSource.mem_nhds f.chart.hasBase)).differentiableAt (by decide)
  have h:=Tilt.dot_derivative (fun _=>w) (fun y=>F y-p) (fun y=>F y-p) (df.sub_const p) (df.sub_const p)
  change fderiv ℝ (placedRadiusSq F p) x w=dot (fderiv ℝ (fun y=>F y-p) x w) (f.point-p)+dot (f.point-p) (fderiv ℝ (fun y=>F y-p) x w) at h
  rw [(df.hasFDerivAt.sub_const p).fderiv] at h
  change _=dotProduct (J w) (f.point-p)+dotProduct (f.point-p) (J w) at h
  rw [dotProduct_comm (f.point-p)] at h
  have pair:=marked_strain_pairing f w v
  change dotProduct w (C.mulVec v)=dotProduct (J w) (J v) at pair
  have vel : J v=(f.point-p)+D.rotation (f.point-p):=law.trans (proper_centered_velocity _ _ _ cd)
  rw [vel,dotProduct_add] at pair
  change dotProduct w (x-q)=0 at tan
  have src : dotProduct w v=dotProduct w (Y.rotation (x-q)):=by
    rw [show v=(x-q)+Y.rotation (x-q) from proper_centered_velocity Y q x cy,dotProduct_add,tan,zero_add]
  rw [h];change _+_=2*(dotProduct w (_-_)+_*dotProduct _ _-dotProduct _ _)
  rw [dotProduct_sub w (C.mulVec v) (b • v),dotProduct_smul,smul_eq_mul,src]
  change dotProduct (J w) (f.point-p)+dotProduct (J w) (f.point-p)=_
  linarith

/-- A Euclidean-unit tangent converts the spectral strain and paired spin bounds
into a bound on the actual chart differential of the squared centered radius. -/
theorem tangential_radius_bound {d} (f : BasedFrame d) (Y D : Generator 1) (q p w : V) (b : ℝ)
    (cy : Y.field q=0) (cd : D.field p=0) (tan : dot w (f.chart.base.coords-q)=0) (unit : readingLength w=1)
    (law : fderiv ℝ (placed f.chart) f.chart.base.coords (Y.field f.chart.base.coords)=D.field f.point)
    {E A B k : ℝ} (strain : readingLength ((pullMetric (placed f.chart) f.chart.base.coords).mulVec
      (Y.field f.chart.base.coords)-b • Y.field f.chart.base.coords)≤E)
    (source : readingLength (Y.rotation (f.chart.base.coords-q))≤A)
    (target : readingLength (D.rotation (f.point-p))≤B)
    (image : ‖fderiv ℝ (placed f.chart) f.chart.base.coords w‖≤k) :
    |fderiv ℝ (placedRadiusSq (placed f.chart) p) f.chart.base.coords w|≤6*(E+|b| *A+k*B) := by
  have uw : ‖w‖≤1:=(sup_norm_le_readingLength w).trans_eq unit
  have pairing (u v : V) {l t : ℝ} (pu : ‖u‖≤l) (pv : readingLength v≤t) : |dot u v|≤3*l*t:=
    (material_abs_dot_bound u v).trans (mul_le_mul (mul_le_mul_of_nonneg_left pu (by norm_num))
      ((sup_norm_le_readingLength v).trans pv) (norm_nonneg _) (mul_nonneg (by norm_num) ((norm_nonneg _).trans pu)))
  have h:=tangential_radius_identity f Y D q p w b cy cd tan law
  rw [h,abs_mul,abs_of_pos (show (0:ℝ)<2 by norm_num)]
  have a:=pairing _ _ uw strain
  have m:=mul_le_mul_of_nonneg_left (pairing _ _ uw source) (abs_nonneg b)
  have n:=pairing _ _ image target
  rw [←abs_mul] at m
  apply (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add_right (abs_add_le _ _) _)) (by norm_num : (0:ℝ)≤2)).trans
  linarith

/-- The centered target squared radius differs from its speed ratio only by
the two squared angular velocities, with the material correction weighted by the ratio. -/
theorem shell_radius_speed_balance (c : MaterialCircleBand) (p : V) (center : c.spatial.field p=0)
    (U : Mat) (ort : U.transpose*U=1) (G : shellStrip→V) (z : shellStrip) :
    let R:=shellSpeedRatio c U 1 G z
    placedRadiusSq id p (G z)=R+R*readingLength (c.material.rotation (materialShellMark c.sourceCenter U 1 z-c.sourceCenter))^2-
      readingLength (c.spatial.rotation (G z-p))^2 := by
  intro R
  have bound:=(shell_speed_bounds c U ort zero_lt_one).choose_spec.2 z
  have nz : properSpeedSq c.material (materialShellMark c.sourceCenter U 1 z)≠0:=by
    change dotProduct _ _≠0;rw [←readingLength_sq];exact pow_ne_zero _ (zero_lt_one.trans_le bound.1).ne'
  have mul : R*properSpeedSq c.material (materialShellMark c.sourceCenter U 1 z)=properSpeedSq c.spatial (G z):=div_mul_cancel₀ _ nz
  rw [centered_speed_pythagoras _ _ _ c.source_zero,shell_centered_length _ _ ort zero_le_one,
    centered_speed_pythagoras _ _ _ center,readingLength_sq (G z-p)] at mul
  change dotProduct (G z-p) (G z-p)=_;linarith

end
end Ericksen.Plane.Dilation
