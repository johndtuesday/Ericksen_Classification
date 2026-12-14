import Ericksen.PhysicalProperQuotients
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Frame Ericksen.Phase Ericksen.Plane Ericksen.Plane.CylinderModes Ericksen.Plane.Dilation Ericksen.Phase.KillingFlow
open scoped ContDiff
noncomputable section

/-- Recover a tangent displacement from the differential of its unit-sphere
representative and the measured change of log radius on the same orbit. -/
theorem sphere_foot_reconstruction (Y : Generator 1) (q x : V) (center : Y.field q=0)
    (away : x≠q) (v : V) :
    let t:=centeredLogRadius q x
    v-fderiv ℝ (centeredLogRadius q) x v • Y.field x =
      Real.exp t • linearPart (sphereRotation 0 Y.spin) t (fderiv ℝ (unitOrbitFoot Y q) x v) := by
  let P:=unitOrbitFoot Y q
  let R:=centeredLogRadius q
  let T:=fun p : V × ℝ=>properRay Y q p.1 p.2
  let c:=R x
  let b:=P x
  have eq : (fun y=>T (P y,R y)) =ᶠ[𝓝 x] id :=
    (eventually_ne_nhds away).mono fun y h=>(unit_orbit_foot_data Y q y center h).2.2
  have start : T (b,c)=x := (unit_orbit_foot_data Y q x center away).2.2
  have dT := (proper_ray_joint_smooth Y q).differentiable (by decide) (b,c)
  have dP := (unit_orbit_foot_smooth Y q x away).differentiableAt (by decide : (1 : WithTop ℕ∞)≤2)
  have dR := (centered_log_radius_jet q x away).1
  have d:=dT.hasFDerivAt.comp x (dP.hasFDerivAt.prodMk dR.hasFDerivAt)
  have recover:=DFunLike.congr_fun ((d.congr_of_eventuallyEq eq.symm).unique (hasFDerivAt_id x)) v
  have dt:=dT.hasFDerivAt.comp_hasDerivAt c ((hasDerivAt_const c b).prodMk (hasDerivAt_id c))
  have time : fderiv ℝ T (b,c) (0,1)=Y.field x :=
    dt.unique ((start ▸ (proper_ray_time Y q b center c).2) : HasDerivAt (properRay Y q b) (Y.field x) c)
  have dx:=dT.hasFDerivAt.comp b ((hasFDerivAt_id (𝕜:=ℝ) b).prodMk (hasFDerivAt_const (𝕜:=ℝ) c b))
  let u:=fderiv ℝ P x v
  let a:=fderiv ℝ R x v
  have space := DFunLike.congr_fun (dx.unique (proper_ray_position Y q c b)) u
  change fderiv ℝ T (b,c) (u,0)=Real.exp c • linearPart _ c u at space
  change fderiv ℝ T (b,c) (u,a)=v at recover
  rw [show (u,a)=(u,(0:ℝ))+a • ((0:V),1) by simp,map_add,map_smul,space,time] at recover
  exact sub_eq_of_eq_add recover.symm

/-- Cartesian energy of the orbit-foot differential. The scale is exactly
the squared radius, and the discarded displacement is along the generator. -/
theorem sphere_foot_energy (Y : Generator 1) (q x : V) (center : Y.field q=0) (away : x≠q) (v : V) :
    let u:=fderiv ℝ (unitOrbitFoot Y q) x v
    let a:=fderiv ℝ (centeredLogRadius q) x v
    dot (x-q) (x-q)*dot u u=dot (v-a • Y.field x) (v-a • Y.field x) := by
  dsimp only
  rw [sphere_foot_reconstruction Y q x center away v]
  change _=dotProduct (_ • _) (_ • _)
  rw [smul_dotProduct,dotProduct_smul]
  change _=Real.exp _*(Real.exp _*dot (linearPart _ _ _) (linearPart _ _ _))
  rw [dot_preserved]
  have hx : 0<dot (x-q) (x-q) :=lt_of_le_of_ne (Finset.sum_nonneg fun _ _=>mul_self_nonneg _)
    (fun h=>away (sub_eq_zero.mp (dotProduct_self_eq_zero.mp h.symm)))
  rw [centeredLogRadius,coneRadius,Real.exp_log (Real.sqrt_pos.mpr hx),←mul_assoc,←sq,Real.sq_sqrt hx.le]

end
end Ericksen.OneTwist
