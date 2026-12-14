import Ericksen.NormalLeafKinematics
namespace Ericksen.Repeated
open Filter Topology Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane
open scoped ContDiff
noncomputable section

/-- The tangential component of the derivative of normal acceleration
measures the intrinsic Hessian, including the coordinate connection term. -/
theorem lapse_acceleration_derivative {X N : V → V} {L : V → ℝ} {z : V}
    (sx : ContDiffAt ℝ 2 X z) (sn : ContDiffAt ℝ 2 N z) (sl : ContDiffAt ℝ 2 L z)
    (chart : normalChart X N L z) (i : Fin 3) {j : Fin 3} (hj : j≠0) :
    dot (pd i (pd 0 N) z) (pd j X z) =
      -pd i (pd j L) z - dot (pd 0 N z) (pd i (pd j X) z) := by
  have rates : (fun y=>dot (pd 0 N y) (pd j X y)) =ᶠ[𝓝 z] fun y=> -pd j L y := by
    filter_upwards [sx.eventually (by decide),sn.eventually (by decide),sl.eventually (by decide),
      eventually_eventually_nhds.mpr chart] with y x n l c
    exact normal_rate_reading x (n.differentiableAt (by decide)) (l.differentiableAt (by decide)) c j hj
  have e:=pd_congr rates i
  have dl := (normal_pd_regular (k:=1) sl j).differentiableAt (by decide)
  have neg : pd i (fun y=> -pd j L y) z = -pd i (pd j L) z := by unfold pd;rw [fderiv_neg];rfl
  rw [normal_pd_dot ((normal_pd_regular (k:=1) sn 0).differentiableAt (by decide))
    ((normal_pd_regular (k:=1) sx j).differentiableAt (by decide)),neg] at e
  linarith

/-- In a single Euclidean development the normal derivative of the covariant
second form is minus the intrinsic lapse Hessian plus the squared shape term. -/
theorem normal_second_variation {X N : V → V} {L : V → ℝ} {z : V}
    (sx : ContDiffAt ℝ 2 X z) (sn : ContDiffAt ℝ 2 N z) (sl : ContDiffAt ℝ 2 L z)
    (chart : normalChart X N L z) (i : Fin 3) {j : Fin 3} (hj : j≠0) :
    pd 0 (leafII X N i j) z =
      -pd i (pd j L) z - dot (pd 0 N z) (pd i (pd j X) z) + L z*dot (pd i N z) (pd j N z) := by
  have dn:=sn.differentiableAt (by decide)
  unfold leafII
  rw [normal_pd_dot ((normal_pd_regular (k:=1) sn i).differentiableAt (by decide))
    ((normal_pd_regular (k:=1) sx j).differentiableAt (by decide)),
    normal_pd_commute sn 0 i,lapse_acceleration_derivative sx sn sl chart i hj,
    normal_mixed_velocity sx dn (sl.differentiableAt (by decide)) chart j]
  change _+dotProduct _ (_+_) = _
  rw [dotProduct_add,dotProduct_smul,dotProduct_smul,
    show dotProduct (pd i N z) (N z)=0 from normal_derivative_tangent dn chart i,smul_zero,zero_add]
  rfl

end
end Ericksen.Repeated
