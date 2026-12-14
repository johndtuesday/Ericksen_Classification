import Ericksen.PuncturedCartesianTopology
import Ericksen.ProperPressureSlope

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes KillingFlow

/-- Joint C² regularity of the proper similarity flow in position and time. -/
theorem proper_ray_joint_smooth (Y : Generator 1) (q : V) :
    ContDiff ℝ 2 (fun z : V×ℝ=>properRay Y q z.1 z.2) := by
  let W:=sphereRotation 0 Y.spin
  have rot:=((smooth W 2).comp (contDiff_snd : ContDiff ℝ 2 (Prod.snd : V×ℝ→ℝ))).clm_apply
    ((contDiff_fst.sub (contDiff_const (c:=q))).prodMk (contDiff_const (c:=(0:ℝ))))
  exact contDiff_const.add ((Real.contDiff_exp.comp contDiff_snd).smul rot.fst)

/-- Centered log radius increases by the actual flow time on every
noncentral ray, for arbitrary spin and center. -/
theorem orbit_centered_time (Y : Generator 1) (q x : V) (t : ℝ) (nx : x≠q) :
    properRay Y q x t≠q ∧ centeredLogRadius q (properRay Y q x t)=t+centeredLogRadius q x := by
  have pos : 0<dot (x-q) (x-q):=lt_of_le_of_ne (Finset.sum_nonneg fun _ _=>mul_self_nonneg _)
    (fun h=>nx (sub_eq_zero.mp (dotProduct_self_eq_zero.mp h.symm)))
  have len : coneRadius q (properRay Y q x t)=Real.exp t*coneRadius q x:=by
    unfold coneRadius properRay;rw [add_sub_cancel_left]
    change Real.sqrt (dotProduct (Real.exp t • _) (Real.exp t • _))=_
    rw [smul_dotProduct,dotProduct_smul]
    change Real.sqrt (Real.exp t*(Real.exp t*dot (linearPart _ t (x-q)) (linearPart _ t (x-q))))=_
    rw [dot_preserved,←mul_assoc,←sq,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (Real.exp_pos _).le]
  have positive : 0<coneRadius q x:=Real.sqrt_pos.mpr pos
  constructor
  · intro eq;rw [eq] at len
    have zero : coneRadius q q=0:=by simp [coneRadius,dot]
    linarith [mul_pos (Real.exp_pos t) positive]
  · simp only [centeredLogRadius,len,Real.log_mul (Real.exp_ne_zero t) positive.ne',Real.log_exp]

/-- The unique time-zero representative obtained by flowing backwards
by the measured log radius, including the two axial directions. -/
def unitOrbitFoot (Y : Generator 1) (q x : V) := properRay Y q x (-centeredLogRadius q x)

/-- The orbit foot has log radius zero, is noncentral, and recovers the
original point after the forward measured time. -/
theorem unit_orbit_foot_data (Y : Generator 1) (q x : V) (cy : Y.field q=0) (nx : x≠q) :
    unitOrbitFoot Y q x≠q ∧ centeredLogRadius q (unitOrbitFoot Y q x)=0 ∧
    properRay Y q (unitOrbitFoot Y q x) (centeredLogRadius q x)=x := by
  obtain ⟨away,clock⟩:=orbit_centered_time Y q x (-centeredLogRadius q x) nx
  exact ⟨away,clock.trans (neg_add_cancel _),by rw [unitOrbitFoot,←proper_ray_add,add_neg_cancel,(proper_ray_time Y q x cy 0).1]⟩

/-- The unit representative is unchanged by any finite time shift. -/
theorem unit_orbit_foot_invariant (Y : Generator 1) (q x : V) (t : ℝ) (nx : x≠q) :
    unitOrbitFoot Y q (properRay Y q x t)=unitOrbitFoot Y q x := by
  unfold unitOrbitFoot;rw [(orbit_centered_time Y q x t nx).2,←proper_ray_add]
  rw [show -(t+centeredLogRadius q x)+t = -centeredLogRadius q x by ring]

/-- The Cartesian orbit foot is C² away from the center even over a pole
or longitude seam. -/
theorem unit_orbit_foot_smooth (Y : Generator 1) (q x : V) (nx : x≠q) :
    ContDiffAt ℝ 2 (unitOrbitFoot Y q) x := by
  let h:=fun z : V=>(z,-centeredLogRadius q z)
  have dh : ContDiffAt ℝ 2 h x:=contDiffAt_id.prodMk (centered_log_radius_smooth q x nx).neg
  exact (proper_ray_joint_smooth Y q).contDiffAt (x:=h x) |>.comp x dh

end
end Ericksen.Plane.Dilation
