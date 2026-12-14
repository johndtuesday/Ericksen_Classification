import Ericksen.LogShearChart
import Ericksen.PlacedMeridianScales

namespace Ericksen.Plane.Dilation
noncomputable section
open scoped ContDiff
open Set Filter Topology Local Cartesian Phase Frame Meridian Matrix

/-- Cartesian logarithmic cylinder. The offset fixes the origin of the target angle. -/
def spiralCylinder (a b s d : ℝ) (x : V) : V :=
  let t:=s*Real.log (Real.sqrt (x 0^2+x 1^2))+d
  ![a*(Real.cos t*x 0-Real.sin t*x 1),a*(Real.sin t*x 0+Real.cos t*x 1),b*x 2]

/-- Every point away from the axis has a positive-radius cylindrical representative. -/
theorem positive_cylinder_rep (x : V) (hx : 0<radiusSq x) :
    ∃ q : V,0<q 0 ∧ x=F3.source q := by
  obtain ⟨v,r,u,eq⟩:=off_axis_spherical_parameters x (by simpa [radiusSq,sq] using hx)
  have sq : 0<1-(v 2)^2:=by nlinarith only [mul_pos (sub_pos.mpr u.2) (show 0<1+v 2 by linarith only [u.1])]
  exact ⟨![v 0*Real.sqrt (1-(v 2)^2),v 1,v 0*v 2],mul_pos r (Real.sqrt_pos.mpr sq),eq⟩

/-- Analytic regularity of the single-valued Cartesian map on the entire complement of the axis. -/
theorem spiral_cylinder_analytic (a b s d : ℝ) (x : V) (hx : 0<radiusSq x) :
    AnalyticAt ℝ (spiralCylinder a b s d) x := by
  have pr (i : Fin 3):= (ContinuousLinearMap.proj i : V →L[ℝ] ℝ).analyticAt x
  have rad : AnalyticAt ℝ (fun y : V=>y 0^2+y 1^2) x:=((pr 0).pow 2).add ((pr 1).pow 2)
  have pos : 0<x 0^2+x 1^2:=by simpa [radiusSq,sq] using hx
  let R:=fun y : V=>Real.sqrt (y 0^2+y 1^2)
  have rt : AnalyticAt ℝ R x:=((rad.contDiffAt (n:=ω)).sqrt pos.ne').analyticAt
  have lg : AnalyticAt ℝ (Real.log ∘ R) x:=(analyticAt_log (show 0<R x from Real.sqrt_pos.mpr pos)).comp rt
  have ht : AnalyticAt ℝ (fun y : V=>s*Real.log (Real.sqrt (y 0^2+y 1^2))+d) x:=
    (analyticAt_const.mul lg).add analyticAt_const
  have co:=(Real.contDiff_cos (n:=ω)).contDiffAt.analyticAt.comp ht
  have si:=(Real.contDiff_sin (n:=ω)).contDiffAt.analyticAt.comp ht
  apply analyticAt_pi_iff.mpr;intro i;fin_cases i
  · exact analyticAt_const.mul ((co.mul (pr 0)).sub (si.mul (pr 1)))
  · exact analyticAt_const.mul ((si.mul (pr 0)).add (co.mul (pr 1)))
  · exact analyticAt_const.mul (pr 2)

/-- Positive-radius cylindrical formula for the Cartesian placement, including arbitrary offsets. -/
theorem spiral_cylinder_polar (a b s d r t z : ℝ) (hr : 0<r) :
    spiralCylinder a b s d (cyl r t z)=cyl (a*r) (t+s*Real.log r+d) (b*z) := by
  have rad : (cyl r t z 0)^2+(cyl r t z 1)^2=r^2:=by simpa [radiusSq,sq] using BlockStress.radius_cyl r t z
  unfold spiralCylinder;rw [rad,Real.sqrt_sq hr.le]
  rw [add_assoc t];ext i;fin_cases i <;> simp [cyl,Real.cos_add,Real.sin_add,Matrix.cons_val_two] <;> ring

/-- The Cartesian derivative in the moving frames is the physical logarithmic-shear block. -/
theorem spiral_cylinder_gradient (a b s d : ℝ) (q : V) (hr : 0<q 0) :
    jac (spiralCylinder a b s d) (F3.source q)=
      F3.rotation (q 1+s*Real.log (q 0)+d)*logShearBlock a 1 s b*(F3.rotation (q 1)).transpose := by
  have pos : 0<radiusSq (F3.source q):=(BlockStress.radius_cyl ..) ▸ sq_pos_of_pos hr
  apply (by simpa using (log_shear_cartesian_gradient (f:=spiralCylinder a b s d)
    (κ:=1) (σ:=s) (δ:=d) (h:=0) (a:=a) (b:=b) hr ((spiral_cylinder_analytic a b s d _ pos).differentiableAt)) :
    (spiralCylinder a b s d ∘ F3.source =ᶠ[𝓝 q] cylinderProfile a 1 s b d (fun _=>0)) → _)
  filter_upwards [(continuous_apply (0:Fin 3)).continuousAt.eventually (lt_mem_nhds hr)] with v hv
  simpa [Function.comp_apply,cylinderProfile,F3.source] using spiral_cylinder_polar a b s d (v 0) (v 1) (v 2) hv

/-- The offset of the reciprocal cylinder includes the angular drift from the radial rescaling.
Both compositions are the identity away from the axis. -/
theorem spiral_cylinder_reciprocal (a b s d : ℝ) (ha : 0<a) (hb : b≠0) (x : V) (hx : 0<radiusSq x) :
    let F:=spiralCylinder a b s d;let G:=spiralCylinder a⁻¹ b⁻¹ (-s) (s*Real.log a-d)
    G (F x)=x ∧ F (G x)=x := by
  obtain ⟨q,hr,rfl⟩:=positive_cylinder_rep x hx
  intro F G;dsimp only [F,G,F3.source]
  constructor
  · rw [spiral_cylinder_polar _ _ _ _ _ _ _ hr,spiral_cylinder_polar _ _ _ _ _ _ _ (mul_pos ha hr),
      Real.log_mul ha.ne' hr.ne']
    congr 1 <;> field_simp [ha.ne',hb] <;> ring
  · rw [spiral_cylinder_polar _ _ _ _ _ _ _ hr,spiral_cylinder_polar _ _ _ _ _ _ _ (mul_pos (inv_pos.mpr ha) hr),
      Real.log_mul (inv_ne_zero ha.ne') hr.ne',Real.log_inv]
    congr 1 <;> field_simp [ha.ne',hb] <;> ring

end
end Ericksen.Plane.Dilation
