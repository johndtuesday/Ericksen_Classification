import Ericksen.MixedRadiusCurrent

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes KillingFlow

/-- The normalized proper-similarity orbit through x, around the given
center q. The rotation is the actual spin of the proper generator. -/
def properRay (Y : Generator 1) (q x : V) (t : ℝ) : V :=
  q+Real.exp t • linearPart (sphereRotation 0 Y.spin) t (x-q)

/-- The centered expression for the unit-rate velocity uses the original
spin even at a translated center. -/
theorem proper_centered_velocity (Y : Generator 1) (q z : V) (center : Y.field q=0) :
    Y.field z=(z-q)+Y.rotation (z-q) := by
  have e:q+Y.rotation q+Y.translation=0:=by simpa [Generator.field] using center
  rw [Generator.field,one_smul,map_sub,eq_neg_of_add_eq_zero_right e];abel

/-- These explicit logarithmic-spiral rays are genuine integral curves
through the supplied point for every real time parameter. -/
theorem proper_ray_time (Y : Generator 1) (q x : V) (center : Y.field q=0) (t : ℝ) :
    properRay Y q x 0=x ∧ HasDerivAt (properRay Y q x) (Y.field (properRay Y q x t)) t := by
  let s:=sphereRotation 0 Y.spin
  have rot (v : V) : s.rotation v=Y.rotation v:=by
    rw [s.rotation_eq_cross,Y.rotation_eq_cross]
    change crossProduct (KillingData.generator _).spin v=_
    rw [killingData_spin]
  refine ⟨by simp [properRay,rotation_zero],?_⟩
  have d:=(((Real.hasDerivAt_exp t).smul (rotate_time s t (x-q))).const_add q)
  apply d.congr_deriv
  rw [proper_centered_velocity Y q _ center]
  simp [properRay,s,rot,add_comm]

/-- A map carrying the proper generator to the centered Euler velocity
scales its entire centered output by exp(t) on the actual rotating ray.
This is a two-sided time germ and requires only local matching. -/
theorem mixed_radius_ray {G : V → V} (p q x : V) (Y : Generator 1) (center : Y.field q=0)
    (law : ∀ᶠ y in 𝓝 x,DifferentiableAt ℝ G y ∧ fderiv ℝ G y (Y.field y)=G y-p) :
    ∀ᶠ t in 𝓝 (0:ℝ),G (properRay Y q x t)-p=Real.exp t • (G x-p) ∧
      dot (G (properRay Y q x t)-p) (G (properRay Y q x t)-p)=Real.exp (2*t)*dot (G x-p) (G x-p) := by
  let X:=properRay Y q x
  have base : X 0=x:=(proper_ray_time Y q x center 0).1
  have near:=(proper_ray_time Y q x center 0).2.continuousAt.tendsto
  change Tendsto X _ (𝓝 (X 0)) at near;rw [base] at near
  let H:=fun t=>Real.exp (-t) • (G (X t)-p)
  have der : ∀ᶠ t in 𝓝 (0:ℝ),HasDerivAt H 0 t:=by
    filter_upwards [near.eventually law] with t ht
    have a:=(ht.1.hasFDerivAt.comp_hasDerivAt t (proper_ray_time Y q x center t).2).sub_const p
    rw [ht.2] at a
    have h:=(((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg).smul a)
    apply h.congr_deriv
    simp only [Function.comp_apply,mul_neg,mul_one,neg_smul,add_neg_cancel]
  have fixed (i : Fin 3) : (fun t=>H t i) =ᶠ[𝓝 0] fun _=>H 0 i:=by
    apply stationary_longitude_germ
    filter_upwards [der] with t dt
    have h:=(ContinuousLinearMap.proj (R:=ℝ) i : V →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t dt
    convert h.hasFDerivAt using 1;ext;simp
  filter_upwards [eventually_all.mpr fixed] with t ht
  have eq:=congrArg (fun v : V=>Real.exp t • v) (show H t=H 0 from funext ht)
  have vec : G (X t)-p=Real.exp t • (G x-p):=by simpa [H,base,smul_smul,←Real.exp_add] using eq
  refine ⟨vec,?_⟩
  change dotProduct (G (X t)-p) (G (X t)-p)=_
  rw [vec,smul_dotProduct,dotProduct_smul,show 2*t=t+t by ring,Real.exp_add];change Real.exp t*(Real.exp t*dotProduct (G x-p) (G x-p))=(Real.exp t*Real.exp t)*dotProduct (G x-p) (G x-p);ring

end
end Ericksen.Plane.Dilation
