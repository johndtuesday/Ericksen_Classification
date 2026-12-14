import Ericksen.PhysicalMixedRadius
import Ericksen.KillingPressure

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes KillingFlow

/-- At fixed time the derivative of the proper flow is its positive scale
times the rotation, independently of the initial position and center. -/
theorem proper_ray_position (Y : Generator 1) (p : V) (t : ℝ) (x : V) :
    HasFDerivAt (fun z=>properRay Y p z t) (Real.exp t • linearPart (sphereRotation 0 Y.spin) t) x := by
  let R:=linearPart (sphereRotation 0 Y.spin) t
  have a : HasFDerivAt (fun y : V=>y-p) (ContinuousLinearMap.id ℝ V) x:=(hasFDerivAt_id x).sub_const p
  simpa [properRay,R,Function.comp_def] using (((R.hasFDerivAt.comp x a).const_smul (Real.exp t)).const_add p)

/-- Continuity of the proper action jointly in initial point and time. -/
theorem proper_ray_joint_continuous (Y : Generator 1) (p : V) :
    Continuous (fun z : V × ℝ=>properRay Y p z.1 z.2) := by
  let s:=sphereRotation 0 Y.spin
  have ev:=(smooth s 1).continuous.comp (continuous_snd : Continuous (Prod.snd : V × ℝ → ℝ))
  have w : Continuous (fun z : V × ℝ=>(z.1-p,(0:ℝ))) := (continuous_fst.sub continuous_const).prodMk continuous_const
  exact continuous_const.add ((Real.continuous_exp.comp continuous_snd).smul ((ev.clm_apply w).fst))

/-- Removing the common exponential growth turns a trajectory of a
proper similarity into a trajectory of its skew generator. -/
theorem corotating_trajectory (Y : Generator 1) (p : V) (hp : Y.field p=0) {a : ℝ → V} {t : ℝ}
    (d : HasDerivAt a (Y.field (a t)) t) :
    let s:=sphereRotation 0 Y.spin;let H:=fun r=>Real.exp (-r) • (a r-p)
    HasDerivAt H (s.field (H t)) t := by
  dsimp only
  have h:=(((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg).smul (d.sub_const p))
  apply h.congr_deriv
  rw [proper_centered_velocity Y p _ hp,sphere_rotation_field,sub_zero,map_smul,Y.rotation_eq_cross]
  simp only [Function.comp_apply,smul_add,mul_neg,mul_one,neg_smul];abel

/-- Uniqueness on an open connected time interval for a centered proper
similarity, without requiring either trajectory to stay off its center. -/
theorem proper_trajectory_unique (Y : Generator 1) (p : V) (hp : Y.field p=0)
    {I : Set ℝ} (op : IsOpen I) (conn : IsPreconnected I) (h0 : (0:ℝ)∈I)
    {a b : ℝ → V} (da : ∀ t∈I,HasDerivAt a (Y.field (a t)) t)
    (db : ∀ t∈I,HasDerivAt b (Y.field (b t)) t) (init : a 0=b 0) : I.EqOn a b := by
  have eq:=flow_unique (sphereRotation 0 Y.spin) op conn
    (fun t h=>corotating_trajectory Y p hp (da t h)) (fun t h=>corotating_trajectory Y p hp (db t h)) h0
    (show Real.exp (-0) • (a 0-p)=Real.exp (-0) • (b 0-p) by rw [init])
  intro t ht
  exact sub_left_inj.mp (smul_right_injective _ (Real.exp_ne_zero (-t)) (eq ht))

/-- Infinitesimal matching of any two normalized proper similarities
gives finite matching on one product neighborhood in position and time. -/
theorem proper_flow_match (D Y : Generator 1) (p q : V) (dp : D.field p=0) (yq : Y.field q=0)
    (F : V → V) (x : V) (law : ∀ᶠ y in 𝓝 x,DifferentiableAt ℝ F y ∧ fderiv ℝ F y (D.field y)=Y.field (F y)) :
    ∀ᶠ z : V × ℝ in 𝓝 (x,0),F (properRay D p z.1 z.2)=properRay Y q (F z.1) z.2 := by
  have near : Tendsto (fun z : V × ℝ=>properRay D p z.1 z.2) (𝓝 (x,0)) (𝓝 x):=by
    simpa only [(proper_ray_time D p x dp 0).1] using (proper_ray_joint_continuous D p).continuousAt (x:=(x,0)).tendsto
  obtain ⟨U,u,I,i,cover⟩:=mem_nhds_prod_iff.mp (near.eventually law)
  obtain ⟨r,hr,sub⟩:=Metric.mem_nhds_iff.mp i
  filter_upwards [prod_mem_nhds u (Metric.ball_mem_nhds _ hr)] with z h
  obtain ⟨y,t⟩:=z
  apply proper_trajectory_unique Y q yq Metric.isOpen_ball (convex_ball _ _).isPreconnected (Metric.mem_ball_self hr)
    (a:=fun s=>F (properRay D p y s)) (b:=properRay Y q (F y)) _ _ _ h.2
  · intro s hs
    obtain ⟨df,match_⟩:=cover (show (y,s)∈U ×ˢ I from ⟨h.1,sub hs⟩)
    exact match_ ▸ df.hasFDerivAt.comp_hasDerivAt s (proper_ray_time D p y dp s).2
  · exact fun s _=>(proper_ray_time Y q (F y) yq s).2
  · dsimp only;rw [(proper_ray_time D p y dp 0).1,(proper_ray_time Y q (F y) yq 0).1]

end
end Ericksen.Plane.Dilation
