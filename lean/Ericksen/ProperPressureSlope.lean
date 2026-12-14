import Ericksen.ScaledForceTransport

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix Compatibility CylinderModes KillingFlow

/-- For matched proper similarities and an actual balanced Gram pressure,
its derivative along the generator has one value on a full Cartesian
neighborhood. No period or extension of the pressure is assumed. -/
theorem proper_pressure_constant (D Y : Generator 1) (F : V → V) (x : V)
    (reg : ContDiffAt ℝ 2 F x) (match_ : ∀ᶠ y in 𝓝 x,fderiv ℝ F y (D.field y)=Y.field (F y))
    (P : V → ℝ) (balance : pressureBalances (pullMetric F) P x) :
    (fun y=>fderiv ℝ P y (D.field y)) =ᶠ[𝓝 x] fun _=>fderiv ℝ P x (D.field x) := by
  obtain ⟨p,dp,_,_⟩:=D.unique_center one_ne_zero
  obtain ⟨q,yq,_,_⟩:=Y.unique_center one_ne_zero
  let ray:=properRay D p
  let s:=sphereRotation 0 D.spin
  let diff:=fun t y=>P (ray y t)-P y
  have zero (y : V) : ray y 0=y:=(proper_ray_time D p y dp 0).1
  have near : Tendsto (fun z : V × ℝ=>ray z.1 z.2) (𝓝 (x,0)) (𝓝 x):=by
    simpa only [ray,zero x] using (proper_ray_joint_continuous D p).continuousAt (x:=(x,0)).tendsto
  have cov:=proper_force_covariance D Y p q dp yq F x reg
    ((reg.eventually (by norm_num)).and match_ |>.mono fun _ h=>⟨h.1.differentiableAt (by decide),h.2⟩)
  have flat : ∀ᶠ z : V × ℝ in 𝓝 (x,0),HasFDerivAt (diff z.2) (0:V →L[ℝ] ℝ) z.1:=by
    filter_upwards [near.eventually (pressure_reads_force balance),continuousAt_fst.tendsto.eventually (pressure_reads_force balance),cov] with z b a c
    have d:=((b.1.hasFDerivAt.comp z.1 (proper_ray_position D p z.2 z.1)).sub a.1.hasFDerivAt)
    apply d.congr_fderiv;ext v
    simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply,b.2,a.2,ContinuousLinearMap.zero_apply]
    apply sub_eq_zero.mpr
    change dotProduct _ (Real.exp z.2 • linearPart s z.2 v)=_
    rw [dotProduct_smul,←smul_dotProduct,c]
    exact dot_preserved s z.2 _ _
  obtain ⟨U,u,I,i,cover⟩:=mem_nhds_prod_iff.mp flat
  obtain ⟨r,hr,sub⟩:=Metric.mem_nhds_iff.mp u
  filter_upwards [Metric.ball_mem_nhds x hr,pressure_reads_force balance] with y hy py
  have equal : (fun t=>diff t y) =ᶠ[𝓝 0] fun t=>diff t x:=by
    filter_upwards [i] with t ht
    have d (z : V) (hz : z∈ball x r) : HasFDerivAt (diff t) 0 z:=@cover (z,t) ⟨sub hz,ht⟩
    exact isOpen_ball.is_const_of_fderiv_eq_zero (𝕜:=ℝ) (f:=diff t) (convex_ball _ _).isPreconnected
      (fun z hz=>(d z hz).differentiableAt.differentiableWithinAt) (fun {z} hz=>(d z hz).fderiv) hy (mem_ball_self hr)
  have time (z : V) (dz : DifferentiableAt ℝ P z) : HasDerivAt (fun t=>diff t z) (fderiv ℝ P z (D.field z)) 0:=by
    have dz' : DifferentiableAt ℝ P (ray z 0):=by rw [zero];exact dz
    simpa only [diff,Function.comp_def,ray,(proper_ray_time D p z dp 0).1] using (dz'.hasFDerivAt.comp_hasDerivAt 0 (proper_ray_time D p z dp 0).2).sub_const (P z)
  exact (time y py.1).unique ((time x (pressure_reads_force balance).self_of_nhds.1).congr_of_eventuallyEq equal)

/-- Centered matching into a pure target is enough for a constant pressure
contraction. This specialization also applies to maps with singular derivative. -/
theorem mixed_pressure_constant (G : V → V) (x p : V) (Y : Generator 1) (reg : ContDiffAt ℝ 2 G x)
    (law : ∀ᶠ y in 𝓝 x,fderiv ℝ G y (Y.field y)=G y-p) (P : V → ℝ) (bal : pressureBalances (pullMetric G) P x) :
    (fun y=>fderiv ℝ P y (Y.field y)) =ᶠ[𝓝 x] fun _=>fderiv ℝ P x (Y.field x) := by
  let D : Generator 1:=⟨-p,0,by intro u v;simp [dot]⟩
  have field (z : V) : D.field z=z-p:=by simp [D,Generator.field,sub_eq_add_neg]
  exact proper_pressure_constant Y D G x reg (law.mono fun z h=>h.trans (field _).symm) P bal

/-- The primitive has affine drift along the proper action on a single
product neighborhood; the statement allows a nonzero pressure slope. -/
theorem proper_pressure_drift (D Y : Generator 1) (p : V) (dp : D.field p=0) (F : V → V) (x : V)
    (reg : ContDiffAt ℝ 2 F x) (law : ∀ᶠ y in 𝓝 x,fderiv ℝ F y (D.field y)=Y.field (F y))
    (P : V → ℝ) (bal : pressureBalances (pullMetric F) P x) :
    ∀ᶠ z : V × ℝ in 𝓝 (x,0),P (properRay D p z.1 z.2)=P z.1+z.2*(fderiv ℝ P x (D.field x)) := by
  let k:=fderiv ℝ P x (D.field x)
  have at0 (z : V) : properRay D p z 0=z:=(proper_ray_time D p z dp 0).1
  have near : Tendsto (fun z : V × ℝ=>properRay D p z.1 z.2) (𝓝 (x,0)) (𝓝 x):=by
    simpa only [at0] using (proper_ray_joint_continuous D p).continuousAt (x:=(x,0)).tendsto
  obtain ⟨U,u,I,i,cover⟩:=mem_nhds_prod_iff.mp (near.eventually ((proper_pressure_constant D Y F x reg law P bal).and (pressure_reads_force bal)))
  obtain ⟨r,hr,sub⟩:=Metric.mem_nhds_iff.mp i
  filter_upwards [prod_mem_nhds u (ball_mem_nhds _ hr)] with z hz
  obtain ⟨y,t⟩:=z
  let a:=fun s=>P (properRay D p y s)-s*k
  have d (s : ℝ) (hs : s∈ball 0 r) : HasDerivAt a 0 s:=by
    obtain ⟨e,h⟩:=cover (show (y,s)∈U ×ˢ I from ⟨hz.1,sub hs⟩)
    have dd:=h.1.hasFDerivAt.comp_hasDerivAt s (proper_ray_time D p y dp s).2
    change fderiv ℝ P _ _=k at e
    rw [e] at dd
    simpa [a] using dd.sub ((hasDerivAt_id s).mul_const k)
  have eq:=isOpen_ball.is_const_of_deriv_eq_zero (f:=a) (convex_ball _ _).isPreconnected
    (fun z h=>(d z h).differentiableAt.differentiableWithinAt) (fun z h=>(d z h).deriv) hz.2 (mem_ball_self hr)
  change P (properRay D p y t)-t*k=P (properRay D p y 0)-0*k at eq
  simpa only [at0,zero_mul,sub_zero,sub_eq_iff_eq_add] using eq
end
end Ericksen.Plane.Dilation
