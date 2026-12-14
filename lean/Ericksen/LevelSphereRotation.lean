import Ericksen.FixedRankOneAxis

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes

/-- A Euclidean rotation around the line through p with direction A. -/
def sphereRotation (p A : V) : Generator 0 := KillingData.generator (A,-crossProduct A p)

/-- The field of the centered rotation in Cartesian coordinates. -/
theorem sphere_rotation_field (p A y : V) : (sphereRotation p A).field y=crossProduct A (y-p) := by
  rw [sphereRotation,KillingData.generator_field];simp [KillingData.field,map_sub,sub_eq_add_neg]

/-- On a physical noncritical rank-one germ there is a fixed nonzero source
rotation about the dilation center with nonzero velocity throughout a
neighborhood. Both u and the angular gradient length are first integrals. -/
theorem rank_one_level_rotation {F : V → V} (p q x : V) (S : ℝ)
    (hr : 0<coneRadius p x) (hv : 0<coneSpeed (pullMetric F) p x) (reg : ContDiffAt ℝ 3 F x)
    (eu : ∀ᶠ z in 𝓝 x,fderiv ℝ F z (z-p)=F z-q)
    (po : ∀ᶠ z in 𝓝 x,materialSpherePoisson F p q S z)
    (transverse : along (sphereField (pullMetric F) p 1) (coneSpeed (pullMetric F) p) =ᶠ[𝓝 x] fun _=>0) :
    let T:=pullMetric F
    ∃ A : V,A≠0 ∧ (sphereRotation p A).field p=0 ∧ ∀ᶠ y in 𝓝 x,
      let Z:=(sphereRotation p A).field
      (∃ c : ℝ,c≠0 ∧ Z y=c • sphereField T p 1 y) ∧ Z y≠0 ∧
      along Z (coneReading T p) y=0 ∧ along Z (coneSpeed T p) y=0 := by
  intro T
  obtain ⟨j,_,A,one,axis⟩:=fixed_sphere_axis p q x S hr hv reg eu po transverse
  have nz : A≠0:=by intro h;rw [h] at one;norm_num at one
  refine ⟨A,nz,by rw [sphere_rotation_field,sub_self,map_zero],?_⟩
  have R:=cone_frame_regular T p x hr hv (cone_pull_metric_regular reg)
  filter_upwards [axis,transverse,reg.eventually (by norm_num),eventually_eventually_nhds.mpr eu,
    (cone_radial_regular p x hr).1.continuousAt.tendsto.eventually (eventually_gt_nhds hr),
    R.2.2.1.continuousAt.tendsto.eventually (eventually_gt_nhds hv)] with y h tv rg law ry vy
  let B:=coneFrame T p y;let r:=coneRadius p y;let c:=-(sphereAxisLine T p y j)⁻¹
  have nc : c≠0:=neg_ne_zero.mpr (inv_ne_zero h.1)
  obtain ⟨orth,pt,_⟩:=cone_frame_orthogonal T p y ry vy
  have sep : y-p=r • B 0:=by change y=p+r • B 0 at pt;rw [pt];abel
  have field : (sphereRotation p A).field y=c • sphereField T p 1 y:=by
    rw [sphere_rotation_field,sep,map_smul,←cross_anticomm (B 0) A]
    change r • (-crossProduct (coneUnit p y) A)=c • (r • B 2)
    rw [h.2.2];simp [c,smul_smul,mul_comm];rfl
  have bn : B 2≠0:=by
    intro z
    have t : dot (B 2) (B 2)=1:=by simpa using sphere_row_dot orth 2 2
    rw [z] at t;simp [dot] at t
  refine ⟨⟨c,nc,field⟩,?_,?_,?_⟩
  · rw [field];exact smul_ne_zero nc (smul_ne_zero ry.ne' bn)
  · change fderiv ℝ _ y ((sphereRotation p A).field y)=0
    rw [field,map_smul,show fderiv ℝ (coneReading T p) y (sphereField T p 1 y)=0 from (sphere_reading_rates p q y ry vy rg law).2,smul_zero]
  · change fderiv ℝ _ y ((sphereRotation p A).field y)=0
    rw [field,map_smul,show fderiv ℝ (coneSpeed T p) y (sphereField T p 1 y)=0 from tv,smul_zero]

/-- The original matched pure dilations at a twisting mark supply a fixed
source rotation on each nearby noncritical positive-radius material germ.
No factorization of the squared angular speed or choice of level coordinates is assumed. -/
theorem twisting_dilations_level_rotation {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {k : ℝ} (nk : k≠0) (D J : Generator k) (sd : D.spin=0) (sj : J.spin=0)
    (push : ∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x (D.field x)=J.field (placed f.chart x))
    (tw : ∃ i,principalTwist f.axes i f.point≠0) :
    ∃ p q,D.field p=0 ∧ J.field q=0 ∧
    ∀ᶠ x in 𝓝 f.chart.base.coords,let T:=pullMetric (placed f.chart)
      0<coneRadius p x → 0<coneSpeed T p x →
      ∃ A : V,A≠0 ∧ (sphereRotation p A).field p=0 ∧ ∀ᶠ y in 𝓝 x,
        let Z:=(sphereRotation p A).field
        (∃ c : ℝ,c≠0 ∧ Z y=c • sphereField T p 1 y) ∧ Z y≠0 ∧
        along Z (coneReading T p) y=0 ∧ along Z (coneSpeed T p) y=0 := by
  obtain ⟨p,q,S,U,dp,jq,_,laws⟩:=matched_pure_dilation_system_B f nk D J sd sj push
  obtain ⟨a,b,da,jb,tv⟩:=twisting_dilations_transverse_zero f pos inj nk D J sd sj push tw
  obtain ⟨p',q',d',j',eu⟩:=pure_dilation_euler_germ f nk D J sd sj push
  obtain ⟨_,_,ud,_⟩:=D.unique_center nk
  obtain ⟨_,_,uj,_⟩:=J.unique_center nk
  have ae:a=p:=(ud _ da).trans (ud _ dp).symm
  have pe:p'=p:=(ud _ d').trans (ud _ dp).symm
  have qe:q'=q:=(uj _ j').trans (uj _ jq).symm
  subst a;subst p';subst q'
  let F:=placed f.chart;let T:=pullMetric F
  have zero : ∀ᶠ y in 𝓝 f.chart.base.coords,0<coneRadius p y → 0<coneSpeed T p y →
      along (sphereField T p 1) (coneSpeed T p) y=0 := by
    filter_upwards [tv,rank_material_invariants f] with y ty me
    intro ry vy
    obtain ⟨o,pt,_⟩:=cone_frame_orthogonal T p y ry vy
    have w:=canonical_angular_readings T p y ry vy
    rw [sphere_speed_rates T p y ry vy (cone_pull_metric_regular me.1) 1]
    exact ty _ ry _ o pt (w.1 ▸ vy) w.2
  refine ⟨p,q,dp,jq,?_⟩
  filter_upwards [rank_material_invariants f,eventually_eventually_nhds.mpr eu,eventually_eventually_nhds.mpr laws,
    eventually_eventually_nhds.mpr zero] with x me law lap near
  dsimp only
  intro hr hv
  have R:=cone_frame_regular T p x hr hv (cone_pull_metric_regular me.1)
  apply rank_one_level_rotation p q x S hr hv me.1 law (lap.mono fun y h r pr E o pt=>(h r pr E o pt).1)
  filter_upwards [near,(cone_radial_regular p x hr).1.continuousAt.tendsto.eventually (eventually_gt_nhds hr),
    R.2.2.1.continuousAt.tendsto.eventually (eventually_gt_nhds hv)] with y t ry vy
  exact t ry vy

end
end Ericksen.Plane.Dilation
