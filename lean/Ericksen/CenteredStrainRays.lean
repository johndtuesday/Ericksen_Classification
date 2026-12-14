import Ericksen.SphericalAxisLine

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes

/-- On each material ray the centered Euler law makes the Cartesian strain
locally constant as a function of radial scale. The equalities hold on a
two-sided interval around scale one. -/
theorem centered_strain_ray_germ {F : V → V} (p q x : V) (reg : ContDiffAt ℝ 3 F x)
    (eu : ∀ᶠ z in 𝓝 x,fderiv ℝ F z (z-p)=F z-q) :
    let path:=fun t : ℝ=>p+t • (x-p)
    (fun t=>pullMetric F (path t)) =ᶠ[𝓝 1] fun _=>pullMetric F x := by
  intro path
  have p1 : path 1=x:=by simp [path]
  have dp (t) : HasDerivAt path (x-p) t:=by simpa [path] using ((hasDerivAt_id t).smul_const (x-p)).const_add p
  have tend : Tendsto path (𝓝 1) (𝓝 x):=p1 ▸ (dp 1).continuousAt.tendsto
  have field (i j : Fin 3) :
      (fun t=>pullMetric F (path t) i j) =ᶠ[𝓝 1] fun _=>pullMetric F x i j := by
    rw [←p1]
    apply stationary_longitude_germ
    filter_upwards [tend.eventually (reg.eventually (by norm_num)),tend.eventually (eventually_eventually_nhds.mpr eu),
      eventually_ne_nhds (by norm_num : (1:ℝ)≠0)] with t rg law nt
    have mt:=pullMetric_diff F (rg.of_le (by decide)) i j
    have dr:=congrArg (fun A : Mat=>A i j) (centered_gram_radial (rg.of_le (by decide)) law)
    change fderiv ℝ (fun y=>pullMetric F y i j) (path t) (path t-p)=0 at dr
    rw [show path t-p=t • (x-p) by simp [path],map_smul,smul_eq_mul] at dr
    have z:=(mul_eq_zero.mp dr).resolve_left nt
    have der:=mt.hasFDerivAt.comp_hasDerivAt t (dp t)
    rw [z] at der
    convert der.hasFDerivAt using 1;ext;simp
  have all:=eventually_all.mpr (fun i=>eventually_all.mpr (field i))
  filter_upwards [all] with t h
  exact funext fun i=>funext (h i)

/-- On a centered ray the reading, speed and first tangent row are fixed,
while the two unit-angular step fields scale with the radius. -/
theorem centered_sphere_ray_data {F : V → V} (p q x : V)
    (hr : 0<coneRadius p x) (hv : 0<coneSpeed (pullMetric F) p x) (reg : ContDiffAt ℝ 3 F x)
    (eu : ∀ᶠ z in 𝓝 x,fderiv ℝ F z (z-p)=F z-q) :
    let T:=pullMetric F;let path:=fun t : ℝ=>p+t • (x-p)
    ∀ᶠ t in 𝓝 1,coneUnit p (path t)=coneUnit p x ∧ coneReading T p (path t)=coneReading T p x ∧
      coneSpeed T p (path t)=coneSpeed T p x ∧ coneFrame T p (path t) 1=coneFrame T p x 1 ∧
      sphereField T p 0 (path t)=t • sphereField T p 0 x := by
  intro T path
  let r:=coneRadius p x;let B:=coneFrame T p x
  obtain ⟨ort,pt,_⟩:=cone_frame_orthogonal T p x hr hv
  have sep : x-p=r • B 0:=by change x=p+r • B 0 at pt;rw [pt];abel
  filter_upwards [centered_strain_ray_germ p q x reg eu,eventually_gt_nhds (by norm_num : (0:ℝ)<1)] with t met ht
  change T (path t)=T x at met
  have ray : path t=p+(t*r) • B 0:=by simp [path,sep,smul_smul]
  have polar:=cone_radius_ray p (mul_pos ht hr) B ort
  rw [←ray] at polar
  have e : coneUnit p (path t)=coneUnit p x:=polar.2
  have u : coneReading T p (path t)=coneReading T p x:=by simp only [coneReading,met,e]
  have w : coneGradient T p (path t)=coneGradient T p x:=by simp only [coneGradient,e,met,u]
  have n : coneFrame T p (path t) 1=B 1:=congrArg unitDirection w
  exact ⟨e,u,congrArg (fun z=>Real.sqrt (dot z z)) w,n,by change coneRadius p (path t) • coneFrame T p (path t) 1=t • (r • B 1);rw [polar.1,n,smul_smul]⟩

end
end Ericksen.Plane.Dilation
