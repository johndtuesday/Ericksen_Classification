import Ericksen.AxialOrbitGram
import Ericksen.RayCylinderDevelopment

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Matrix Local Phase Frame Cartesian OrbitPair

/-- Pure rotations with the local axial and speed identities give a
regular marked logarithmic cylinder. The angular contaminant and additive
speed offset both vanish, and the signed speed coefficient is positive. -/
theorem cylinder_of_axial_speed (c : Chart) (inc : incompressible c) {L S : ℝ}
    (spec : fixedReadings c L S) (s t : Generator 0) (spin : s.spin≠0)
    (ps : dot s.spin s.translation=0) (pt : dot t.spin t.translation=0)
    (off : s.field c.base.coords≠0) (a b C : ℝ) (nb : b≠0)
    (push : ∀ᶠ x in 𝓝 c.base.coords,fderiv ℝ (placed c) x (s.field x)=t.field (placed c x))
    (ax : ∀ᶠ x in 𝓝 c.base.coords,fderiv ℝ (placed c) x s.spin=a • t.field (placed c x)+b • t.spin)
    (speed : ∀ᶠ x in 𝓝 c.base.coords,speedSq s x-b*speedSq t (placed c x)=C) :
    a=0 ∧ C=0 ∧ 0<b ∧ Nonempty (MarkedCylinder c) := by
  obtain ⟨p,n,R,pn,pR,mark,axis,angle⟩:=pure_rotation_pose s c.base.coords spin ps off
  let c':=p.chart c (ray 0 R) mark
  have ci : incompressible c':=p.chart_incompressible inc
  obtain ⟨h,k,v,gp,zp,kv,orth,sq⟩:=normalized_axial_orbits c s t n R a b C p pn nb mark axis angle pt push ax speed
  let A₀:=-C/(b*n^2)
  let B₀:=b⁻¹
  let e:=a^2*A₀+dotProduct v v
  have block:=pure_ray_gram c' (R:=R) rfl h k v gp zp kv orth sq
  obtain ⟨u,raylaw⟩:=physical_ray_tensor c' ci L S (p.chart_readings spec) h k pR rfl gp zp A₀ B₀
    (a*A₀) (a*B₀) e (a^2*B₀) block
  have atR:=block.self_of_nhds
  change R^2*pullMetric (placed c') (ray 0 R) 1 1=A₀+B₀*R^2 ∧
    R*pullMetric (placed c') (ray 0 R) 2 1=a*A₀+a*B₀*R^2 ∧ _ at atR
  rw [raylaw.self_of_nhds] at atR
  have a0 : A₀=0 := by have v : R^2*B₀=A₀+B₀*R^2 := atR.1; linarith
  have clear : C=0 := by
    have z:= (div_eq_zero_iff.mp a0).resolve_right (mul_ne_zero nb (pow_ne_zero _ pn.ne'))
    exact neg_eq_zero.mp z
  have av : 0=a*B₀*R^2 := by
    have val : R*0=a*A₀+a*B₀*R^2 := atR.2.1
    simpa [a0] using val
  have az:= (mul_eq_zero.mp ((mul_eq_zero.mp av.symm).resolve_right (pow_ne_zero _ pR.ne'))).resolve_right (inv_ne_zero nb)
  obtain ⟨_,_,mem,_,det⟩:=ci.1
  have read:=physical_cylinder_block (F:=placed c') (x:=ray 0 R)
    ((c'.smooth.contDiffAt (c'.openSource.mem_nhds c'.hasBase)).differentiableAt (by simp))
    (det _ mem) _ _ _ _ raylaw.self_of_nhds
  obtain ⟨A,M,K,E,t',pA,volume,row⟩:=log_development_of_ray c' ci pR rfl h k gp zp raylaw
  let g : Motion:=⟨p.Q,p.unit,p.shift⟩
  refine ⟨az,clear,inv_pos.mp read.1,⟨⟨A,M,K,E,1,pA,one_pos,volume,g,t',ray 0 R,pR,?_,?_⟩⟩⟩
  · change p.act (cyl R 0 0)=_; simpa [cyl,ray] using mark
  · simpa only [div_one] using row

/-- At an actual measured state two independent zero-rate kernel vectors
yield the marked F5 germ and the two exact physical orbit identities. -/
theorem cylinder_of_second_kernel {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (s t : Generator 0) (ns : s.spin≠0) (nt : t.spin≠0)
    (ps : dot s.spin s.translation=0) (pt : dot t.spin t.translation=0) (off : s.field f.chart.base.coords≠0)
    (push : ∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x (s.field x)=t.field (placed f.chart x))
    (slope : forceSlope (placed f.chart) s f.chart.base.coords≠0 ∨ forceSlope (inverseCoord f.chart) t f.point≠0)
    (pair : ∃ v w : V,v≠0 ∧ (∀ a : ℝ,w≠a • v) ∧
      motionColumns d f.state (Fin.snoc v 0)=0 ∧ motionColumns d f.state (Fin.snoc w 0)=0) :
    Nonempty (MarkedCylinder f.chart) ∧ ∃ b : ℝ,0<b ∧ ∀ᶠ x in 𝓝 f.chart.base.coords,
      fderiv ℝ (placed f.chart) x s.spin=b • t.spin ∧ speedSq s x=b*speedSq t (placed f.chart x) := by
  obtain ⟨a,b,nb,eq⟩:=second_kernel_dependent_speeds f pos inj s t ns nt ps push slope pair
  obtain ⟨zero,offset,pb,m⟩:=cylinder_of_axial_speed f.chart f.inc (based_material_readings f) s t ns ps pt off a b _ nb
    push (eq.mono fun _ z=>z.1) (eq.mono fun _ z=>z.2)
  refine ⟨m,b,pb,eq.mono fun x z=>⟨by simpa [zero] using z.1,sub_eq_zero.mp (z.2.trans offset)⟩⟩

end
end Ericksen.Plane
