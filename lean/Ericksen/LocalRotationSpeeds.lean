import Ericksen.AxialKillingDirection
import Ericksen.AngularSpeed

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Metric Local Phase Frame Cartesian Matrix OrbitPair

/-- Signed volume and the two orbit derivatives determine the differential
of the two squared physical speeds. The angular component of the axial
image disappears from the oriented triple product. -/
theorem axial_speed_differentials (F : V → V) (x : V) (reg : DifferentiableAt ℝ F x)
    (vol : (jac F x).det=1) (s t : Generator 0) (a b : ℝ)
    (push : fderiv ℝ F x (s.field x)=t.field (F x))
    (axial : fderiv ℝ F x s.spin=a • t.field (F x)+b • t.spin) (v : V) :
    fderiv ℝ (speedSq s) x v=b*fderiv ℝ (speedSq t ∘ F) x v := by
  have smooth (p : Generator 0) (y : V) : DifferentiableAt ℝ (speedSq p) y := by
    unfold speedSq dot Generator.field; fun_prop
  have tri := triple_volume (jac F x) (s.field x) s.spin v
  simp only [mat_action,vol,one_mul,push,axial] at tri
  let T := t.field (F x)
  let W := fderiv ℝ F x v
  change dotProduct T (crossProduct (a • T+b • t.spin) W)=dotProduct (s.field x) (crossProduct s.spin v) at tri
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,dotProduct_add,dotProduct_smul,
    dot_self_cross,smul_zero,zero_add,smul_eq_mul] at tri
  rw [fderiv_comp x (smooth _ _) reg,ContinuousLinearMap.comp_apply,squared_speed_differential,
    squared_speed_differential,s.rotation_eq_cross,t.rotation_eq_cross]
  change 2*dotProduct (s.field x) (crossProduct s.spin v)=b*(2*dotProduct T (crossProduct t.spin W))
  linear_combination -2*tri

/-- The squared source speed minus b times the squared target speed is
constant on an actual neighborhood of the material mark. -/
theorem axial_speed_germ (c : Chart) (iso : isochoric c) (s t : Generator 0) (a b : ℝ)
    (push : ∀ᶠ x in 𝓝 c.base.coords,fderiv ℝ (placed c) x (s.field x)=t.field (placed c x))
    (axial : ∀ᶠ x in 𝓝 c.base.coords,fderiv ℝ (placed c) x s.spin=a • t.field (placed c x)+b • t.spin) :
    ∀ᶠ x in 𝓝 c.base.coords,speedSq s x-b*speedSq t (placed c x)=
      speedSq s c.base.coords-b*speedSq t (placed c c.base.coords) := by
  let U := fun x => speedSq s x-b*speedSq t (placed c x)
  obtain ⟨N,op,base,sub,vol⟩ := iso
  have flat : ∀ᶠ x in 𝓝 c.base.coords,HasFDerivAt U (0 : V →L[ℝ] ℝ) x := by
    filter_upwards [op.mem_nhds base,push,axial] with x hx h a'
    have reg := (c.smooth.contDiffAt (c.openSource.mem_nhds (sub hx))).differentiableAt (by simp)
    have speed (p : Generator 0) (y : V) : DifferentiableAt ℝ (speedSq p) y := by
      unfold speedSq dot Generator.field; fun_prop
    have dv := (speed t _).comp x reg
    have eq := axial_speed_differentials _ x reg (vol _ hx) s t a b h a'
    apply ((speed s x).hasFDerivAt.sub (dv.hasFDerivAt.const_mul b)).congr_fderiv
    ext v; exact sub_eq_zero.mpr (eq v)
  obtain ⟨r,pr,inside⟩ := Metric.mem_nhds_iff.mp flat
  have B := ball_mem_nhds c.base.coords pr
  apply mem_of_superset B
  intro x hx
  apply isOpen_ball.is_const_of_fderiv_eq_zero (𝕜:=ℝ) (f:=U) (convex_ball _ _).isPreconnected
    (fun y hy => (inside hy).differentiableAt.differentiableWithinAt)
    (fun {y} hy => (inside hy).fderiv) hx (mem_ball_self pr)

/-- From the original measured kernel and force data one gets a nonzero
axial coefficient and an affine relation between the two squared speeds
on a single open physical germ. -/
theorem second_kernel_dependent_speeds {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i)
    (inj : Function.Injective d) (s t : Generator 0) (ns : s.spin≠0) (nt : t.spin≠0)
    (pure : dot s.spin s.translation=0)
    (push : ∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x (s.field x)=t.field (placed f.chart x))
    (slope : forceSlope (placed f.chart) s f.chart.base.coords≠0 ∨ forceSlope (inverseCoord f.chart) t f.point≠0)
    (pair : ∃ v w : V,v≠0 ∧ (∀ a : ℝ,w≠a • v) ∧
      motionColumns d f.state (Fin.snoc v 0)=0 ∧ motionColumns d f.state (Fin.snoc w 0)=0) :
    ∃ a b : ℝ,b≠0 ∧ ∀ᶠ x in 𝓝 f.chart.base.coords,
      fderiv ℝ (placed f.chart) x s.spin=a • t.field (placed f.chart x)+b • t.spin ∧
      speedSq s x-b*speedSq t (placed f.chart x)=speedSq s f.chart.base.coords-b*speedSq t f.point := by
  obtain ⟨v,w,nv,ind,kv,kw⟩ := pair
  obtain ⟨a,b,nb,h⟩ := axial_direction_of_second_kernel f pos inj s t ns nt pure push slope nv ind kv kw
  exact ⟨a,b,nb,h.and (axial_speed_germ _ f.inc.1 s t a b push h)⟩

end
end Ericksen.Plane
