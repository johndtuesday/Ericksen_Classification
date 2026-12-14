import Ericksen.BasedCylinderOffAxis
import Ericksen.CylindricalAxisOffset

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame
open scoped ContDiff
noncomputable section

/-- The preimage of a convex Cartesian region in a fixed Euclidean pose
is convex. This permits the physical inverse-function ball to retain its
original norm and coordinates. -/
theorem motion_convex_preimage (g:Motion) {U:Set V} (cv:Convex ℝ U) : Convex ℝ (g.act ⁻¹' U) := by
  intro x hx y hy s t ps pt sum
  have law : g.act (s • x+t • y)=s • g.act x+t • g.act y:=by
    ext i;simp only [Motion.act,mulVec_add,mulVec_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    linear_combination -g.offset i*sum
  change g.act (s • x+t • y)∈U;rw [law];exact cv hx hy ps pt sum

/-- Theorem B.17 for Family 3 in arbitrary fixed poses. One regular seed
on an open convex analytic material region reaches any physical mark in the
region, including its axis. The radial identity, admissible angular band,
and approaching three-dimensional sector all follow from the seed. -/
theorem cylinder_cylinder_based_continuation {c : Chart} (g h : Motion) {A C k δ a b:ℝ}
    (vol : A*(k*b-δ*a)=1) {U:Set V} (op:IsOpen U) (cv:Convex ℝ U) {v w:V}
    (pv : 0<v 0 ∧ 0<A*(v 0)^2+C) (sv:F3.source v∈U) (sw:w∈U) (mark:g.act w=c.base.coords)
    (an:∀ x∈U,AnalyticAt ℝ (placed c) (g.act x))
    (seed : let f:=Family.cylinderCylinder A C k δ a b vol
      ∀ᶠ t in 𝓝 v,placed c (g.act (f.source t))=h.act (f.current t)) :
    listedFamily c (.cylinderCylinder A C k δ a b vol) := by
  have radius:=cylinder_square_continuation g h vol cv.isPreconnected pv sv an seed
  have nonneg (x:V) (hx:x∈U) : 0≤A*transverseSquare x+C:=by rw [←radius x hx];unfold transverseSquare;positivity
  have na:A≠0:=by intro h;simp [h] at vol
  have regular (t:V) (ht:F3.source t∈U) (p:0<t 0) : 0<A*(t 0)^2+C:=by
    rw [←cylindrical_source_square]
    exact regular_cylinder_square_positive op na nonneg ht ((cylindrical_source_square t).symm ▸ sq_pos_of_pos p)
  by_cases off : 0<transverseSquare w
  · exact cylinder_regular_mark g h vol cv op sv pv.1 sw off mark an regular seed
  have axis : (![0,0,w 2] : V)=w:=by
    change ¬0<(w 0)^2+(w 1)^2 at off
    have z₀ : w 0=0:=by nlinarith [sq_nonneg (w 1),sq_nonneg (w 0)]
    have z₁ : w 1=0:=by nlinarith [sq_nonneg (w 0),sq_nonneg (w 1)]
    ext i;fin_cases i <;> simp [z₀,z₁]
  let t:V:=![0,v 1,w 2]
  have at0 : F3.source t=w:=by simpa [F3.source,cyl,t] using axis
  have inside:= (F3.source_smooth t).continuousAt.eventually (at0.symm ▸ op.mem_nhds sw)
  have angle : ∀ᶠ q in 𝓝 t,|q 1-v 1|<Real.pi/2:=
    ((continuous_apply 1).sub continuous_const).abs.continuousAt (gt_mem_nhds (by change |v 1-v 1|<Real.pi/2;simp [Real.pi_pos]))
  have move:=cylinder_halfspace_continuation g h vol cv regular an sv pv.1 (m:=v 1) (by simp [Real.pi_pos]) seed
  let f:=Family.cylinderCylinder A C k δ a b vol
  have sector : ∀ᶠ q in 𝓝 t,0<q 0 → placed c (g.act (F3.source q))=h.act (f.current q):=by
    filter_upwards [inside,angle] with q h ang p;exact move q h p ang
  have nonC : 0≤C:=by have e:=nonneg w sw;rw [←axis] at e;simpa [transverseSquare] using e
  let F:=h.undo ∘ placed c ∘ g.act
  have reg : ∀ᶠ y in 𝓝 w,ContinuousAt F y:=Filter.mem_of_superset (op.mem_nhds sw) fun y hy=>
    (h.undo_deriv _).continuousAt.comp ((an y hy).continuousAt.comp (g.act_deriv _).continuousAt)
  have eq : ∀ᶠ q in 𝓝 t,0<q 0 → F (F3.source q)=f.current q:=sector.mono fun q e p=>(congrArg h.undo (e p)).trans (h.undo_act _)
  obtain ⟨offset,_⟩:=cylindrical_axis_offset_zero (F:=F) (z:=w 2) (θ:=v 1) vol nonC (axis.symm ▸ reg) eq
  subst C
  have pos : 0<A:=pos_of_mul_pos_left (by simpa using pv.2 : 0<A*(v 0)^2) (sq_nonneg _)
  exact (listed_at_simultaneous_axis g h pos vol ((congrArg g.act axis).trans mark) (mark ▸ an w sw) sector).2.2.2

/-- The exact Family 3 continuation obligation in the preceding release.
The original analytic ball in material coordinates supplies the convex domain. -/
theorem based_cylinder_from_regular_seed (c : Chart) (g h : Motion) (A C k δ a b : ℝ)
    (vol : A*(k*b-δ*a)=1) {r : ℝ} (pr : 0<r) {v:V}
    (an : AnalyticOnNhd ℝ (placed c) (Metric.ball c.base.coords r))
    (reg : (Family.cylinderCylinder A C k δ a b vol).regular v)
    (sv : g.act (F3.source v)∈Metric.ball c.base.coords r)
    (seed : let f:=Family.cylinderCylinder A C k δ a b vol
      ∀ᶠ t in 𝓝 v,placed c (g.act (f.source t))=h.act (f.current t)) :
    listedFamily c (.cylinderCylinder A C k δ a b vol) := by
  let U:=g.act ⁻¹' Metric.ball c.base.coords r
  have cg : Continuous g.act:=continuous_iff_continuousAt.mpr fun x=>(g.act_deriv x).continuousAt
  apply cylinder_cylinder_based_continuation g h vol (U:=U) (Metric.isOpen_ball.preimage cg) (motion_convex_preimage g (convex_ball _ _)) reg sv (w:=g.undo c.base.coords) ?_ (g.act_undo _) (fun x hx=>an _ hx) seed
  change g.act (g.undo c.base.coords)∈Metric.ball c.base.coords r;rw [g.act_undo];exact Metric.mem_ball_self pr
end
end Ericksen.Variable
