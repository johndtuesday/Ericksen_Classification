import Ericksen.RegularSimpleNormalClassification
import Ericksen.BasedTwistedAxisFamily
import Ericksen.SphereChart

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame Ericksen.Phase.KillingFlow Ericksen.Plane.Dilation
open scoped ContDiff
noncomputable section

/-- If the positive material and spatial spherical radii collapse together
along even one sequence, the signed Family 4 volume law forces zero offset
and positive orientation. -/
theorem simultaneous_sphere_parameters {Q : Mat} {C : ℝ} (orth : Q.transpose*Q=1)
    {R r : ℕ→ℝ} (material : Tendsto R Filter.atTop (𝓝 0)) (spatial : Tendsto r Filter.atTop (𝓝 0))
    (law : ∀ᶠ n in Filter.atTop,0<R n ∧ 0<r n ∧ (r n)^3=Q.det*(R n)^3+C) :
    C=0 ∧ Q.det=1 := by
  have one:=congrArg Matrix.det orth
  rw [det_mul,det_transpose,det_one] at one
  have lim : Tendsto (fun n=>Q.det*(R n)^3+C) Filter.atTop (𝓝 C):=by
    simpa using ((material.pow 3).const_mul Q.det).add_const C
  have other : Tendsto (fun n=>(r n)^3) Filter.atTop (𝓝 0):=by simpa using spatial.pow 3
  have zero : C=0:=(tendsto_nhds_unique_of_eventuallyEq other lim (law.mono fun n h=>h.2.2)).symm
  obtain ⟨n,h⟩:=law.exists
  have p:=pow_pos h.1 3;have q:=pow_pos h.2.1 3
  have D : 0<Q.det:=by rw [h.2.2,zero,add_zero] at q;exact pos_of_mul_pos_left q p.le
  exact ⟨zero,by nlinarith⟩

/-- A regular seed of the rigid spherical row propagates in fixed poses
through the center and to the physical mark in any connected open analytic
material neighborhood. The based conclusion uses the homogeneous family. -/
theorem based_rigid_spherical_continuation {c : Chart} {Q : Mat} (orth : Q.transpose*Q=1)
    (sgn : Q.det=1) (iso : isochoric c) (g h : Motion) {U : Set V} (op : IsOpen U)
    (conn : IsPreconnected U) (base : c.base.coords∈U) (an : AnalyticOnNhd ℝ (placed c) U)
    {v : V} (pos : 0<v 0) (ang : Real.sin (v 1)≠0) (seed : g.act (F4.source v)∈U)
    (agree : ∀ᶠ t in 𝓝 v,placed c (g.act (F4.source t))=h.act ((Family.sphereSphere Q 0 orth).current t)) :
    ∃ (M : Mat) (b : V) (unit : M.det=1),listedFamily c (.affine M b unit) ∧
      ∀ x∈U,placed c x=M.mulVec x+b := by
  let K:=h.Q*Q*g.Q.transpose
  let b:=h.offset-K.mulVec g.offset
  let F (x:V):=K.mulVec x+b
  have pose (x:V) : F (g.act x)=h.act (Q.mulVec x):=by
    dsimp [F,K,b,Motion.act];rw [mulVec_add,←mulVec_mulVec,←mulVec_mulVec,show g.Q.transpose.mulVec (g.Q.mulVec x)=x from (mulVec_mulVec x g.Q.transpose g.Q).trans (by rw [g.orthogonal,one_mulVec])];abel
  have localRow : ∀ᶠ t in 𝓝 v,placed c (g.act (F4.source t))=F (g.act (F4.source t)):=by
    filter_upwards [agree,(continuous_apply 0).continuousAt (lt_mem_nhds pos)] with t eq p
    rw [eq,pose];apply congrArg h.act;apply congrArg Q.mulVec
    have rad : ((t 0)^3)^(1/3:ℝ)=t 0:=by
      rw [←Real.rpow_natCast (t 0) 3,←Real.rpow_mul p.le];norm_num
    change spherical ((Q.det*(t 0)^3+0)^(1/3:ℝ)) _ _=spherical _ _ _
    rw [sgn,one_mul,add_zero,rad]
  have maps : Filter.map g.act (𝓝 (F4.source v))=𝓝 (g.act (F4.source v)):=by
    let H:V ≃ₜ V:={toFun:=g.act,invFun:=g.undo,left_inv:=g.undo_act,right_inv:=g.act_undo,
                    continuous_toFun:=continuous_iff_continuousAt.mpr fun y=>(g.act_deriv y).continuousAt,
                    continuous_invFun:=continuous_iff_continuousAt.mpr fun y=>(g.undo_deriv y).continuousAt}
    exact H.map_nhds_eq _
  have near : placed c =ᶠ[𝓝 (g.act (F4.source v))] F:=by
    rw [←maps,←F4.source_map_nhds v pos ang];exact localRow
  have af : AnalyticOnNhd ℝ F U:=fun x _=>((Cartesian.linear K).analyticAt x).add analyticAt_const
  have eq:=an.eqOn_of_preconnected_of_eventuallyEq af conn seed near
  have germ : placed c =ᶠ[𝓝 c.base.coords] F:=Filter.mem_of_superset (op.mem_nhds base) fun y hy=>eq hy
  have d:=( (Cartesian.linear K).hasFDerivAt.add_const b).congr_of_eventuallyEq germ
  have j : jac (placed c) c.base.coords=K:=by ext i j;change fderiv ℝ (placed c) c.base.coords (basisVector j) i=K i j;rw [d.fderiv];simp [Cartesian.linear_apply,basisVector,mulVec,dotProduct]
  obtain ⟨_,_,atBase,_,law⟩:=iso
  have det : K.det=1:=by rw [←j];exact law _ atBase
  obtain ⟨r,pr,ball⟩:=Metric.mem_nhds_iff.mp (germ.and (c.openSource.mem_nhds c.hasBase))
  let B:=Metric.ball c.base.coords r
  have connected:IsConnected B:=⟨⟨_,Metric.mem_ball_self pr⟩,(convex_ball _ _).isPreconnected⟩
  let m:Motion:=⟨1,by simp,0⟩
  have idact (x:V):m.act x=x:=by simp [m,Motion.act]
  have src : (fun x=>m.act ((Family.affine K b det).source x))=id:=funext idact
  refine ⟨K,b,det,⟨m,m,B,B,Metric.isOpen_ball,Metric.mem_ball_self pr,fun x hx=>(ball hx).2,connected,
    Metric.isOpen_ball,connected,fun _ _=>trivial,?_,?_,?_,?_⟩,fun x hx=>eq hx⟩
  · rw [src];exact injOn_id B
  · rw [src,image_id]
  · rw [src,image_id];exact subset_closure
  · intro x hx;rw [idact,idact];exact (ball hx).1
end
end Ericksen.Variable
