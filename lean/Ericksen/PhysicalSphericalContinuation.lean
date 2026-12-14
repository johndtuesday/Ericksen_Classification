import Ericksen.BasedSphericalShell
import Ericksen.PhysicalCylinderContinuation

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame
open scoped ContDiff
noncomputable section

/-- A regular Family 4 seed on an analytic material ball returns to its
mark. With a nonzero cubic offset, both radii stay positive everywhere and
the Cartesian law holds in the original frames on the entire ball. -/
theorem nonrigid_spherical_from_regular_seed {c:Chart} (g h:Motion) {Q:Mat} (orth:Q.transpose*Q=1)
    {C:ℝ} (nz:C≠0) {r:ℝ} (pr:0<r) (sub:Metric.ball c.base.coords r⊆c.source)
    (an:AnalyticOnNhd ℝ (placed c) (Metric.ball c.base.coords r)) {v:V}
    (reg:(Family.sphereSphere Q C orth).regular v) (sv:g.act (F4.source v)∈Metric.ball c.base.coords r)
    (seed:let f:=Family.sphereSphere Q C orth
      ∀ᶠ t in 𝓝 v,placed c (g.act (f.source t))=h.act (f.current t)) :
    (∀ x,g.act x∈Metric.ball c.base.coords r → let R:=normRadius x
      0<R ∧ 0<Q.det*R^3+C ∧ sphericalAligned c g h Q x=(F4.radius Q.det C R/R) • x) ∧
    ∃ (P:Mat) (po:P.transpose*P=1),P.det=Q.det ∧ listedFamily c (.sphereSphere P C po) := by
  let U:=g.act ⁻¹' Metric.ball c.base.coords r
  have op:IsOpen U:=Metric.isOpen_ball.preimage (continuous_iff_continuousAt.mpr fun x=>(g.act_deriv x).continuousAt)
  have cv:Convex ℝ U:=motion_convex_preimage g (convex_ball _ _)
  have data (x:V) (hx:x∈U):=spherical_aligned_regular g h orth (sub hx) (an _ hx)
  have row:=spherical_shell_continuation op cv.isPreconnected (fun x hx=>(data x hx).1) (fun x hx=>(data x hx).2) (show F4.source v∈U from sv) nz (spherical_cartesian_seed g h orth reg seed)
  have sw:g.undo c.base.coords∈U:=by change g.act (g.undo c.base.coords)∈Metric.ball c.base.coords r;rw [g.act_undo];exact Metric.mem_ball_self pr
  exact ⟨row,based_spherical_shell g h orth (g.act_undo _) (Filter.mem_of_superset (op.mem_nhds sw) fun y hy=>row y hy)⟩

/-- The spherical alternative at an arbitrary mark. Zero offset forces
positive orientation at the regular seed and the rigid affine continuation.
Every nonzero offset gives the spherical return proved above. -/
theorem spherical_from_regular_seed {c:Chart} (iso:isochoric c) (g h:Motion) {Q:Mat} (orth:Q.transpose*Q=1)
    {C r:ℝ} (pr:0<r) (sub:Metric.ball c.base.coords r⊆c.source)
    (an:AnalyticOnNhd ℝ (placed c) (Metric.ball c.base.coords r)) {v:V}
    (reg:(Family.sphereSphere Q C orth).regular v) (sv:g.act (F4.source v)∈Metric.ball c.base.coords r)
    (seed:let f:=Family.sphereSphere Q C orth
      ∀ᶠ t in 𝓝 v,placed c (g.act (f.source t))=h.act (f.current t)) :
    ∃ f:Family,regularVariableFamily f ∧ listedFamily c f := by
  by_cases nz:C=0
  · subst C;obtain ⟨pv,pc,ang⟩:=reg
    have one:=congrArg Matrix.det orth;rw [det_mul,det_transpose,det_one] at one
    have d:0<Q.det:=pos_of_mul_pos_left (by simpa using pc : 0<Q.det*(v 0)^3) (pow_nonneg pv.le _)
    obtain ⟨M,b,det,listed',_⟩:=based_rigid_spherical_continuation orth (by nlinarith) iso g h Metric.isOpen_ball (convex_ball _ _).isPreconnected (Metric.mem_ball_self pr) an pv ang sv seed
    exact ⟨.affine M b det,trivial,listed'⟩
  · obtain ⟨_,P,po,_,listed'⟩:=nonrigid_spherical_from_regular_seed g h orth nz pr sub an reg sv seed
    exact ⟨.sphereSphere P C po,trivial,listed'⟩
end
end Ericksen.Variable
