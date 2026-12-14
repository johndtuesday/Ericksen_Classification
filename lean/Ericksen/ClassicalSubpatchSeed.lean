import Ericksen.PlaneFamily
import Ericksen.AnalyticFamilyContinuation
import Ericksen.DenseEquilibrium

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame
open scoped ContDiff
noncomputable section

/-- A dense listed chart at a new material mark supplies an actual regular
parameter germ inside any prescribed open region containing that mark.
Only the mark of the physical chart is changed. -/
theorem listed_subpatch_seed {c:Chart} {x:V} (hx:x∈c.source) {U:Set V} (op:IsOpen U) (mem:x∈U)
    {f:Family} (listed':listedFamily (c.rebase x hx) f) :
    ∃ (g h:Motion) (v:V),f.regular v ∧ g.act (f.source v)∈U ∧
      ∀ᶠ t in 𝓝 v,placed c (g.act (f.source t))=h.act (f.current t) := by
  obtain ⟨g,h,N,T,_,base,_,_,ot,_,reg,_,_,dense,row⟩:=listed'
  have cl : x∈closure ((fun t=>g.act (f.source t)) '' T):=dense base
  obtain ⟨y,uy,v,hv,rfl⟩:=mem_closure_iff.mp cl U op mem
  exact ⟨g,h,v,reg v hv,uy,Filter.mem_of_superset (ot.mem_nhds hv) fun t ht=>row t ht⟩

/-- A homogeneous seed with arbitrary fixed poses gives the same affine
listed row at any mark of the connected analytic region. -/
theorem based_affine_seed {c:Chart} (g h:Motion) {M:Mat} {b:V} (det:M.det=1)
    {U:Set V} (op:IsOpen U) (conn:IsPreconnected U) {v w:V} (sv:v∈U) (sw:w∈U)
    (mark:g.act w=c.base.coords) (an:∀ x∈U,AnalyticAt ℝ (placed c) (g.act x))
    (seed:∀ᶠ t in 𝓝 v,placed c (g.act t)=h.act (M.mulVec t+b)) : listedFamily c (.affine M b det) := by
  let f:=Family.affine M b det
  have row:=regular_family_continuation c f g h conn sv (fun _ _=>trivial) an seed
  have cg : ContDiff ℝ 2 g.act:=by simpa only [Motion.act,←linear_apply] using (Cartesian.linear g.Q).contDiff.add (contDiff_const (c:=g.offset))
  have j : (jac (g.act ∘ f.source) w).det≠0:=by
    change (jac g.act w).det≠0;rw [g.jac_act]
    have eq:=congrArg Matrix.det g.orthogonal;rw [det_mul,det_transpose,det_one] at eq
    intro z;simp [z] at eq
  exact listed_of_parameter_germ c f g h w mark cg.contDiffAt j (Filter.Eventually.of_forall fun _=>trivial)
    (Filter.mem_of_superset (op.mem_nhds sw) fun t ht=>row t ht)
end
end Ericksen.Variable
