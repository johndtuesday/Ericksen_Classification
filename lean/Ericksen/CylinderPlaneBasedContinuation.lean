import Ericksen.CylinderPlaneAngleLift

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame Ericksen.Phase.KillingFlow Ericksen.Plane.Dilation
open scoped ContDiff
noncomputable section

/-- Theorem B.17 for a cylinder-to-plane germ. From one positive-radius
regular seed anywhere in a connected open analytic region, produce the listed
Family 2 at its original physical mark, in the same material and spatial poses.
There is no assumed angular cut, lifted path, or radius bound for the region. -/
theorem cylinder_plane_based_continuation {c : Chart} (g h : Motion) {α β γ : ℝ}
    (nz : α*β≠0) {U : Set V} (op : IsOpen U) (conn : IsPreconnected U) {v w : V}
    (pos : 0<v 0) (sv : F3.source v∈U) (sw : w∈U) (mark : g.act w=c.base.coords)
    (an : ∀ x∈U,AnalyticAt ℝ (placed c) (g.act x)) (seed : let f:=Family.cylinderPlane α β γ nz
      ∀ᶠ t in 𝓝 v,placed c (g.act (F3.source t))=h.act (f.current t)) :
    listedFamily c (.cylinderPlane α β γ nz) := by
  let f:=Family.cylinderPlane α β γ nz
  obtain ⟨L,laws⟩:=cylinder_plane_global_lift g h nz op conn pos sv an seed
  let t:=L w
  obtain ⟨ct,pt,wt,_⟩:=laws w sw
  have source : ContDiffAt ℝ 2 F3.source t:=cylinder_smooth t
  have det : (jac F3.source t).det≠0:=by rw [F3.source_jac,det_mul,F3.rotation_det];simpa [F3.scaleColumns,det_fin_three] using pt.ne'
  obtain ⟨e,he,ht,_⟩:=regular_parameters source det
  have near : ∀ᶠ y in 𝓝 t,F3.source y∈U:=source.continuousAt.eventually (wt.symm ▸ op.mem_nhds sw)
  have closed : Tendsto (L ∘ F3.source) (𝓝 t) (𝓝 t):=ct.tendsto.comp (wt ▸ source.continuousAt.tendsto)
  have pose : ContDiff ℝ 2 g.act:=by simpa only [Motion.act,←Cartesian.linear_apply] using (Cartesian.linear g.Q).contDiff.add (contDiff_const (c:=g.offset))
  have detG : g.Q.det≠0:=by have q:=congrArg Matrix.det g.orthogonal;rw [det_mul,det_transpose,det_one] at q;intro zero;simpa [zero] using q
  refine listed_of_parameter_germ c f g h t (by change g.act (F3.source t)=_;rw [wt,mark])
    (pose.contDiffAt.comp t source) ?_ ((continuous_apply 0).continuousAt (lt_mem_nhds pt)) ?_
  · change (jac (g.act ∘ F3.source) t).det≠0
    rw [jac_comp _ _ _ (g.act_deriv _).differentiableAt (source.differentiableAt (by decide)),det_mul,g.jac_act]
    exact mul_ne_zero detG det
  · filter_upwards [near,closed.eventually (e.open_source.mem_nhds ht),e.open_source.mem_nhds ht] with y good lhs rhs
    have law:=laws (F3.source y) good
    have same : L (F3.source y)=y:=e.injOn lhs rhs (by change (e:V→V) _=(e:V→V) _;rw [he];exact law.2.2.1)
    simpa only [same] using law.2.2.2
end
end Ericksen.Variable
