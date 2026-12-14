import Ericksen.PhysicalSphericalContinuation
import Ericksen.ClassicalSubpatchSeed
import Ericksen.CylinderPlaneBasedContinuation
import Ericksen.PlaneCylinderAnalyticContinuation

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame
open scoped ContDiff
noncomputable section

/-- Based continuation of a regular classical germ through an analytic
inverse-function ball. The affine family and all four variable-invariant
families are covered in arbitrary fixed source and target poses. -/
theorem classical_ball_return {c:Chart} (iso:isochoric c) {r:ℝ} (pr:0<r)
    (sub:Metric.ball c.base.coords r⊆c.source) (an:AnalyticOnNhd ℝ (placed c) (Metric.ball c.base.coords r))
    {f:Family} (allowed:regularVariableFamily f) (g h:Motion) {v:V} (reg:f.regular v)
    (sv:g.act (f.source v)∈Metric.ball c.base.coords r)
    (seed:∀ᶠ t in 𝓝 v,placed c (g.act (f.source t))=h.act (f.current t)) :
    ∃ k:Family,regularVariableFamily k ∧ listedFamily c k := by
  let U:=g.act ⁻¹' Metric.ball c.base.coords r
  let w:=g.undo c.base.coords
  have op:IsOpen U:=Metric.isOpen_ball.preimage (continuous_iff_continuousAt.mpr fun x=>(g.act_deriv x).continuousAt)
  have conn:IsPreconnected U:=(motion_convex_preimage g (convex_ball _ _)).isPreconnected
  have mark:g.act w=c.base.coords:=g.act_undo _
  have sw:w∈U:=by change g.act w∈Metric.ball c.base.coords r;rw [mark];exact Metric.mem_ball_self pr
  have analytic:∀ x∈U,AnalyticAt ℝ (placed c) (g.act x):=fun x hx=>an _ hx
  cases f with
  | affine M b det => exact ⟨_,allowed,based_affine_seed g h det op conn sv sw mark analytic seed⟩
  | planeCylinder α β γ d nz => exact ⟨_,allowed,(plane_cylinder_based_continuation g h nz op conn sv sw mark analytic reg seed).2⟩
  | cylinderPlane α β γ nz => exact ⟨_,allowed,cylinder_plane_based_continuation g h nz op conn reg sv sw mark analytic seed⟩
  | cylinderCylinder A C k δ a b vol => exact ⟨_,allowed,based_cylinder_from_regular_seed c g h A C k δ a b vol pr an reg sv seed⟩
  | sphereSphere Q C orth => exact spherical_from_regular_seed iso g h orth pr sub an reg sv seed
  | logCylinder A M K E R hA hR vol => exact False.elim allowed

/-- B.19 from a single B.2--B.3 or repeated-normal spectral subpatch in an
analytic ball of unit Jacobian. The original mark may be critical or lie on
a multiplicity boundary. The proof extracts its own open regular seed. -/
theorem variable_subpatch_based_classification {c:Chart} {r:ℝ} (pr:0<r)
    (sub:Metric.ball c.base.coords r⊆c.source) (an:AnalyticOnNhd ℝ (placed c) (Metric.ball c.base.coords r))
    (volume:∀ x∈Metric.ball c.base.coords r,jacobian c ⟨x⟩=1)
    {x:V} (mem:x∈Metric.ball c.base.coords r) (patch:regularVariableSpectralPatch (c.rebase x (sub mem))) :
    ∃ f:Family,regularVariableFamily f ∧ listedFamily c f := by
  have iso:isochoric c:=⟨_,Metric.isOpen_ball,Metric.mem_ball_self pr,sub,volume⟩
  have iso':isochoric (c.rebase x (sub mem)):=⟨_,Metric.isOpen_ball,mem,sub,volume⟩
  obtain ⟨⟨f,a,h⟩,_⟩:=regular_variable_physical_return iso' patch
  obtain ⟨g,h,v,reg,sv,seed⟩:=listed_subpatch_seed (sub mem) Metric.isOpen_ball mem h
  exact classical_ball_return iso pr sub an a g h reg sv seed
end
end Ericksen.Variable
