import Ericksen.MarkedPhysicalSphereCover
import Ericksen.MatchedPoleBalls

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Phase Frame Cartesian Matrix CylinderModes

/-- The inverse differential law on the target of a physical chart gives
the forward law on its source, for any common similarity rate. -/
theorem matched_forward_of_inverse {k : ℝ} (c : Chart) (D Y : Generator k)
    (h : ∀ z∈c.target,fderiv ℝ (inverseCoord c) z (Y.field z)=D.field (inverseCoord c z)) :
    ∀ x∈c.source,fderiv ℝ (placed c) x (D.field x)=Y.field (placed c x) := by
  intro x hx
  let z:=placed c x
  have hz : z∈c.target:=c.mapsTo _ hx
  have inv : inverseCoord c z=x:=congrArg Material.coords (c.leftInv _ hx)
  have law:=h z hz
  rw [←inv,←law,←mat_action,←mat_action,mulVec_mulVec,chart_forward_inverse_matrix c hz,one_mulVec]
  change Y.field z=Y.field (placed c (inverseCoord c z))
  rw [inv]

/-- The original pair of proper generators matches throughout the inverse
patch and on the source of the newly based physical chart at each point. -/
theorem proper_inverse_patch_frames {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (f : BasedFrame d) {r : ℝ} (hr : 0<r) (P : InverseFramePatch f r) (D Y : Generator 1)
    (push : ∀ᶠ y in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) y (D.field y)=Y.field (placed f.chart y)) :
    (∀ z∈ball f.point r,fderiv ℝ P.inverse z (Y.field z)=D.field (P.inverse z)) ∧
    ∀ z∈ball f.point r,∃ g : BasedFrame d,g.point=z ∧ inverseCoord g.chart=P.inverse ∧ g.axes=P.axes ∧
      ∀ y∈g.chart.source,fderiv ℝ (placed g.chart) y (D.field y)=Y.field (placed g.chart y) := by
  obtain ⟨h,ch,src,_,inv,_,law⟩:=reciprocal_physical_seed pos inj f D Y push
  have fw : placed h.chart=inverseCoord f.chart:=by rw [ch];rfl
  have whole:=polar_ball_match h Y D (convex_ball f.point r).isPreconnected
    (src.symm ▸ mem_ball_self hr) P.inverse P.analytic (by rw [src,fw];exact P.agrees) law
  exact ⟨whole,fun z hz=>by
    obtain ⟨g,pt,_,dom,eq,axes,_⟩:=P.frame_at hr hz
    exact ⟨g,pt,eq,axes,matched_forward_of_inverse g.chart D Y (by rw [eq];exact fun y hy=>whole y (dom hy))⟩⟩

/-- At fixed positive simple spectrum and bracket bound a single spatial
radius works for all based matched inverse germs and both generators.
Every point of the analytic ball has an actual matched incompressible chart. -/
theorem bounded_proper_inverse_ball (d : V) (pos : ∀ i,0<d i) (inj : Function.Injective d) (M : ℝ) (hm : 0≤M) :
    ∃ r>0,∀ (f : BasedFrame d) (D Y : Generator 1),‖brackets f.state‖≤M →
      (∀ᶠ y in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) y (D.field y)=Y.field (placed f.chart y)) →
      ∃ F : V → V,AnalyticOnNhd ℝ F (ball f.point r) ∧ F =ᶠ[𝓝 f.point] inverseCoord f.chart ∧
        ∀ z∈ball f.point r,∃ g : BasedFrame d,g.point=z ∧ inverseCoord g.chart=F ∧
          ∀ᶠ y in 𝓝 g.chart.base.coords,fderiv ℝ (placed g.chart) y (D.field y)=Y.field (placed g.chart y) := by
  obtain ⟨r,hr,balls⟩:=uniform_inverse_frame_patch d (isolated_both_rulers pos inj).1 pos inj M hm
  refine ⟨r,hr,fun f D Y bound law=>?_⟩
  obtain ⟨P⟩:=balls f bound
  refine ⟨P.inverse,P.analytic,P.agrees,fun z hz=>?_⟩
  obtain ⟨g,pt,inv,_,push⟩:=(proper_inverse_patch_frames pos inj f hr P D Y law).2 z hz
  exact ⟨g,pt,inv,Filter.mem_of_superset (g.chart.openSource.mem_nhds g.chart.hasBase) push⟩
end
end Ericksen.Plane.Dilation
