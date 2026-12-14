import Ericksen.PhysicalSphereGermSpace
import Ericksen.ReciprocalInverseRadius
import Ericksen.TerminalBracketEscape

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Phase Frame Cartesian Matrix CylinderModes ScrewExterior AmbientGerm
local notation "𝕊" => {x : V // dot x x=1}

/-- An ambient physical inverse ball supplies a section of the space of
matched inverse germs, independently of the construction of the ball. -/
theorem sphere_section_of_inverse_ball {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (D Y : Generator 1) (z : realizedSphereInverses d D Y) (f : BasedFrame d)
    (rep : realizesSphereInverse D Y z.val f) (r : ℝ) (pr : 0<r) (F : V → V)
    (an : AnalyticOnNhd ℝ F (ball f.point r)) (agree : F =ᶠ[𝓝 f.point] inverseCoord f.chart)
    (each : ∀ y∈ball f.point r,∃ g : BasedFrame d,g.point=y ∧ inverseCoord g.chart=F) :
    ∃ s : 𝕊 → realizedSphereInverses d D Y,ContinuousOn s (ball z.val.base r) ∧ s z.val.base=z ∧
      ∀ x∈ball z.val.base r,inverseSphereProjection d D Y (s x)=x := by
  classical
  have matchG:=matching_on_inverse_ball pos inj f D Y _ pr F an agree rep.2.2
  rw [rep.1] at an agree each matchG
  have seed:=sheet_eq z.val F (an _ (mem_ball_self pr)) (rep.2.1.trans agree.germ_eq.symm)
  let B := ball z.val.base r
  have real (x : 𝕊) (hx : x∈B) : sheet (mark:=(Subtype.val : 𝕊 → V)) F x∈realizedSphereInverses d D Y:=by
    obtain ⟨g,pt,inv⟩:=each x.val hx
    exact ⟨g,by simpa only [sheet_base] using pt,((sheet_graph F (an _ hx) (inverseCoord g.chart) univ).mpr
      ⟨mem_univ _,EventuallyEq.of_eq inv.symm⟩).2,matchG g (pt ▸ hx) inv⟩
  let s (x : 𝕊) : realizedSphereInverses d D Y:=if h : x∈B then ⟨sheet F x,real x h⟩ else z
  have value (x : 𝕊) (hx : x∈B) : (s x).val=sheet F x:=by simp only [s,dif_pos hx]
  refine ⟨s,?_,Subtype.ext ((value _ (mem_ball_self pr)).trans seed),fun x hx=>?_⟩
  · intro x hx;apply IsInducing.subtypeVal.continuousWithinAt_iff.mpr
    exact (((sheet_continuousOn (mark:=(Subtype.val : 𝕊 → V)) continuous_subtype_val F).mono
      (fun x hx=>an _ hx)).congr value) x hx
  · change (s x).val.base=x;rw [value x hx,sheet_base]
/-- Each actual reciprocal representative gives a physical cap of radius
a w through the original inverse germ when its own scaled bracket is at
most one. The radius constant is independent of both generators. -/
theorem reciprocal_sphere_cap {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d) :
    ∃ w>0,∀ (D Y : Generator 1) (e : realizedSphereInverses d D Y) (f : BasedFrame d),
      realizesSphereInverse D Y e.val f → ∀ g : BasedFrame (fun i=>(d i)⁻¹),g.chart=reciprocalChart f.chart →
      ∀ a : ℝ,0<a → a*‖brackets g.state‖≤1 →
      ∃ s : 𝕊 → realizedSphereInverses d D Y,ContinuousOn s (ball e.val.base (a*w)) ∧ s e.val.base=e ∧
        ∀ x∈ball e.val.base (a*w),inverseSphereProjection d D Y (s x)=x := by
  obtain ⟨w,pw,balls⟩:=reciprocal_scaled_inverse_ball pos inj
  refine ⟨w,pw,fun D Y e f rep g ch a pa small=>?_⟩
  obtain ⟨F,an,agree,each⟩:=balls f g ch a pa small
  exact sphere_section_of_inverse_ball pos inj D Y e f rep _ (mul_pos pa pw) F an agree each
end
end Ericksen.Plane.Dilation
