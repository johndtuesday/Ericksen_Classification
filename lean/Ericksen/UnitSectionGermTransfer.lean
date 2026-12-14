import Ericksen.UnitSectionCoordinates
import Ericksen.RotatedInverseStrain

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- At the same lifted unit-shell label, the developed reciprocal chart reads the
original sphere inverse germ precomposed with the actual Cartesian rotation. -/
theorem developed_unit_inverse_germ {d : V} {D Y : Generator 1} {U : Mat} (ort : U.transpose*U=1)
    {S : C(shellStrip,realizedSphereInverses d D Y)}
    (track : ∀ z,inverseSphereProjection d D Y (S z)=angularSphereMap U ort z.val)
    {c q ω} (g : DevelopedPolarFamily (fun i=>(d i)⁻¹) c q U ω (ambientInverseStrip S))
    (z : shellStrip) (f : BasedFrame d) (rep : realizesSphereInverse D Y (S z).val f)
    (h : BasedFrame (fun i=>((d i)⁻¹)⁻¹))
    (ch : h.chart=reciprocalChart (g.frame (poleUnitLabel z)).chart) (pt : h.point=tubeLogPosition (poleUnitLabel z)) :
    U.mulVec h.point=f.point ∧ inverseCoord h.chart =ᶠ[𝓝 h.point] inverseCoord f.chart ∘ U.mulVec := by
  have base : U.mulVec h.point=(S z).val.base.val:=by
    rw [pt,pole_unit_position U ort];exact congrArg Subtype.val (track z).symm
  obtain ⟨k,gr,place⟩:=pole_unit_development g z
  have agree : placed k.chart =ᶠ[𝓝 (S z).val.base.val] inverseCoord f.chart :=
    Germ.coe_eq.mp (gr.2.symm.trans rep.2.1)
  refine ⟨base.trans rep.1.symm,?_⟩
  have ct : Tendsto U.mulVec (𝓝 h.point) (𝓝 (S z).val.base.val):=base ▸ (Cartesian.linear U).continuous.continuousAt.tendsto
  have eq : inverseCoord h.chart=placed (g.frame (poleUnitLabel z)).chart:=by rw [ch];rfl
  rw [eq,place]
  exact agree.comp_tendsto ct

/-- The floor transfers with no change in its numerical value, for any chart and
any ordered eigenframe representing the specified developed unit-section point. -/
theorem developed_unit_bracket_eq {d : V} (inj : Function.Injective d) {D Y : Generator 1}
    (U : Mat) (ort : U.transpose*U=1) (det : U.det=1)
    {S : C(shellStrip,realizedSphereInverses d D Y)}
    (track : ∀ z,inverseSphereProjection d D Y (S z)=angularSphereMap U ort z.val)
    {c q ω} (g : DevelopedPolarFamily (fun i=>(d i)⁻¹) c q U ω (ambientInverseStrip S))
    (z : shellStrip) (f : BasedFrame d) (rep : realizesSphereInverse D Y (S z).val f)
    (h : BasedFrame (fun i=>((d i)⁻¹)⁻¹))
    (ch : h.chart=reciprocalChart (g.frame (poleUnitLabel z)).chart) (pt : h.point=tubeLogPosition (poleUnitLabel z)) :
    ‖brackets h.state‖=‖brackets f.state‖ := by
  obtain ⟨m,eq⟩:=developed_unit_inverse_germ ort track g z f rep h ch pt
  exact rotated_inverse_bracket_eq (by funext i;simp) inj U ort det f h m eq

/-- A constant chosen from the positive simple spectrum works for all nonremovable
ends, all admissible developments, both poles and every lifted longitude. -/
theorem developed_unit_floor {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d) :
    ∃ m>0,∀ (D Y : Generator 1) (U : Mat) (ort : U.transpose*U=1), U.det=1 →
    ∀ (S : C(shellStrip,realizedSphereInverses d D Y)),(∀ z,inverseSphereProjection d D Y (S z)=angularSphereMap U ort z.val) →
    ∀ e : ℝ,(e=0 ∨ e=Real.pi) → ¬angularCapSection (inverseSphereProjection d D Y) U ort e S →
    ∀ {c q ω} (g : DevelopedPolarFamily (fun i=>(d i)⁻¹) c q U ω (ambientInverseStrip S))
      (h : V→BasedFrame (fun i=>((d i)⁻¹)⁻¹)),(∀ x,(h x).chart=reciprocalChart (g.frame x).chart ∧ (h x).point=tubeLogPosition x) →
    ∀ z : shellStrip,|z.val.1-e|≤Real.pi/2 →
      m < Real.sin z.val.1*‖brackets (h (poleUnitLabel z)).state‖ := by
  obtain ⟨m,pm,original⟩:=pole_distance_bracket_floor pos inj
  refine ⟨m,pm,?_⟩;intro D Y U ort det S track e pole bad c q ω g h hh z close
  obtain ⟨f,rep⟩:=(S z).property
  rw [developed_unit_bracket_eq inj U ort det track g z f rep _ (hh _).1 (hh _).2]
  exact (original D Y U ort S track e pole bad z close f rep).1

end
end Ericksen.Plane.Dilation
