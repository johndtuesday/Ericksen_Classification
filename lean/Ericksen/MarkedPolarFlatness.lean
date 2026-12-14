import Ericksen.ReciprocalAngularCap
import Ericksen.AngularCapBracketFloor
import Ericksen.PolarMeridianFlatness
import Ericksen.MarkedAffinePressures

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm
local notation "𝕊" => {x : V // dot x x=1}

/-- Both Cartesian material pole positions exist on a prescribed physical inverse strip.
The meridional error is uniform over the whole real longitude axis. -/
theorem inverse_strip_material_limits {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (D Y : Generator 1) (center : Y.field 0=0) (U : Mat) (ort : U.transpose*U=1)
    (S : C(shellStrip,realizedSphereInverses d D Y)) (track : ∀ z,inverseSphereProjection d D Y (S z)=angularSphereMap U ort z.val)
    (b : shellStrip) (f : BasedFrame d) (initial : realizesSphereInverse D Y (S b).val f) :
    ∃ C≥0,∀ e : ℝ,(e=0 ∨ e=Real.pi) → ∃ X : V,∀ z : shellStrip,dist (materialReading (S z)) X≤C*|z.val.1-e| := by
  obtain ⟨h,_,phys,read⟩:=inverse_strip_reciprocal_data pos inj center U ort S track b f initial
  let c:=poleSeedBand h Y D 0 center
  let G (z : shellStrip):=materialReading (S z)
  have charts (z) : ∃ k : BasedFrame (fun i=>(d i)⁻¹),k.chart.base.coords=materialShellMark 0 U 1 z ∧
      G =ᶠ[𝓝 z] placed k.chart ∘ materialShellMark 0 U 1 := by
    obtain ⟨k,m,_,_,rep⟩:=section_marked_rep c _ (phys z).1 (phys z).2
    exact ⟨k,m,read z _ rep⟩
  obtain ⟨C,pc,N,P,est⟩:=developed_observable_pole_traces (fun i=>inv_pos.mpr (pos i)) 0 U ort zero_lt_one G id
    (M:=1) zero_le_one charts (fun z=>⟨differentiableAt_id,by simp⟩)
  refine ⟨C,pc,?_⟩
  rintro e (rfl|rfl)
  · exact ⟨N,fun z=>by simpa [abs_of_pos z.property.1.1] using (est z).1⟩
  · exact ⟨P,fun z=>by simpa [abs_of_neg (sub_neg.mpr z.property.1.2)] using (est z).2⟩

/-- For a prescribed blocked inverse strip, the existing physical polar flatness theorem
applies in the reciprocal ruler with its actual exchanged force slopes and material position.
The exponent is fixed at the spectrum, before the generators, caps and representatives. -/
theorem blocked_inverse_flatness {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d) (vol : (∏ i,d i)=1) :
    ∃ N : ℕ,1≤N ∧ ∀ (D Y : Generator 1) (q : V),D.field q=0 → ∀ (cy : Y.field 0=0)
      (U : Mat) (ort : U.transpose*U=1),U.det=1 → ∀ (ω : ℝ),Y.spin=ω • U.mulVec (basisVector 2) →
      ∀ (S : C(shellStrip,realizedSphereInverses d D Y)),(∀ z,inverseSphereProjection d D Y (S z)=angularSphereMap U ort z.val) →
      ∀ (b : shellStrip) (f : BasedFrame d),realizesSphereInverse D Y (S b).val f →
      ∀ e : ℝ,(e=0 ∨ e=Real.pi) → ¬angularCapSection (inverseSphereProjection d D Y) U ort e S →
      ∃ h : BasedFrame (fun i=>(d i)⁻¹),h.chart=reciprocalChart f.chart ∧ ∃ i : Fin 3,∃ K>0,∃ η>0,
        let c:=poleSeedBand h Y D 0 cy
        let G (z : shellStrip):=materialReading (S z)
        polarSpectralRates (fun j=>(d j)⁻¹) c U 1 e (ambientInverseStrip S) G N i K η ∧
        polarDifferentialRate (fun j=>(d j)⁻¹) c q U e (ambientInverseStrip S) ((N:ℝ)⁻¹) K η ∧
        ∀ z : shellStrip,|z.val.1-e|≤η → |placedRadiusSq id q (G z)-(d i)⁻¹|≤K*|z.val.1-e|^(1+(N:ℝ)⁻¹) := by
  have pv : (∏ i,(d i)⁻¹)=1:=by rw [Finset.prod_inv_distrib,vol,inv_one]
  obtain ⟨N,pn,flat⟩:=nonremovable_spectral_flatness (fun i=>inv_pos.mpr (pos i)) (fun _ _ eq=>inj (inv_injective eq)) pv
  refine ⟨N,pn,?_⟩
  intro D Y q cq cy U ort det ω spin S track b f initial e pole blocked
  obtain ⟨h,ch,phys,read⟩:=inverse_strip_reciprocal_data pos inj cy U ort S track b f initial
  let c:=poleSeedBand h Y D 0 cy
  have obs : ¬polarCapExtends (fun j=>(d j)⁻¹) c U 1 e (ambientInverseStrip S):=fun cap=>
    blocked (reciprocal_chart_cap_implies_section pos inj D Y c rfl rfl rfl U ort pole S track cap)
  exact ⟨h,ch,flat c q U ω e (ambientInverseStrip S) _ cq ort det spin pole phys read obs⟩
end
end Ericksen.Plane.Dilation
