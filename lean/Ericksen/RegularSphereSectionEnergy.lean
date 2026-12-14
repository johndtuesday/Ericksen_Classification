import Ericksen.RegularSectionStress

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes MeasureTheory

/-- The vector shell profile of a development equals the original profile
as a function of both angular variables if the placements agree at all
Cartesian unit marks. Thus the angular derivatives in the energy agree. -/
theorem vector_profile_of_unit_agreement (A F : V→V) (q p : V) (U : Mat) (ou : U.transpose*U=1)
    (agree : ∀ a,a≠q → centeredLogRadius q a=0 → A a=F a) :
    vectorShellProfile A q p U=vectorShellProfile F q p U := by
  funext s t
  obtain ⟨na,ua⟩:=unit_mark_zero_time q U ou (s,t)
  exact congrArg (fun v=>v-p) (agree _ na ua)

/-- Global dilation matching of the constructed development transfers to
a full Cartesian neighborhood of every unit mark of the supplied placement. -/
theorem unit_dilation_on_original_germs (A F : V→V) (q p : V)
    (agree : ∀ a,a≠q → centeredLogRadius q a=0 → A =ᶠ[𝓝 a] F)
    (dil : ∀ z,z≠q → fderiv ℝ A z (z-q)=A z-p) :
    ∀ a,a≠q → centeredLogRadius q a=0 → ∀ᶠ z in 𝓝 a,fderiv ℝ F z (z-q)=F z-p := by
  intro a na ua
  filter_upwards [(agree a na ua).eventuallyEq_nhds,eventually_ne_nhds na] with z eq nz
  rw [←eq.fderiv_eq (𝕜:=ℝ),←eq.self_of_nhds,dil z nz]

/-- The regular-sphere energy theorem from unit-section Cartesian data.
The development, its global inverse, the pressure drift and the inverse
quotient are derived. Either nonpositive target reading gives radial
matching everywhere for the extension and on every original unit germ. -/
theorem regular_energy_from_section (F : V→V) (P : V→ℝ) (Y D : Generator 1) (q p : V) (U T : Mat) (g c : ℝ)
    (cy : Y.field q=0) (cd : D.field p=0) (ou : U.transpose*U=1) (du : U.det=1)
    (ot : T.transpose*T=1) (dt : T.det=1) (sg : Y.spin=g • U.mulVec (basisVector 2)) (sc : D.spin=c • T.mulVec (basisVector 2))
    (data : unitSpherePlacement F Y D q) (trace : unitSphereTraceData F P q) :
    let A:=unitSphereDevelopment F Y D q p;let G:=puncturedPlacementInverse A q
    let u:=inverseRadiusProfile G q p T
    let m:=fun z : ℝ×ℝ=>angularMismatch D g (vectorShellProfile F q p U) z.1 z.2
    let E:=roundAreaIntegral fun z=>dot (m z) (m z)
    ∃ k : ℝ,let B:=unitSpherePressure P Y q k;let h:=inversePressureProfile G B p T
      let C₁:=roundAreaIntegral fun b=>h b*azimuthDerivative c u b*Real.exp (-3*u b)
      let C₂:=(1/3)*roundAreaIntegral fun b=>Real.exp (-3*u b)*azimuthDerivative c h b
      puncturedPressureSlope B Y q k ∧ (∀ a,a≠q → centeredLogRadius q a=0 → B =ᶠ[𝓝 a] P) ∧
      E=C₁ ∧ E=C₂ ∧ ((C₁≤0 ∨ C₂≤0) →
        (∀ z,z≠q → fderiv ℝ A z (z-q)=A z-p) ∧
        ∀ a,a≠q → centeredLogRadius q a=0 → ∀ᶠ z in 𝓝 a,fderiv ℝ F z (z-q)=F z-p) := by
  intro A G u m E
  obtain ⟨placement,agree⟩:=single_sheet_unit_development F Y D q p U T g c cy cd ou du ot dt sg sc data
  obtain ⟨k,press,bp,stress⟩:=developed_section_pressure_inputs F P Y D q p U cy cd ou data trace
  let B:=unitSpherePressure P Y q k
  have profile:=vector_profile_of_unit_agreement A F q p U ou (fun a na ua=>(agree a na ua).self_of_nhds)
  have energy:=punctured_sphere_pressure_energy A B Y D q p U T g c k cy cd ou du ot dt sg sc placement press stress
  dsimp only at energy
  rw [profile] at energy
  refine ⟨k,press,bp,energy.1,energy.2,?_⟩
  intro sign
  have sgn : roundAreaIntegral (fun b=>inversePressureProfile G B p T b*azimuthDerivative c u b*Real.exp (-3*u b))≤0 ∨ roundAreaIntegral (fun b=>Real.exp (-3*u b)*azimuthDerivative c (inversePressureProfile G B p T) b)≤0:=by
    rcases sign with h|h
    · exact Or.inl h
    · right;exact nonpos_of_mul_nonpos_right h (by norm_num : (0:ℝ)<1/3)
  have dil:=punctured_nonpositive_pure_dilation A B Y D q p U T g c k cy cd ou du ot dt sg sc placement press stress sgn
  exact ⟨dil,unit_dilation_on_original_germs A F q p agree dil⟩

end
end Ericksen.Plane.Dilation
