import Ericksen.PhysicalQuotientCoverage

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes MeasureTheory

/-- The forward angular Jacobian of the physical placement, in the round densities.
The log radius is measured at the image of the source unit mark. -/
theorem forward_round_density (F : V→V) (Y D : Generator 1) (q p : V) (U T : Mat) (g c : ℝ)
    (cy : Y.field q=0) (cd : D.field p=0) (ou : U.transpose*U=1) (du : U.det=1)
    (ot : T.transpose*T=1) (dt : T.det=1) (sg : Y.spin=g • U.mulVec (basisVector 2)) (sc : D.spin=c • T.mulVec (basisVector 2))
    (placement : puncturedVolumePlacement F Y D q p) (b : ℝ×ℝ) :
    let m:=measuredOrbitMap F q p U T c;let ell:=inverseRadiusProfile F p q U
    m b∈openAngularRectangle → DifferentiableAt ℝ m b ∧
    Real.sin (m b).1*(fderiv ℝ m b).det=Real.exp (-3*ell b)*Real.sin b.1 := by
  intro m ell hb
  have rf:=(punctured_inverse_calculus F Y D q p placement).1
  have pt:=placement.2 _ (unit_mark_noncentral q U ou b)
  have df:=pt.1.differentiableAt (by decide)
  have prof:=(punctured_inverse_profiles F (fun _=>0) p q U ou (fun y ny=>⟨(rf y ny).1,(rf y ny).2.1⟩)
    (fun _ _=>contDiffAt_const)).1
  have lift:=measured_quotient_lift F D Y p q T U c g b cd cy ot dt ou du sc sg rf hb
  have dm:=lift.1.differentiableAt (by decide)
  exact ⟨dm,inverse_quotient_area F q p U T g c ell m b du dt (prof.differentiable le_rfl b) dm df
    (chartJac_eq df ▸ pt.2.1) lift.2⟩

/-- Changing an entire target round integral to source labels multiplies by
the inverse cube of the image radius. The two longitude cuts are handled by conull substitution. -/
theorem forward_round_substitution (F : V→V) (Y D : Generator 1) (q p : V) (U T : Mat) (g c : ℝ)
    (cy : Y.field q=0) (cd : D.field p=0) (ou : U.transpose*U=1) (du : U.det=1)
    (ot : T.transpose*T=1) (dt : T.det=1) (sg : Y.spin=g • U.mulVec (basisVector 2)) (sc : D.spin=c • T.mulVec (basisVector 2))
    (placement : puncturedVolumePlacement F Y D q p) (h : ℝ×ℝ→ℝ) :
    let m:=measuredOrbitMap F q p U T c;let ell:=inverseRadiusProfile F p q U
    roundAreaIntegral h=roundAreaIntegral (fun b=>h (m b)*Real.exp (-3*ell b)) := by
  intro m ell
  let G:=puncturedPlacementInverse F q
  obtain ⟨rf,rg,_⟩:=punctured_inverse_calculus F Y D q p placement
  obtain ⟨left,right⟩:=punctured_inverse_values F q p placement.1
  obtain ⟨op,sub,maps,co,onto,inj⟩:=physical_angular_coverage G F D Y p q T U c g cd cy ot dt ou du sc sg rg rf
    (fun y hy=>(right y hy).2) (fun x hx=>(left x hx).2)
  have density:=forward_round_density F Y D q p U T g c cy cd ou du ot dt sg sc placement
  exact round_inverse_substitution ell m _ op.measurableSet sub maps co onto inj
    (fun b hb=>(density b hb.2).1) (fun b hb=>(density b hb.2).2) h _ (fun _ _=>rfl)

/-- On an interior input the reciprocal exponent can agree with the forward Jacobian only at unit image radius. -/
theorem forward_density_sign_test {u s J : ℝ} (hs : 0<s) (law : J=Real.exp (-3*u)*s) :
    J=Real.exp (3*u)*s ↔ u=0 := by
  rw [law];constructor
  · intro h
    have e:=Real.exp_injective (mul_right_cancel₀ hs.ne' h)
    linarith
  · rintro rfl;simp

end
end Ericksen.Plane.Dilation
