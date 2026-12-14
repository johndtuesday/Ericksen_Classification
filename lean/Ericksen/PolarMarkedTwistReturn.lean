import Ericksen.PolarReciprocalLabel
namespace Ericksen.Plane.Dilation
noncomputable section
open Filter Set Topology Local Cartesian Phase Frame Compatibility Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair
open private Ericksen.Plane.Meridian.column_inner from Ericksen.OrbitPlaneTwist

/-- Each original principal column pulls back by the same orthogonal change of ruler. -/
theorem pole_rotor_column (U : Mat) (A : V→Mat) (i : Fin 3) :
    principalColumn (fun y=>U.transpose*A (U.mulVec y)) i=rotorField U (principalColumn A i) := by
  funext y k;simp [principalColumn_apply,rotorField,mul_apply,mulVec,dotProduct]

/-- The signed principal twist is invariant when both axes and bracket directions
are transported through an orthogonal change of Cartesian coordinates. -/
theorem pole_rotor_twist (U : Mat) (ort : U.transpose*U=1) (A : V→Mat) (x : V)
    (reg : ∀ i,DifferentiableAt ℝ (principalColumn A i) (U.mulVec x)) (j : Fin 3) :
    principalTwist (fun y=>U.transpose*A (U.mulVec y)) j x=principalTwist A j (U.mulVec x) := by
  simp only [principalTwist,pole_rotor_column,rotor_field_bracket U ort _ _ _ (reg _) (reg _)]
  change dotProduct (U.transpose.mulVec _) (U.transpose.mulVec _)=_
  rw [dotProduct_mulVec,←mulVec_transpose,transpose_transpose,mulVec_mulVec,mul_eq_one_comm.mp ort,one_mulVec];rfl

/-- Vanishing of the helicity of the reciprocal director forces the original signed
Frobenius coefficient with the same label to vanish at the physical mark. -/
theorem pole_return_inverse_twist {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (f : BasedFrame d) (a : BasedFrame (fun i=>(d i)⁻¹)) (U : Mat) (ort : U.transpose*U=1)
    (mark : U.mulVec a.chart.base.coords=f.point)
    (eq : placed a.chart =ᶠ[𝓝 a.chart.base.coords] inverseCoord f.chart ∘ U.mulVec) (j : Fin 3)
    (van : directorHelicity (poleDirector a j) a.chart.base.coords=0) : principalTwist f.axes j f.point=0 := by
  let x:=a.chart.base.coords
  let A:=fun y=>U.transpose*f.axes (U.mulVec y)
  have reg (i) : DifferentiableAt ℝ (principalColumn f.axes i) (U.mulVec x):=mark.symm ▸
    (physical_column_analytic f (isolated_both_rulers pos inj).1 pos inj i).differentiableAt
  have regA (i) : DifferentiableAt ℝ (principalColumn A i) x:=by
    rw [show principalColumn A i=rotorField U (principalColumn f.axes i) from pole_rotor_column ..]
    exact (Cartesian.linear U.transpose).differentiableAt.comp x ((reg i).comp x (Cartesian.linear U).differentiableAt)
  have ct : Tendsto U.mulVec (𝓝 x) (𝓝 f.point):=mark ▸ (Cartesian.linear U).continuous.continuousAt.tendsto
  have orth : ∀ᶠ y in 𝓝 x,(A y).transpose*A y=1:=by
    filter_upwards [ct.eventually f.frame] with y hy
    simp only [A,transpose_mul,transpose_transpose,Matrix.mul_assoc,←Matrix.mul_assoc U U.transpose,
      mul_eq_one_comm.mp ort,one_mul,hy.2.1]
  have unit : dot (principalColumn A j x) (principalColumn A j x)=1:=by
    simpa using Ericksen.Plane.Meridian.column_inner orth.self_of_nhds j j
  have dyad:=pole_rotated_inverse_dyad pos inj f a U ort mark eq j
  rw [←pole_rotor_column] at dyad
  have hel:=pole_helicity_of_projector_germ dyad (regA j) unit
  have orig:=(pole_based_projector_helicity_germ (fun i=>inv_pos.mpr (pos i)) (fun _ _ h=>inj (inv_injective h)) a j).self_of_nhds
  have hj : directorHelicity (principalColumn A j) x=0:=hel.symm.trans (orig.trans van)
  rw [←mark,←pole_rotor_twist U ort f.axes x reg,principal_twist_helicity orth regA,hj,mul_zero,neg_zero]

/-- The label propagated on the lifted tube returns to every represented unit-shell
germ of this section, including the original marked representative. -/
theorem pole_unit_return {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d) {D Y : Generator 1}
    {U : Mat} (ort : U.transpose*U=1) {S : C(shellStrip,realizedSphereInverses d D Y)}
    (track : ∀ z,inverseSphereProjection d D Y (S z)=angularSphereMap U ort z.val)
    {c q w} (g : DevelopedPolarFamily (fun i=>(d i)⁻¹) c q U w (ambientInverseStrip S))
    (z : shellStrip) (f : BasedFrame d) (rep : realizesSphereInverse D Y (S z).val f) (j : Fin 3)
    (van : ∀ x : V,0<x 0 → poleRadiusHelicity g j x=0) : principalTwist f.axes j f.point=0 := by
  obtain ⟨mk,eq⟩:=pole_unit_inverse_placement ort track g z f rep
  apply pole_return_inverse_twist pos inj f _ U ort mk eq
  exact van ![Real.sin z.val.1,z.val.2,Real.cos z.val.1] (Real.sin_pos_of_pos_of_lt_pi z.property.1.1 z.property.1.2)

/-- At a unit spatial mark off the rotation axis, a matched unit-rate pair forces
a zero original principal twist, without a dimension hypothesis. -/
theorem normalized_rotating_mark_exclusion {d : V} (pos : ∀ j,0<d j) (inj : Function.Injective d)
    (D Y : Generator 1) (q : V) (cd : D.field q=0) (cy : Y.field 0=0) (f : BasedFrame d)
    (unit : dot f.point f.point=1) (off : Y.rotation f.point≠0)
    (law : ∀ᶠ y in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) y (D.field y)=Y.field (placed f.chart y)) :
    ∃ j,principalTwist f.axes j f.point=0 := by
  by_contra! tw
  obtain ⟨U,w,b,ort,S,e,p,det,pw,spin,rep,track,pole,bad,ch,g,H,E,i,s,δ,B,iso,rates,j,hj,line,lines,zero⟩:=
    marked_open_tube_vanishing pos inj D Y q cd cy f unit off law tw
  exact tw j (pole_unit_return pos inj ort track g b f rep j
    (pole_vanishing_propagates g (fun k=>inv_pos.mpr (pos k)) (fun _ _ h=>inj (inv_injective h)) zero))
end
end Ericksen.Plane.Dilation
