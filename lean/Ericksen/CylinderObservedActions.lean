import Ericksen.MixedCylinderShear

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Compatibility Matrix

/-- The last archived radial differential vanishes. Its coefficient is independent of K. -/
theorem mixed_fourth_radial_residual {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l a b h c : ℝ} {o} (mem : o∈actualLocus d G H k l) (block : cylindricalMatrix d G o=mixedStrainBlock a b h c)
    (mix : h≠0) (rf : stateField d G 0 o=0) (zf : stateField d G 1 o=0)
    (K : ℝ) (u : idealTangent (actualLocus d G H k l) o) :
    fderiv ℝ (radialResidual d G K 3) o u.val=0 := by
  let O := observation d G
  let A := physicalOperator pos inj G H k l o 0 rf
  have ao (i : Fin 5) := observation_analytic d G i o
  have reg := (state_field_analytic d G 0 o).differentiableAt
  change fderiv ℝ (fun x => lieReading (O 4) (stateField d G 0) x-O 3 x) o u.val=0
  rw [((lieReading_analytic (ao 4) (state_field_analytic d G 0 o)).differentiableAt.hasFDerivAt.sub
    (ao 3).differentiableAt.hasFDerivAt).fderiv,ContinuousLinearMap.sub_apply,fixed_lie_derivative (ao 4) reg rf]
  change fderiv ℝ (lieReading (O 3) (stateField d G 0)) o (A u).val-fderiv ℝ (O 3) o u.val=0
  rw [fixed_lie_derivative (ao 3) reg rf]
  exact sub_eq_zero.mpr (mixed_radial_shear_square pos inj mem block mix rf zf u)

/-- The complete five-component radial response at an actual stationary mixed
block, on every ideal-tangent vector and at the geometrically determined K. -/
theorem mixed_observed_radial {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l a b h c : ℝ} {o} (mem : o∈actualLocus d G H k l) (block : cylindricalMatrix d G o=mixedStrainBlock a b h c)
    (mix : h≠0) (rf : stateField d G 0 o=0) (zf : stateField d G 1 o=0)
    (u : idealTangent (actualLocus d G H k l) o) :
    let A := physicalOperator pos inj G H k l o 0 rf
    let V := observedDifferential d G H k l o
    V (A u)=responseGenerator (angularResponseFactor a b h) (V u) := by
  intro A V
  let K := angularResponseFactor a b h
  have diag (i : Fin 3) : 0<mixedStrainBlock a b h c i i := by rw [←block]; exact physical_strain_diagonal_pos pos inj mem i
  apply (radial_tests_iff pos inj G H k l K o rf u).1
  intro i; fin_cases i
  · exact (angular_response_residuals pos inj mem block rf zf (diag 1).ne' (diag 2).ne' K u).1
  · exact (angular_response_residuals pos inj mem block rf zf (diag 1).ne' (diag 2).ne' K u).2
  · exact mixed_third_radial_residual pos inj mem block mix (diag 1).ne' rf zf u
  · exact mixed_fourth_radial_residual pos inj mem block mix rf zf K u

/-- All but one component of the axial response are determined; multiplying
the remaining component by the calibrated phase coefficient always gives zero. -/
theorem mixed_observed_axial {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l a b h c : ℝ} {o} (mem : o∈actualLocus d G H k l) (block : cylindricalMatrix d G o=mixedStrainBlock a b h c)
    (mix : h≠0) (rf : stateField d G 0 o=0) (zf : stateField d G 1 o=0)
    (u : idealTangent (actualLocus d G H k l) o) :
    let B := physicalOperator pos inj G H k l o 1 zf
    let V := observedDifferential d G H k l o
    V (B u) 0=V u 1 ∧ angularResponseFactor a b h*V (B u) 1=0 ∧
      V (B u) 2=0 ∧ V (B u) 3=0 ∧ V (B u) 4=0 := by
  intro B V
  let A := physicalOperator pos inj G H k l o 0 rf
  let K := angularResponseFactor a b h
  have radial := mixed_observed_radial pos inj mem block mix rf zf
  have shear (v) : V (B v) 2=0 ∧ V (B v) 3=0 := mixed_axial_shears pos inj mem block mix rf zf v
  have br (i : Fin 5) : V (B (A u)) i-V (A (B u)) i=V (B u) i := by
    have eq := congrArg (fun v => V v i) (physical_operator_bracket pos inj G H k l o rf zf u)
    change V (B (A u)-A (B u)) i=_ at eq
    rw [map_sub] at eq; exact eq
  have e2 := br 2
  have e3 := br 3
  have ra (i : Fin 5) : V (A (B u)) i=responseGenerator K (V (B u)) i := congrFun (radial (B u)) i
  rw [ra,(shear (A u)).1,(shear u).1] at e2
  rw [ra,(shear (A u)).2,(shear u).2] at e3
  change 0-(V (B u) 2-K*V (B u) 1)=0 at e2
  change 0-V (B u) 4=0 at e3
  rw [(shear u).1] at e2
  exact ⟨(fixed_lie_derivative (observation_analytic d G 0 o) (state_field_analytic d G 1 o).differentiableAt zf u.val).symm,
    by linarith, (shear u).1,(shear u).2,by linarith⟩

/-- With nonzero calibrated phase coefficient the observed axial action is
the single step from the second reading to the first, even before visibility. -/
theorem nonzero_phase_axial_action {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l a b h c : ℝ} {o} (mem : o∈actualLocus d G H k l) (block : cylindricalMatrix d G o=mixedStrainBlock a b h c)
    (mix : h≠0) (phase : angularResponseFactor a b h≠0) (rf : stateField d G 0 o=0) (zf : stateField d G 1 o=0)
    (u : idealTangent (actualLocus d G H k l) o) :
    let B := physicalOperator pos inj G H k l o 1 zf
    let V := observedDifferential d G H k l o
    V (B u)=![V u 1,0,0,0,0] := by
  obtain ⟨one,two,three,four,five⟩ := mixed_observed_axial pos inj mem block mix rf zf u
  funext i; fin_cases i
  exacts [one,(mul_eq_zero.mp two).resolve_left phase,three,four,five]

end
end Ericksen.Plane.CylinderModes
