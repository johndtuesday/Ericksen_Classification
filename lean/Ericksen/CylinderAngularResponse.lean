import Ericksen.PhysicalAngularClosure

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Compatibility Matrix

/-- The phase coefficient in terms of the radial, angular and mixed entries
of the base strain. It uses the signed nonzero radial-angular shear. -/
def angularResponseFactor (a b h : ℝ) := h/b-(a-b)/(2*h)

/-- Substitution of the mixed-cylinder parameters gives the coefficient K printed in H.8.2. -/
theorem angular_factor_calibration (α β p : ℝ) (ang : β≠0) (mix : p≠0) :
    angularResponseFactor (α+β*p^2) β (β*p)=(β*(1+p^2)-α)/(2*β*p) := by
  unfold angularResponseFactor; field_simp [ang,mix]; ring

/-- Spectral rotation of the mixed block fixes both variations of the physical
angular covector in terms of the two strain variations displayed here. -/
theorem mixed_phase_variations {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l a b h c : ℝ} {o} (mem : o∈actualLocus d G H k l) (block : cylindricalMatrix d G o=mixedStrainBlock a b h c)
    (mixed : h≠0) (nb : b≠0) (u : idealTangent (actualLocus d G H k l) o) :
    b*fderiv ℝ (relativeAngle d G 1) o u.val=observedDifferential d G H k l o u 2 ∧
    b*fderiv ℝ (relativeAngle d G 0) o u.val= -angularResponseFactor a b h*observedDifferential d G H k l o u 0 := by
  let T := stateStrain d G
  let U := matrixVariation (tensorValue d G) o u.val
  have val (i j : Fin 3) : T i j o=mixedStrainBlock a b h c i j := congrArg (fun N : Mat => N i j) block
  have shear : T 1 0 o=h := val 1 0
  have β : T 1 1 o=b := val 1 1
  have zero : T 1 2 o=0 := val 1 2
  have dT (i j : Fin 3) : DifferentiableAt ℝ (T i j) o := (scalar_poly_analytic _ _).differentiableAt
  have der (i : Fin 2) : fderiv ℝ (relativeAngle d G i) o u.val =
      (U 1 (meridianAxis i)*b-T 1 (meridianAxis i) o*U 1 1)/b^2 := by
    rw [←β]; exact ratio_differential (T 1 _) (T 1 1) _ _ (dT _ _) (dT _ _) (β ▸ nb)
  obtain ⟨W,sk,comm⟩ := physical_strain_commutator pos inj mem u.property
  rw [block] at comm
  obtain ⟨sym,_,_,cross⟩ := block_commutator_entries a b h c W sk
  rw [←comm] at sym cross
  have swap : U 1 0=U 0 1 := congrArg (fun N : Mat => N 0 1) sym
  change 2*h*U 0 1=(a-b)*U 1 1 at cross
  change b*_=U 1 2 ∧ b*_= -angularResponseFactor a b h*U 1 1
  rw [der,der]
  change b*((U 1 2*b-T 1 2 o*U 1 1)/b^2)=_ ∧ b*((U 1 0*b-T 1 0 o*U 1 1)/b^2)=_
  rw [zero,shear,swap]
  constructor
  · field_simp [nb]; ring
  · unfold angularResponseFactor
    field_simp [nb,mixed]
    linear_combination b^3*cross

/-- At a stationary mixed cylinder the actual angular closure supplies the
third archived radial-response equation, with the geometrically calibrated K. -/
theorem mixed_third_radial_residual {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l a b h c : ℝ} {o} (mem : o∈actualLocus d G H k l) (block : cylindricalMatrix d G o=mixedStrainBlock a b h c)
    (mixed : h≠0) (nb : b≠0) (rf : stateField d G 0 o=0) (zf : stateField d G 1 o=0)
    (u : idealTangent (actualLocus d G H k l) o) :
    fderiv ℝ (radialResidual d G (angularResponseFactor a b h) 2) o u.val=0 := by
  let ψ := relativeAngle d G
  let A := physicalOperator pos inj G H k l o 0 rf
  let B := physicalOperator pos inj G H k l o 1 zf
  let V := observedDifferential d G H k l o
  let K := angularResponseFactor a b h
  have nz : stateStrain d G 1 1 o≠0 := (physical_strain_diagonal_pos pos inj mem 1).ne'
  have aψ (i : Fin 2) := relative_angle_analytic d G i nz
  have ar := lieReading_analytic (aψ 1) (state_field_analytic d G 0 o)
  have az := lieReading_analytic (aψ 0) (state_field_analytic d G 1 o)
  have eq : (fun x => lieReading (ψ 1) (stateField d G 0) x-lieReading (ψ 0) (stateField d G 1) x)
      =ᶠ[𝓝[actualLocus d G H k l] o] ψ 1 := by
    filter_upwards [self_mem_nhdsWithin] with x hx; exact actual_angular_closure pos inj hx
  have dz := scalar_tangent_identity u.property (ar.sub az) (aψ 1) eq
  change fderiv ℝ (fun x => lieReading (ψ 1) (stateField d G 0) x-lieReading (ψ 0) (stateField d G 1) x) o u.val=_ at dz
  rw [(ar.differentiableAt.hasFDerivAt.sub az.differentiableAt.hasFDerivAt).fderiv,
    ContinuousLinearMap.sub_apply,fixed_lie_derivative (aψ 1) (state_field_analytic d G 0 o).differentiableAt rf,
    fixed_lie_derivative (aψ 0) (state_field_analytic d G 1 o).differentiableAt zf] at dz
  change fderiv ℝ (ψ 1) o (A u).val-fderiv ℝ (ψ 0) o (B u).val=fderiv ℝ (ψ 1) o u.val at dz
  have ax := (mixed_phase_variations pos inj mem block mixed nb (A u)).1
  have bz := (mixed_phase_variations pos inj mem block mixed nb (B u)).2
  have lz := (mixed_phase_variations pos inj mem block mixed nb u).1
  have za : V (B u) 0=V u 1 := (fixed_lie_derivative (observation_analytic d G 0 o)
    (state_field_analytic d G 1 o).differentiableAt zf u.val).symm
  let O := observation d G 2
  have ao := observation_analytic d G 2 o
  have dR := lieReading_analytic ao (state_field_analytic d G 0 o)
  change fderiv ℝ (fun x => lieReading O (stateField d G 0) x - O x + K*observation d G 1 x) o u.val=0
  rw [((dR.differentiableAt.hasFDerivAt.sub ao.differentiableAt.hasFDerivAt).add
    ((observation_analytic d G 1 o).differentiableAt.hasFDerivAt.const_mul K)).fderiv]
  change fderiv ℝ (lieReading O (stateField d G 0)) o u.val - V u 2 + K*V u 1=0
  rw [fixed_lie_derivative ao (state_field_analytic d G 0 o).differentiableAt rf]
  change V (A u) 2-V u 2+K*V u 1=0
  rw [←za,←ax,←lz]
  change b*fderiv ℝ (ψ 0) o (B u).val= -K*V (B u) 0 at bz
  linear_combination b*dz+bz

end
end Ericksen.Plane.CylinderModes
