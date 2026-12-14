import Ericksen.CylinderRadialSpeedResponse

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Compatibility Matrix

/-- The angular diagonal and its normalized axial derivative have respective
radial weights −2 and −1 on the entire physical tangent. -/
theorem angular_reading_weights {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l a b h c : ℝ} {o} (mem : o∈actualLocus d G H k l)
    (block : cylindricalMatrix d G o=mixedStrainBlock a b h c)
    (rf : stateField d G 0 o=0) (zf : stateField d G 1 o=0) (nb : b≠0) (nc : c≠0) :
    let A := physicalOperator pos inj G H k l o 0 rf
    let V := observedDifferential d G H k l o
    ∀ u,V (A u) 0= -2*V u 0 ∧ V (A u) 1= -V u 1 := by
  intro A V
  let B := physicalOperator pos inj G H k l o 1 zf
  let C := observation d G 0
  have aC := observation_analytic d G 0 o
  have rC := lieReading_analytic aC (state_field_analytic d G 0 o)
  have first (u) : V (A u) 0= -2*V u 0 := by
    have eq := mixed_first_radial_residual pos inj mem block rf zf nb nc 0 u
    change fderiv ℝ (fun x => lieReading C (stateField d G 0) x+2*C x) o u.val=0 at eq
    rw [(rC.differentiableAt.hasFDerivAt.add (aC.differentiableAt.hasFDerivAt.const_mul 2)).fderiv] at eq
    change fderiv ℝ (lieReading C (stateField d G 0)) o u.val+2*fderiv ℝ C o u.val=0 at eq
    rw [fixed_lie_derivative aC (state_field_analytic d G 0 o).differentiableAt rf] at eq
    change fderiv ℝ C o (fderiv ℝ (stateField d G 0) o u.val)= -2*fderiv ℝ C o u.val
    linarith
  have zC (u) : V u 1=V (B u) 0 :=
    fixed_lie_derivative aC (state_field_analytic d G 1 o).differentiableAt zf _
  intro u; refine ⟨first u,?_⟩
  have br := congrArg (fun v => V v 0) (physical_operator_bracket pos inj G H k l o rf zf u)
  change V (B (A u)-A (B u)) 0=V (B u) 0 at br
  rw [map_sub] at br
  change V (B (A u)) 0-V (A (B u)) 0=V (B u) 0 at br
  rw [first] at br
  rw [zC (A u),zC u]; linarith

/-- At the common stationary block the first two archived radial residuals
vanish, with arbitrary remaining mode parameter K. -/
theorem angular_response_residuals {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l a b h c : ℝ} {o} (mem : o∈actualLocus d G H k l)
    (block : cylindricalMatrix d G o=mixedStrainBlock a b h c)
    (rf : stateField d G 0 o=0) (zf : stateField d G 1 o=0) (nb : b≠0) (nc : c≠0)
    (K : ℝ) (u : idealTangent (actualLocus d G H k l) o) :
    fderiv ℝ (radialResidual d G K 0) o u.val=0 ∧ fderiv ℝ (radialResidual d G K 1) o u.val=0 := by
  refine ⟨mixed_first_radial_residual pos inj mem block rf zf nb nc K u,?_⟩
  let O := observation d G 1
  have aO := observation_analytic d G 1 o
  have ar := lieReading_analytic aO (state_field_analytic d G 0 o)
  change fderiv ℝ (fun x => lieReading O (stateField d G 0) x+O x) o u.val=0
  rw [(ar.differentiableAt.hasFDerivAt.add aO.differentiableAt.hasFDerivAt).fderiv]
  change fderiv ℝ (lieReading O (stateField d G 0)) o u.val+fderiv ℝ O o u.val=0
  rw [fixed_lie_derivative aO (state_field_analytic d G 0 o).differentiableAt rf]
  exact eq_neg_iff_add_eq_zero.mp (angular_reading_weights pos inj mem block rf zf nb nc u).2

/-- The measured strain is positive in every marked coordinate direction on
the physical simple-spectrum locus. This supplies the nonzero diagonal bounds. -/
theorem physical_strain_diagonal_pos {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l : ℝ} {p} (mem : p∈actualLocus d G H k l) (i : Fin 3) :
    0<cylindricalMatrix d G p i i := by
  let Q := directionMatrix G p
  have un := mul_eq_one_comm.mp (physical_direction_matrix pos inj mem)
  have row : Q i≠0 := by
    intro eq
    have h := congrArg (fun M : Mat => M i i) un
    change (∑ j,Q i j*Q i j)=(1:Mat) i i at h
    simp [eq] at h
  obtain ⟨j,hj⟩ := Function.ne_iff.mp row
  change Q i j≠0 at hj
  rw [show cylindricalMatrix d G p=_ from strain_factor d G p]
  change 0<(Q*diagonal d*Q.transpose) i i
  rw [mul_apply]; simp only [mul_diagonal,transpose_apply]
  apply Finset.sum_pos'
  · intro k _; nlinarith [mul_nonneg (sq_nonneg (Q i k)) (pos k).le]
  · exact ⟨j,Finset.mem_univ j,by nlinarith [mul_pos (sq_pos_of_ne_zero hj) (pos j)]⟩

end
end Ericksen.Plane.CylinderModes
