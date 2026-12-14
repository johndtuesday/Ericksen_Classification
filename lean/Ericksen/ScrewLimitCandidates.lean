import Ericksen.CylinderRateCalibration

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix Meridian Compatibility

/-- The radial-angular-axial relative strain prescribed by an axial label
at fixed spectrum, angular speeds and forward slope. -/
def screwLimitBlock (d : V) (G H k : ℝ) (j : Fin 3) : Mat :=
  let β := (Real.sqrt H/Real.sqrt G)/Real.sqrt (d j)
  mixedStrainBlock ((∑ i,d i)-β-d j) β (k/(2*Real.sqrt G)) (d j)

/-- For an actual normalized marked cylinder both the axial and hoop
readings are fixed by the selected axial label and the two spin magnitudes. -/
theorem witnessed_cylinder_angular_calibration {d : V} (pos : ∀ j,0<d j) (inj : Function.Injective d)
    {G H k l x} (w : cylinderWitnessMark d G H k l x) :
    let C := cylindricalMatrix d G x
    ∃ j,C 2 2=d j ∧ C 1 1=(Real.sqrt H/Real.sqrt G)/Real.sqrt (d j) := by
  obtain ⟨f,s,t,r,pr,ns,nt,sg,tg,sp,tp,push,rad,_,_,mark,⟨m⟩⟩ := w
  subst x;subst G;subst H
  obtain ⟨j,hj⟩ := marked_cylinder_axial_stretch f m
  refine ⟨j,?_,?_⟩
  · have h := measured_cylinder_axial_column f m s t pr ns sp pos inj push rad 2
    simpa [hj] using h
  · rw [measured_cylinder_angular_diagonal f m s t pr ns nt sp tp pos inj push rad,
      marked_cylinder_angular_scale,marked_cylinder_rate_ratio f m s t ns inj push,hj,Real.sqrt_sq_eq_abs]

/-- Every actual normalized relative tensor has the trace of the
fixed material spectrum in its orthonormal meridian ruler. -/
theorem actual_meridian_trace {d : V} (pos : ∀ j,0<d j) (inj : Function.Injective d)
    {G H k l x} (w : x∈actualLocus d G H k l) :
    (cylindricalMatrix d G x).trace=∑ i,d i := by
  change Matrix.trace (fun i j => stateStrain d G i j x)=_
  rw [strain_factor]
  exact (OrbitPair.trace_orthogonal _ _ (physical_direction_matrix pos inj w)).trans (by simp [tr])

/-- Every physical cylinder witness produces one of the three displayed
signed strain matrices, and the same label gives the inverse slope. This
covers zero pressure and uses no algebraic dimension bound. -/
theorem witnessed_screw_limit_block {d : V} (pos : ∀ j,0<d j) (inj : Function.Injective d)
    {G H k l x} (w : cylinderWitnessMark d G H k l x) :
    ∃ j,cylindricalMatrix d G x=screwLimitBlock d G H k j ∧ l= -(d j*k) := by
  let C := cylindricalMatrix d G x
  obtain ⟨j,axis,beta⟩ := witnessed_cylinder_angular_calibration pos inj w
  obtain ⟨shape,pressure,inv⟩ := witnessed_cylinder_pressure_data pos inj w
  have Gpos : 0<G := by
    obtain ⟨f,s,t,r,_,ns,_,sg,_⟩ := w
    rw [←sg]
    exact lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (s.spin i))
      (fun e => ns (dotProduct_self_eq_zero.mp e.symm))
  have shear : C 0 1=k/(2*Real.sqrt G) := (eq_div_iff (mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr Gpos).ne')).mpr
    (by change C 0 1*(2*Real.sqrt G)=k; rw [pressure];ring)
  have trace : C 0 0+C 1 1+C 2 2=∑ i,d i := by
    simpa [Matrix.trace,Matrix.diag,Fin.sum_univ_three,C] using actual_meridian_trace pos inj (witnessedMark_actual w)
  have radial : C 0 0=(∑ i,d i)-C 1 1-C 2 2 := by linarith
  change C=mixedStrainBlock (C 0 0) (C 1 1) (C 0 1) (C 2 2) at shape
  change C 1 1=_ at beta;change C 2 2=_ at axis
  refine ⟨j,?_,axis ▸ inv⟩
  change C=_
  calc C = _ := shape
       _ = screwLimitBlock d G H k j := by rw [radial,beta,axis,shear];rfl

/-- At fixed physical angular speeds, force slopes and positive simple
spectrum, at most three signed relative tensors can occur on pure cylinder witnesses. -/
theorem at_most_three_screw_limit_blocks {d : V} (pos : ∀ j,0<d j) (inj : Function.Injective d)
    (G H k l : ℝ) :
    ∃ B : Finset Mat,B.card≤3 ∧ ∀ x,cylinderWitnessMark d G H k l x → cylindricalMatrix d G x∈B := by
  classical
  refine ⟨Finset.univ.image (screwLimitBlock d G H k),Finset.card_image_le.trans (by simp),?_⟩
  intro x hx
  obtain ⟨i,eq,_⟩ := witnessed_screw_limit_block pos inj hx
  exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,eq.symm⟩

/-- At nonzero pressure, any two actual cylinder witnesses with the same
spectrum, spin magnitudes and slopes give exactly the same signed relative tensor. -/
theorem screw_limit_block_unique {d : V} (pos : ∀ j,0<d j) (inj : Function.Injective d)
    {G H k l x y} (nz : k≠0 ∨ l≠0)
    (h : cylinderWitnessMark d G H k l x) (g : cylinderWitnessMark d G H k l y) :
    cylindricalMatrix d G x=cylindricalMatrix d G y := by
  obtain ⟨i,a,ai⟩ := witnessed_screw_limit_block pos inj h
  obtain ⟨j,b,bj⟩ := witnessed_screw_limit_block pos inj g
  have key : k≠0 := by rintro rfl; simp_all
  have ij : i=j := inj (mul_right_cancel₀ key (neg_injective (ai.symm.trans bj)))
  exact a.trans (ij ▸ b.symm)

end
end Ericksen.Plane.CylinderModes
