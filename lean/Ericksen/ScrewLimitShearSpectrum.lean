import Ericksen.ScrewLimitCandidates

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix Meridian Compatibility

/-- The measured signed shear of a physical cylinder obeys the complementary
quadratic law in its actual radial-angular ruler, including at either endpoint. -/
theorem witnessed_screw_complementary_shear {d : V} (pos : ∀ j,0<d j) (inj : Function.Injective d)
    {G H k l x} (w : cylinderWitnessMark d G H k l x)
    (i j n : Fin 3) (ij : i≠j) (in_ : i≠n) (jn : j≠n)
    (axial : cylindricalMatrix d G x 2 2=d i) :
    let C := cylindricalMatrix d G x
    (C 0 1)^2=(C 1 1-d j)*(d n-C 1 1) := by
  intro C
  have shape := (witnessed_cylinder_pressure_data pos inj w).1
  change C=mixedStrainBlock (C 0 0) (C 1 1) (C 0 1) (C 2 2) at shape
  have frame : C=BlockStress.conjugate (directionMatrix G x) (diagonal d) := strain_factor ..
  have orth := physical_direction_matrix pos inj (witnessedMark_actual w)
  apply planar_shear_from_pencil (d i) (C 0 0) (C 1 1) (C 0 1)
  intro μ
  have all : ({i,j,n} : Finset (Fin 3))=Finset.univ := (Finset.card_eq_iff_eq_univ _).mp (by simp [ij,in_,jn])
  have prod : (∏ a,(d a-μ))=(d i-μ)*((d j-μ)*(d n-μ)) := by rw [←all];simp [ij,in_,jn]
  rw [←prod,←frame_pencil_det _ d orth,←frame]
  conv_lhs => rw [shape]
  change C 2 2=d i at axial
  simp [mixedStrainBlock,det_fin_three,one_apply,axial]
  ring

/-- The physical angular diagonal lies between the two complementary
squared stretches when the remaining labels are put in increasing order. -/
theorem witnessed_screw_angular_interval {d : V} (pos : ∀ j,0<d j) (inj : Function.Injective d)
    {G H k l x} (w : cylinderWitnessMark d G H k l x)
    (i j n : Fin 3) (ij : i≠j) (in_ : i≠n) (jn : j≠n) (order : d j≤d n)
    (axial : cylindricalMatrix d G x 2 2=d i) :
    cylindricalMatrix d G x 1 1 ∈ Icc (d j) (d n) := by
  have sq := witnessed_screw_complementary_shear pos inj w i j n ij in_ jn axial
  dsimp only at sq
  let β := cylindricalMatrix d G x 1 1
  have ge : 0≤(β-d j)*(d n-β) := sq ▸ sq_nonneg _
  constructor
  · by_contra! h
    exact (not_lt_of_ge ge) (mul_neg_of_neg_of_pos (sub_neg.mpr h) (sub_pos.mpr (h.trans_le order)))
  · by_contra! h
    exact (not_lt_of_ge ge) (mul_neg_of_pos_of_neg (sub_pos.mpr (order.trans_lt h)) (sub_neg.mpr h))

/-- At zero forward slope the spin ratio divided by the square root of its
axial squared stretch equals a distinct complementary squared stretch. In
particular the admissible rates remain spectrally restricted at zero pressure. -/
theorem zero_pressure_screw_limit_rate {d : V} (pos : ∀ j,0<d j) (inj : Function.Injective d)
    {G H l x} (w : cylinderWitnessMark d G H 0 l x) :
    l=0 ∧ ∃ i j : Fin 3,i≠j ∧ cylindricalMatrix d G x 2 2=d i ∧
      (Real.sqrt H/Real.sqrt G)/Real.sqrt (d i)=d j := by
  obtain ⟨i,axis,β⟩ := witnessed_cylinder_angular_calibration pos inj w
  obtain ⟨_,press,minus⟩ := witnessed_cylinder_pressure_data pos inj w
  refine ⟨by simpa using minus,?_⟩
  let a := i+1
  let b := i+2
  have ia : i≠a := by fin_cases i <;> decide
  have ib : i≠b := by fin_cases i <;> decide
  have ab : a≠b := by fin_cases i <;> decide
  have sq := witnessed_screw_complementary_shear pos inj w i a b ia ib ab axis
  dsimp only at sq
  have Gpos : 0<G := by
    obtain ⟨f,s,t,r,_,ns,_,sg,_⟩ := w
    rw [←sg]
    exact lt_of_le_of_ne (Finset.sum_nonneg fun j _ => mul_self_nonneg (s.spin j))
      (fun e => ns (dotProduct_self_eq_zero.mp e.symm))
  have shear : cylindricalMatrix d G x 0 1=0 := by
    obtain e := (mul_eq_zero.mp press.symm).resolve_left (Real.sqrt_pos.mpr Gpos).ne'
    linarith
  rw [shear,zero_pow (by decide : 2≠0)] at sq
  rcases mul_eq_zero.mp sq.symm with hz|hz
  · exact ⟨i,a,ia,axis,β.symm.trans (sub_eq_zero.mp hz)⟩
  · exact ⟨i,b,ib,axis,β.symm.trans (sub_eq_zero.mp hz).symm⟩

end
end Ericksen.Plane.CylinderModes
