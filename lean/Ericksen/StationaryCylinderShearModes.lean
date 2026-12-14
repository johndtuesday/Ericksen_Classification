import Ericksen.CylinderPressureShears

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix ScrewExterior Compatibility

/-- At a diagonal actual pure cylinder the radial and axial principal entries are distinct. -/
theorem diagonal_cylinder_radial_axial_gap {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l a b c : ℝ} {v} (mem : v∈actualLocus d G H k l)
    (block : cylindricalMatrix d G v=mixedStrainBlock a b 0 c) : a≠c := by
  rintro rfl
  have root (i : Fin 3) : d i=a ∨ d i=b := by
    have eq := frame_pencil_det _ d (physical_direction_matrix pos inj mem) (d i)
    rw [←show cylindricalMatrix d G v=_ from strain_factor d G v,block] at eq
    have zero : (∏ j,(d j-d i))=0 := Finset.prod_eq_zero (f:=fun j=>d j-d i) (Finset.mem_univ i) (sub_self _)
    rw [zero] at eq
    have p : (a-d i)*(b-d i)*(a-d i)=0 := by simpa [mixedStrainBlock,det_fin_three,one_apply,mul_assoc] using eq
    exact (mul_eq_zero.mp p).elim (fun h=>(mul_eq_zero.mp h).imp (fun e=>(sub_eq_zero.mp e).symm) (fun e=>(sub_eq_zero.mp e).symm)) (fun e=>.inl (sub_eq_zero.mp e).symm)
  have ab := inj.ne (show (0:Fin 3)≠1 by decide)
  have bc := inj.ne (show (1:Fin 3)≠2 by decide)
  have ac := inj.ne (show (0:Fin 3)≠2 by decide)
  rcases root 0 with q|q <;> rcases root 1 with t|t <;> rcases root 2 with z|z <;> first | exact (ab (q.trans t.symm)).elim | exact (bc (t.trans z.symm)).elim | exact (ac (q.trans z.symm)).elim

/-- At either pressure the radial-angular strain variation has weight minus two, and every axial derivative of angular-axial shear vanishes. At nonzero base shear the radial-axial shear has zero axial derivative as well. -/
theorem pitched_shear_modes {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l a b h c : ℝ} {v} (mem : v∈actualLocus d G H k l) (i : Fin 3)
    (cal : readCartesianState d G v=unitScrewThirdJet (screwLimitBlock d G H k i))
    (block : cylindricalMatrix d G v=mixedStrainBlock a b h c)
    (rf : screwStateField d G 0 (pureCoreInclusion v)=0) (zf : screwStateField d G 1 (pureCoreInclusion v)=0)
    (u : idealTangent (screwLocus d G H k l) (pureCoreInclusion v)) :
    let o := pureCoreInclusion v
    let A := pitchedOperator pos inj G H k l o 0 rf
    let B := pitchedOperator pos inj G H k l o 1 zf
    let X := fun (w : idealTangent (screwLocus d G H k l) o)=>matrixVariation (screwTensorReading d G 1) o w.val
    X (A u) 0 1= -2*X u 0 1 ∧ X (B u) 1 2=0 ∧ (h≠0 → X (B u) 0 2=0) := by
  intro o A B X
  obtain ⟨f,g⟩ := calibrated_pressure_shears pos inj mem i cal block rf zf u
  change X (A u) 0 1+2*X u 0 1+X (B u) 1 2=0 at f
  change h*X (B u) 0 2=(a-c)*X (B u) 1 2 at g
  by_cases hz : h=0
  · subst h
    have gap := diagonal_cylinder_radial_axial_gap pos inj mem block
    have z := (mul_eq_zero.mp (show (a-c)*X (B u) 1 2=0 by rw [←g,zero_mul])).resolve_left (sub_ne_zero.mpr gap)
    exact ⟨by linarith,z,fun n=>(n rfl).elim⟩
  · have member : o∈screwLocus d G H k l := by change pureCoreInclusion v∈_;rw [pure_core_inclusion_apply];exact pure_state_in_screw_locus mem
    have ratio (w : idealTangent (screwLocus d G H k l) o) : 2*h*X w 0 1=(a-b)*X w 1 1 := by
      obtain ⟨W,sk,eq⟩ := screw_strain_commutator pos inj member w.property
      change X w=_ at eq;rw [show screwTensorReading d G 1 o=_ from (pure_screw_tensor d G v).trans block] at eq
      rw [eq];exact (block_commutator_entries a b h c W sk).2.2.2
    have ne (i : Fin 3) : mixedStrainBlock a b h c i i≠0 := by simpa only [←block] using (physical_strain_diagonal_pos pos inj mem i).ne'
    have speed : X (A u) 1 1= -2*X u 1 1 := by
      rw [show X (A u) 1 1=_ from cylinder_angular_shear_flat d G block _,show X u 1 1=_ from cylinder_angular_shear_flat d G block _]
      exact pitched_speed_weight pos inj mem block rf zf (ne 1) (ne 2) u
    have cross : (2*h)*(X (A u) 0 1+2*X u 0 1)=0 := by linear_combination ratio (A u)+2*ratio u+(a-b)*speed
    have rr := (mul_eq_zero.mp cross).resolve_left (mul_ne_zero (by norm_num) hz)
    have tz : X (B u) 1 2=0 := by linarith
    rw [tz,mul_zero] at g
    exact ⟨by linarith,tz,fun _=>(mul_eq_zero.mp g).resolve_left hz⟩
end
end Ericksen.Plane.CylinderModes
