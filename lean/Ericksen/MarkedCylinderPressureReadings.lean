import Ericksen.CylinderSignedAxisReading

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Matrix Local Phase Frame Cartesian Compatibility

/-- At a common fixed point, the signed forward and inverse pressure slopes
are twice the source angular speed times the angular-radial stress entry. -/
theorem stationary_meridian_pressure {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l x} (mem : x∈actualLocus d G H k l) (rf : stateField d G 0 x=0) (zf : stateField d G 1 x=0)
    (b : Bool) : Real.sqrt G*(2*jetStress b (cylindricalMatrix d G x) 1 0) = if b then l else k := by
  simpa only [meridianForce,lieReading,rf,zf,map_zero,zero_add,stressConnection,meridianStress,
    Matrix.cons_val_one,Matrix.cons_val_zero,cylindricalMatrix] using actual_meridian_slopes pos inj mem b

/-- A marked logarithmic cylinder has an axial block in the signed meridian
ruler. Its diagonal axial entry is the square of its own axial multiplier. -/
theorem measured_cylinder_strain_block {d : V} (f : BasedFrame d) (m : MarkedCylinder f.chart)
    (s t : Generator 0) {r : ℝ} (pr : 0<r) (ns : s.spin≠0) (pure : dot s.spin s.translation=0)
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (push : forwardMatch f s t)
    (rad : speedSq s f.chart.base.coords=r^2*dot s.spin s.spin) :
    let C := cylindricalMatrix d (dot s.spin s.spin) (normMark f t r)
    C=mixedStrainBlock (C 0 0) (C 1 1) (C 0 1) (m.E^2) := by
  intro C
  have ax (i : Fin 3) : C i 2=if i=2 then m.E^2 else 0 := measured_cylinder_axial_column f m s t pr ns pure pos inj push rad i
  have sym (i j : Fin 3) : C i j=C j i := by
    change stateStrain _ _ i j _=stateStrain _ _ j i _
    rw [physical_strain_reading f s t pr pos inj push i j,physical_strain_reading f s t pr pos inj push j i]
    exact dotProduct_comm ..
  have a0 : C 0 2=0 := ax 0
  have a1 : C 1 2=0 := ax 1
  have a2 : C 2 2=m.E^2 := ax 2
  ext i j
  fin_cases i <;> fin_cases j <;> first | rfl | exact a0 | exact a1 | exact a2 | exact sym _ _ | exact (sym _ _).trans a0 | exact (sym _ _).trans a1

/-- The original two measured slopes on a marked cylinder recover the signed
shear and the axial pressure ratio, in the same ruler used in the state ODE. -/
theorem witnessed_cylinder_pressure_data {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l x} (cyl : cylinderWitnessMark d G H k l x) :
    let C := cylindricalMatrix d G x
    C=mixedStrainBlock (C 0 0) (C 1 1) (C 0 1) (C 2 2) ∧
      k=Real.sqrt G*(2*C 0 1) ∧ l= -(C 2 2*k) := by
  intro C
  have pressure := (stationary_meridian_pressure pos inj (witnessedMark_actual cyl)
    (cylinder_witness_zero pos inj cyl) (cylinder_witness_axial_zero pos inj cyl) false).symm
  obtain ⟨f,s,t,r,pr,ns,nt,sg,tg,sp,tp,push,rad,ks,ls,mark,⟨m⟩⟩ := cyl
  subst G; subst x
  have block := measured_cylinder_strain_block f m s t pr ns sp pos inj push rad
  change C=mixedStrainBlock _ _ _ _ at block
  have axis : C 2 2=m.E^2 := measured_cylinder_axial_column f m s t pr ns sp pos inj push rad 2
  have mix : C 1 0=C 0 1 := congrArg (fun M : Mat => M 1 0) block
  change k=Real.sqrt (dot s.spin s.spin)*(2*C 1 0) at pressure
  rw [mix] at pressure
  have inv := marked_cylinder_slope_identity m f.inc.1 s t push
  exact ⟨by rwa [axis],pressure,by rw [axis,←ks,←ls]; exact inv⟩

/-- The preceding release's geometric cylinder-reading obligation under its
original hypotheses; either nonzero pressure slope forces nonzero measured shear. -/
theorem physical_cylinder_stationary_readings : CylinderStationaryReadings := by
  intro d pos inj G H k l x slope cyl
  obtain ⟨block,forward,inverse⟩ := witnessed_cylinder_pressure_data pos inj cyl
  refine ⟨cylinder_witness_axial_zero pos inj cyl,_,_,_,_,?_,block⟩
  intro zero
  rw [zero,mul_zero,mul_zero] at forward
  exact slope.elim (fun h => h forward) (fun h => h (by simpa only [forward,mul_zero,neg_zero] using inverse))

end
end Ericksen.Plane.CylinderModes
