import Ericksen.StationaryPressureCurrents

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix ScrewExterior Compatibility

/-- Both pressure slopes give homogeneous equations on the full pitch-varying tangent of a calibrated stationary cylinder, expressed in the radial and axial derivatives of three stress entries. -/
theorem calibrated_screw_angular_current {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l : ℝ} {v} (mem : v∈actualLocus d G H k l) (i : Fin 3)
    (cal : readCartesianState d G v=unitScrewThirdJet (screwLimitBlock d G H k i))
    (rf : screwStateField d G 0 (pureCoreInclusion v)=0) (zf : screwStateField d G 1 (pureCoreInclusion v)=0)
    (u : idealTangent (screwLocus d G H k l) (pureCoreInclusion v)) (b : Bool) :
    let o := pureCoreInclusion v
    let A := pitchedOperator pos inj G H k l o 0 rf
    let B := pitchedOperator pos inj G H k l o 1 zf
    let C := cylindricalMatrix d G v
    let X := fun (w : idealTangent (screwLocus d G H k l) o) => matrixVariation (screwTensorReading d G 1) o w.val
    let D := fun i j=>fderiv ℝ (fun T=>jetStress b T i j) C
    D 1 0 (X (A u))+D 0 1 (X u)+D 1 0 (X u)+D 1 2 (X (B u))=0 := by
  intro o A B C X D
  let J := screwCartesianJet d G 1
  let p := (J o).1.1
  let q := (fderiv ℝ J o u.val).1.1
  have member : o∈screwLocus d G H k l := by change pureCoreInclusion v∈_;rw [pure_core_inclusion_apply];exact pure_state_in_screw_locus mem
  have P (a : Fin 3) (i j : Fin 3) : p.2 a i j=screwWord d G [a] i j o := screw_jet_word d G none none (some a) i j o
  have pn (i j : Fin 3) : p.1 i j=screwWord d G [] i j o := screw_jet_word d G none none none i j o
  have Q (a : Fin 3) (i j : Fin 3) : q.2 a i j=screwWordVariation d G o u.val [a] i j := screw_probe_variation d G o u.val none none (some a) i j
  have qn (i j : Fin 3) : q.1 i j=screwWordVariation d G o u.val [] i j := screw_probe_variation d G o u.val none none none i j
  have value (w : idealTangent (screwLocus d G H k l) o) (i j : Fin 3) : screwWordVariation d G o w.val [] i j=X w i j := by
    unfold screwWordVariation;rw [screw_empty_word_tensor];rfl
  have cv : p.1=C := by ext i j;rw [pn,screw_empty_word_tensor];exact congrArg (fun M : Mat=>M i j) (pure_screw_tensor d G v)
  have xv : q.1=X u := by ext i j;rw [qn,value]
  have mer (n : Fin 2) (fix : screwStateField d G n o=0) : p.2 (meridianAxis n)=0 := by
    ext i j;rw [P]; have h := actual_screw_word_meridian pos inj member [] i j n
    simpa [lieReading,fix] using h.symm
  have tang (n : Fin 2) (fix : screwStateField d G n o=0) : q.2 (meridianAxis n)=X (pitchedOperator pos inj G H k l o n fix u) := by
    ext i j;rw [Q,tangent_screw_word_meridian pos inj u n fix];simp only [List.length_nil,Nat.cast_zero,ite_self,zero_mul,sub_zero];exact value _ _ _
  have ang : p.2 1=turningEntry p.1 := by
    ext i j;rw [P]
    have h := actual_screw_word_angular pos inj member [] i j
    have zero : o (.inr 0)=0 := rfl
    simp only [zero,zero_div,zero_mul,add_zero] at h
    rw [h]
    fin_cases i <;> fin_cases j <;> simp [turnWord,rotatedIndex,slotSign,turningEntry,pn]
  have vang : q.2 1=turningEntry q.1 := by
    ext i j;rw [Q,stationary_screw_angular_variation pos inj mem zf]
    fin_cases i <;> fin_cases j <;> simp [turnWord,rotatedIndex,slotSign,turningEntry,qn,o]
  have law := stress_current_differential b p q (mer 0 rf) (mer 1 zf) ang vang
  change fderiv ℝ (forceReading b 1) p q=_ at law
  have x0 : q.2 0=X (A u) := tang 0 rf
  have x2 : q.2 2=X (B u) := tang 1 zf
  rw [cv,x0,x2,xv] at law
  rw [←law]
  have slope := calibrated_pitched_pressure_kernel pos inj i cal u (.slope b)
  let π := firstJetProjection
  have e := ((force_reading_analytic b 1 p).differentiableAt.hasFDerivAt.comp (J o) π.hasFDerivAt).const_mul (Real.sqrt G)
  change fderiv ℝ (fun T=>Real.sqrt G*(forceReading b 1 ∘ π) T) (J o) (fderiv ℝ J o u.val)=0 at slope
  rw [e.fderiv] at slope
  change Real.sqrt G * fderiv ℝ (forceReading b 1) p q=0 at slope
  obtain ⟨_,s,_,_,_,ns,_,sg,_⟩ := mem
  have gpos : 0<G := by rw [←sg]; exact lt_of_le_of_ne (Finset.sum_nonneg (fun j _=>mul_self_nonneg (s.spin j))) (fun h=>ns (dotProduct_self_eq_zero.mp h.symm))
  exact (mul_eq_zero.mp slope).resolve_left (Real.sqrt_pos.mpr gpos).ne'
end
end Ericksen.Plane.CylinderModes
