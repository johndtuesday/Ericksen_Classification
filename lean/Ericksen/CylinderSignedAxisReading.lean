import Ericksen.CylinderRebasedStationarity

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Matrix Local Phase Frame Cartesian Compatibility Meridian

/-- For either orientation of the pose, the physical spin of a centered
rotation is a scalar multiple of the posed cylinder axis. -/
theorem centered_spin_on_cylinder_axis (g : Motion) (s : Generator 0)
    (center : cylinderCentered (cylinderPoseSpin g s) (cylinderPoseShift g s)) :
    ∃ β : ℝ,s.spin=β • g.Q.mulVec (basisVector 2) := by
  let σ := signedRulerVolume g.Q.transpose
  let w := cylinderPoseSpin g s
  have unit : gram g.Q.transpose (fun _ => 1) := by
    intro i j; simpa only [mul_apply,transpose_apply,one_apply] using congrFun (congrFun g.orthogonal i) j
  have sq : σ*σ=1 := by simpa [σ,pow_two] using signed_ruler_volume_sq _ unit
  have line : w=w 2 • basisVector 2 := by
    funext j; fin_cases j <;> simp [w,basisVector,center.1,center.2.1]
  have undo : σ • g.Q.mulVec w=s.spin := by
    change σ • g.Q.mulVec (σ • g.Q.transpose.mulVec s.spin)=s.spin
    rw [mulVec_smul,mulVec_mulVec,mul_eq_one_comm.mp g.orthogonal,one_mulVec,smul_smul,sq,one_smul]
  exact ⟨σ*w 2,undo.symm.trans (by rw [line,mulVec_smul,smul_smul]; simp [basisVector])⟩

/-- The Cartesian material Gram of a regular marked cylinder acts by its
squared axial multiplier on the posed source axis at the actual marked point. -/
theorem cylinder_material_axis_eigen {c : Chart} (m : MarkedCylinder c) :
    let J := jac (placed c) c.base.coords
    let v := m.g.Q.mulVec (basisVector 2)
    (J.transpose*J).mulVec v=m.E^2 • v := by
  intro J v
  let S := posedPolarFrame m.g (m.o 1)
  let T := posedPolarFrame m.h (m.M*m.o 1+m.K*Real.log (m.o 0)-m.K*Real.log m.R)
  let L := logShearBlock m.A m.M m.K m.E
  have grad := (marked_cylinder_gradient m).self_of_nhds
  change jac (placed c) (m.g.act (F3.source m.o))=T*L*S.transpose at grad
  rw [show m.g.act (F3.source m.o)=c.base.coords from m.mark] at grad
  have rot : (F3.rotation (m.o 1)).mulVec (basisVector 2)=basisVector 2 := by
    ext i; fin_cases i <;> simp [F3.rotation,mulVec,dotProduct,Fin.sum_univ_three,basisVector]
  have axis : S.mulVec (basisVector 2)=v := by
    change (m.g.Q*F3.rotation (m.o 1)).mulVec _=_
    rw [←mulVec_mulVec,rot]
  have sq : (L.transpose*L).mulVec (basisVector 2)=m.E^2 • basisVector 2 := by
    ext i; fin_cases i <;> simp [L,logShearBlock,mulVec,dotProduct,Fin.sum_univ_three,mul_apply,basisVector,pow_two]
  have gram : J.transpose*J=S*(L.transpose*L)*S.transpose := by
    change (jac _ _).transpose*(jac _ _)=_
    rw [grad]; simp only [transpose_mul,transpose_transpose,Matrix.mul_assoc,←Matrix.mul_assoc T.transpose T,
      posed_polar_frame_orthogonal,one_mul,T]
  rw [gram,←axis,mulVec_mulVec,Matrix.mul_assoc,Matrix.mul_assoc,posed_polar_frame_orthogonal,mul_one,
    ←mulVec_mulVec,sq,mulVec_smul]

/-- The axial direction in the signed physical meridian ruler is an eigenvector
for the actual material Gram, including reflected source and target poses. -/
theorem physical_cylinder_axis_eigen {d : V} (f : BasedFrame d) (m : MarkedCylinder f.chart)
    (s t : Generator 0) (r : ℝ) (inj : Function.Injective d) (push : forwardMatch f s t) :
    let J := jac (placed f.chart) f.chart.base.coords
    let v := physicalDirections f s r 2
    (J.transpose*J).mulVec v=m.E^2 • v := by
  intro J v
  obtain ⟨β,eq⟩ := centered_spin_on_cylinder_axis m.g s
    (marked_cylinder_centers_fields m s t (simple_cylinder_nonaffine_parameters f m inj) push).1
  let σ := signedRulerVolume (radiusRulers f r 0).2.2.1
  let a := σ*((Real.sqrt (dot s.spin s.spin))⁻¹*β)
  have line : v=a • m.g.Q.mulVec (basisVector 2) := by
    change σ • (Real.sqrt (dot s.spin s.spin))⁻¹ • s.spin=_
    conv_lhs => arg 2; arg 2; rw [eq]
    simp only [smul_smul,a,mul_assoc]
  rw [line,mulVec_smul,cylinder_material_axis_eigen m,smul_comm]

/-- The axial column of the measured cylindrical tensor is exactly the axial
squared stretch times the third unit coordinate; the other two entries vanish. -/
theorem measured_cylinder_axial_column {d : V} (f : BasedFrame d) (m : MarkedCylinder f.chart)
    (s t : Generator 0) {r : ℝ} (pr : 0<r) (ns : s.spin≠0) (pure : dot s.spin s.translation=0)
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (push : forwardMatch f s t)
    (rad : speedSq s f.chart.base.coords=r^2*dot s.spin s.spin) (i : Fin 3) :
    cylindricalMatrix d (dot s.spin s.spin) (normMark f t r) i 2=if i=2 then m.E^2 else 0 := by
  let J := jac (placed f.chart) f.chart.base.coords
  let e := physicalDirections f s r
  rw [show cylindricalMatrix d _ _ i 2=_ from physical_strain_reading f s t pr pos inj push i 2]
  change dotProduct (fderiv ℝ _ _ (e i)) (fderiv ℝ _ _ (e 2))=_
  simp only [←mat_action]
  rw [dotProduct_comm,dotProduct_mulVec,←mulVec_transpose,mulVec_mulVec,physical_cylinder_axis_eigen f m s t r inj push,
    smul_dotProduct,dotProduct_comm]
  have ort : dotProduct (e i) (e 2)=(if i=2 then (1:ℝ) else 0) := physical_directions_gram f s pr ns pure pos inj rad i 2
  rw [ort]; split <;> simp_all

end
end Ericksen.Plane.CylinderModes
