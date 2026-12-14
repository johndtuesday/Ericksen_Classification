import Ericksen.ScrewForwardOverlap

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix ScrewExterior Compatibility

/-- The material principal ruler is the inverse Jacobian applied to the
ordered spatial eigenvectors with their positive stretch factors. -/
theorem material_columns_matrix {d : V} (h : BasedFrame d) (y : V) :
    materialColumns h y=((jac (inverseCoord h.chart) y*h.axes y)*diagonal (fun i=>Real.sqrt (d i))).transpose := by
  ext i j
  change fderiv ℝ (inverseCoord h.chart) y (eigenFrame d h.axes i y) j=_
  rw [←mat_action]
  simp only [transpose_apply,mul_diagonal,mul_apply,mulVec,dotProduct,eigenFrame,Finset.sum_mul,mul_assoc]
  simp [Matrix.diagonal]

/-- Oriented isochoric placement and a proper ordered spatial frame force
the actual material ruler to have positive unit volume at every physical mark. -/
theorem physical_material_orientation {d : V} (h : BasedFrame d) (pos : ∀ i,0<d i)
    (inj : Function.Injective d) {r : ℝ} (pr : 0<r) :
    signedRulerVolume (radiusRulers h r 0).2.2.1=1 := by
  let M : Mat := (radiusRulers h r 0).2.2.1
  have determinant : signedRulerVolume M=M.det := by
    rw [signedRulerVolume,triple_product_eq_det]
    apply congrArg Matrix.det; ext i j; fin_cases i <;> rfl
  have vol : (jac (inverseCoord h.chart) h.point).det=1 := (inverse_strain_germ h.chart h.inc.1).self_of_nhds.1
  have ori : (h.axes h.point).det=1 := h.frame.self_of_nhds.1
  have positive : 0<M.det := by
    dsimp only [M]; rw [columns_at_mark,material_columns_matrix,det_transpose,det_mul,det_mul,vol,ori,det_diagonal]
    simpa only [one_mul] using Finset.prod_pos (s:=Finset.univ) (fun i _=>Real.sqrt_pos.mpr (pos i))
  have sq : (signedRulerVolume M)^2=1 := signed_ruler_volume_sq _ (radius_ruler_mark h pr pos inj).2.1.2.2.1
  change signedRulerVolume M=1
  rw [determinant] at sq ⊢
  nlinarith

/-- Every sign-consistent physical source slice through a point of a given
Euclidean meridian is exactly that same affine meridian at every label.
The result uses the actual oriented ruler and allows axial screw drift. -/
theorem source_slice_on_physical_meridian {d : V} (h : BasedFrame d) (pos : ∀ i,0<d i)
    (inj : Function.Injective d) (s : Generator 0) (ss : s.spin≠0) {c x : V}
    (axis : s.rotation (s.field c)=0) (m : PhysicalMeridian s c x) (p : P) (pr : 0<p 0)
    (base : h.chart.base.coords=m.atCoord (p 0) (p 1)) :
    sourceMeridianSlice h s p=fun a=>m.atCoord (a 0) (a 1) := by
  let G := dot s.spin s.spin
  have nz : G≠0 := fun eq=>ss (dotProduct_self_eq_zero.mp eq)
  have radial : sourceMeridianDirection s h.chart.base.coords (p 0) 1 0=m.basis (basisVector 0) := by
    simp only [sourceMeridianDirection,if_pos rfl,map_smul,centripetal_vector s c _ ss axis,base,
      PhysicalMeridian.atCoord,m.projection,smul_smul]
    change ((-G⁻¹)*((p 0)⁻¹*(-G*(p 0)))) • _=_
    rw [show (-G⁻¹)*((p 0)⁻¹*(-G*(p 0)))=1 by field_simp [nz,pr.ne'],one_smul]
  have axial : sourceMeridianDirection s h.chart.base.coords (p 0) 1 1=m.basis (basisVector 1) := by
    simpa [sourceMeridianDirection,unitDirection] using m.axial
  funext a
  rw [sourceMeridianSlice,physical_material_orientation h pos inj pr,Fin.sum_univ_two,radial,axial,base]
  unfold PhysicalMeridian.atCoord
  simp only [sub_smul]; abel

end
end Ericksen.Plane.CylinderModes
