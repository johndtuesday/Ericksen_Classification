import Ericksen.LocalPureRotationDimension

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Frame Cartesian Phase Matrix ScrewExterior Meridian

/-- The Cartesian spin of the signed generator used in the normalized quotient. -/
theorem axial_generator_spin (w : ℝ) : (axisRotation w).spin=![0,0,w] := by
  ext i; fin_cases i <;> simp [Generator.spin,axisRotation,Cartesian.linear_apply,mulVec,dotProduct,basisVector,Fin.sum_univ_three]

/-- A meridian of the normalized positive-rate rotation can be chosen with
the exact radius-height parameterization used by the phase theorem. -/
theorem canonical_physical_meridian {w r : ℝ} (pw : 0<w) (pr : 0<r) :
    ∃ m : PhysicalMeridian (axisRotation w) 0 (meridianEmbedding ![r,0]),
      m.radius=r ∧ ∀ y : P,m.atCoord (y 0) (y 1)=meridianEmbedding y := by
  obtain ⟨e,e0,e1⟩ := orthogonal_meridian_basis (basisVector 0) (basisVector 2)
    (by simp [dot,basisVector]) (by simp [dot,basisVector]) (by simp [dot,basisVector])
  have axis : unitDirection (axisRotation w).spin=e (basisVector 1) := by
    rw [e1,unitDirection,axial_generator_spin]
    have sq : dot (![0,0,w] : V) ![0,0,w]=w^2 := by simp [dot,dotProduct,Fin.sum_univ_three,sq]
    rw [sq,Real.sqrt_sq pw.le]
    ext i; fin_cases i <;> simp [basisVector,pw.ne']
  have radial (y : P) : (0:V)+y 0 • e (basisVector 0)+y 1 • e (basisVector 1)=meridianEmbedding y := by
    rw [e0,e1]; ext i; fin_cases i <;> simp [meridianEmbedding,basisVector]
  have start : meridianEmbedding ![r,0]=(0:V)+r • e (basisVector 0) := by
    simpa using (radial ![r,0]).symm
  refine ⟨⟨0,e,r,pr,start,axis,e0.symm ▸ (by simp [dot,basisVector]),?_⟩,rfl,radial⟩
  intro a z
  rw [e0,e1,axial_generator_spin]
  let u : V := ![0,0,w]
  let x : V := (0:V)+a • basisVector 0+z • basisVector 2-0
  change x-((dot u u)⁻¹*axisForm u x) • u=a • basisVector 0
  rw [axisForm_apply]
  ext i; fin_cases i <;> simp [x,u,dot,basisVector,dotProduct,Fin.sum_univ_three,pw.ne'] <;> field_simp [pw.ne'] <;> ring

end
end Ericksen.Plane.CylinderModes
