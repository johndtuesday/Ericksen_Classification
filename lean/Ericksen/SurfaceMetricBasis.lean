import Ericksen.ConstantCurvatureSurface

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Phase Ericksen.Plane Ericksen.Frame
open scoped ContDiff
noncomputable section

/-- At an immersed mark every nonzero parameter direction has a unique
positive Cartesian length and can be rescaled to measured unit length. -/
theorem surface_tangent_normalize (D : P→L[ℝ]V) (inj : Function.Injective D) {v : P} (nz : v≠0) :
    ∃ c : ℝ,0<c ∧ dot (D (c • v)) (D (c • v))=1 := by
  have non : D v≠0 := fun h=>nz (inj (h.trans (map_zero D).symm))
  let q:=dot (D v) (D v)
  have pos : 0<q := lt_of_le_of_ne (Finset.sum_nonneg fun _ _=>mul_self_nonneg _)
    fun eq=>non (dotProduct_self_eq_zero.mp eq.symm)
  refine ⟨(Real.sqrt q)⁻¹,inv_pos.mpr (Real.sqrt_pos.mpr pos),?_⟩
  rw [map_smul]
  change dotProduct (_ • _) (_ • _)=1
  rw [smul_dotProduct,dotProduct_smul]
  change (Real.sqrt q)⁻¹*((Real.sqrt q)⁻¹*q)=1
  rw [←Real.sq_sqrt pos.le];field_simp [(Real.sqrt_pos.mpr pos).ne']

/-- A prescribed nonzero direction can be made the first member of an
orthonormal physical tangent pair for any injective differential. -/
theorem surface_adapted_tangents (D : P→L[ℝ]V) (inj : Function.Injective D) {v : P} (nz : v≠0) :
    ∃ (w : Fin 2→P) (c : ℝ),0<c ∧ w 0=c • v ∧
      ∀ i j,dot (D (w i)) (D (w j))=if i=j then 1 else 0 := by
  obtain ⟨c,pc,unit⟩:=surface_tangent_normalize D inj nz
  let u:=c • v
  let L:=(axisForm (D u)).comp D
  have lu : L u=1 := (axisForm_apply ..).trans unit
  let p : P:= ![-L (basisVector 1),L (basisVector 0)]
  have np : p≠0 := by
    intro eq
    have z0 : L (basisVector 0)=0:=congrFun eq 1
    have z1 : L (basisVector 1)=0:=neg_eq_zero.mp (congrFun eq 0)
    have dec : u=u 0 • basisVector 0+u 1 • basisVector 1:=by ext i;fin_cases i <;> simp [basisVector]
    have zero : L u=0 := by
      conv_lhs => arg 2;rw [dec]
      rw [map_add,map_smul,map_smul,z0,z1,smul_zero,smul_zero,add_zero]
    linarith
  have lp : L p=0 := by
    have dec : p=p 0 • basisVector 0+p 1 • basisVector 1:=by ext i;fin_cases i <;> simp [basisVector]
    conv_lhs => arg 2;rw [dec]
    rw [map_add,map_smul,map_smul]
    simp only [p,Matrix.cons_val_zero,Matrix.cons_val_one,smul_eq_mul]
    ring
  obtain ⟨a,_,pa⟩:=surface_tangent_normalize D inj np
  have ortho : dot (D u) (D (a • p))=0 := by
    change L (a • p)=0;rw [map_smul,lp,smul_zero]
  refine ⟨![u,a • p],c,pc,rfl,?_⟩
  intro i j;fin_cases i <;> fin_cases j
  · exact unit
  · exact ortho
  · exact (dotProduct_comm ..).trans ortho
  · exact pa

/-- Complete an orthonormal tangent pair by the actual unit surface normal. -/
theorem surface_complete_frame {D : P→L[ℝ]V} {w : Fin 2→P} {n : V}
    (unit : dot n n=1) (normal : ∀ t,dot n (D t)=0)
    (tangents : ∀ i j,dot (D (w i)) (D (w j))=if i=j then 1 else 0) :
    gram (measuredSurfaceFrame D n w) (fun _=>1) := by
  intro i j
  fin_cases i <;> fin_cases j
  · exact tangents 0 0
  · exact tangents 0 1
  · exact (dotProduct_comm ..).trans (normal _)
  · exact tangents 1 0
  · exact tangents 1 1
  · exact (dotProduct_comm ..).trans (normal _)
  · exact normal _
  · exact normal _
  · exact unit

end
end Ericksen.Variable
