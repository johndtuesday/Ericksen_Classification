import Ericksen.SpiralSphereEnergy

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Meridian Matrix BlockStress

/-- The squared physical image radius on a cylinder depends only on the radius and height. -/
theorem spiral_image_radius (a b s d r t z : ℝ) (hr : 0<r) :
    let y:=spiralCylinder a b s d (cyl r t z)
    dot y y=(a*r)^2+(b*z)^2 := by
  rw [spiral_cylinder_polar _ _ _ _ _ _ _ hr]
  dsimp only
  have norm (R T Z : ℝ) : dot (cyl R T Z) (cyl R T Z)=R^2+Z^2:=by
    simp [dot,cyl,Fin.sum_univ_three,Matrix.cons_val_two]
    linear_combination R^2*Real.sin_sq_add_cos_sq T
  exact norm .. 

/-- The fixed axial vector is a principal direction of the physical Gram with eigenvalue b². -/
theorem spiral_axial_principal (a b s d : ℝ) (x : V) (hx : 0<radiusSq x) :
    (pullMetric (spiralCylinder a b s d) x).mulVec (basisVector 2)=b^2 • basisVector 2 := by
  rw [spiral_cylinder_gram _ _ _ _ _ hx]
  ext i;fin_cases i <;> simp [F5.tensor,spiralGramBlock,basisVector,mulVec,dotProduct,Fin.sum_univ_three,Matrix.cons_val_two]

/-- For unit axial and radial scales, the Gram characteristic determinant factors into the axial and transverse terms. -/
theorem spiral_unit_characteristic (s d : ℝ) (x : V) (hx : 0<radiusSq x) (u : ℝ) :
    (pullMetric (spiralCylinder 1 1 s d) x-u • (1:Mat)).det=(1-u)*((1-u)^2-s^2*u) := by
  obtain ⟨q,hr,rfl⟩:=positive_cylinder_rep x hx
  rw [spiral_cylinder_gram _ _ _ _ _ hx,F3.source,←F5.tensor_at_cyl _ _ _ _ hr]
  let Q:=F5.axes (q 1);let M:=(spiralGramBlock 1 1 s).mat
  have ort : Q.transpose*Q=1:=F5.axes_orth _
  have convert : conjugate Q M-u • (1:Mat)=Q*(M-u • (1:Mat))*Q.transpose:=by
    simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,mul_one,mul_eq_one_comm.mp ort,conjugate]
  change (conjugate Q M-u • (1:Mat)).det=_
  rw [convert,det_mul,det_mul,det_transpose]
  have detQ:=congrArg Matrix.det ort
  simp only [det_mul,det_transpose,det_one] at detQ
  have eq : Q.det*(M-u • (1:Mat)).det*Q.det=(M-u • (1:Mat)).det:=by
    rw [mul_right_comm,detQ,one_mul]
  rw [eq];simp [M,spiralGramBlock,Block.mat,det_fin_three,one_apply,Matrix.cons_val_two];ring

/-- For nonzero shear there is one eigenvalue above one, its positive reciprocal below one,
and the axial eigenvalue one, with one common spectrum at all nonaxial points. -/
theorem spiral_unit_simple_spectrum (s d : ℝ) (hs : s≠0) :
    ∃ u : ℝ,1<u ∧ 0<u⁻¹ ∧ u⁻¹<1 ∧ ∀ x,0<radiusSq x → ∀ v : ℝ,
      (pullMetric (spiralCylinder 1 1 s d) x-v • (1:Mat)).det=0 ↔ v=1 ∨ v=u ∨ v=u⁻¹ := by
  let A:=2+s^2;let D:=Real.sqrt (A^2-4);let u:=(A+D)/2
  have ha : 2<A:=by dsimp [A];linarith only [sq_pos_of_ne_zero hs]
  have hd : 0≤A^2-4:=by nlinarith only [ha,sq_nonneg (A-2)]
  have root : D^2=A^2-4:=Real.sq_sqrt hd
  have hD : 0 ≤ D := Real.sqrt_nonneg _
  have hu : 1<u:=by
    apply (lt_div_iff₀ (by norm_num : (0:ℝ)<2)).2
    rw [one_mul]; exact ha.trans_le (le_add_of_nonneg_right hD)
  have pos : 0<u:=lt_trans zero_lt_one hu
  have poly : u^2-A*u+1=0:=by dsimp only [u];linear_combination root/4
  have sum : u+u⁻¹=A:=by field_simp [pos.ne'];nlinarith only [poly]
  refine ⟨u,hu,inv_pos.mpr pos,(inv_lt_one₀ pos).mpr hu,?_⟩
  intro x hx v;rw [spiral_unit_characteristic _ _ _ hx]
  have factor : (1-v)^2-s^2*v=(v-u)*(v-u⁻¹):=by
    have one : u*u⁻¹=1:=mul_inv_cancel₀ pos.ne'
    dsimp only [A] at sum
    linear_combination v*sum-one
  rw [factor,mul_eq_zero,mul_eq_zero];simp only [sub_eq_zero];rw [eq_comm (a:=1) (b:=v)]

end
end Ericksen.Plane.Dilation
