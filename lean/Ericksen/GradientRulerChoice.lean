import Ericksen.MarkedSphericalSystem

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes

/-- Rotation which keeps the physical radial row and aligns the angular axes
with (x,y) and its positive quarter turn. -/
def gradientRotation (x y v : ℝ) : Mat := !![1,0,0;0,x/v,y/v;0,-y/v,x/v]

/-- The gradient change of frame is a real orthogonal rotation for either
starting tangent frame and every nonzero angular differential. -/
theorem gradient_rotation_orthogonal (x y v : ℝ) (nv : v≠0) (len : x^2+y^2=v^2) :
    (gradientRotation x y v).transpose*gradientRotation x y v=1 ∧ (gradientRotation x y v).det=1 := by
  constructor
  · ext i j;fin_cases i <;> fin_cases j <;>
      simp [gradientRotation,Matrix.mul_apply,Fin.sum_univ_three,Matrix.one_apply] <;>
      field_simp [nv] <;> first | assumption | nlinarith only [len] | ring
  · simp [gradientRotation,det_fin_three];field_simp [nv];nlinarith only [len]

/-- From any regular physical radius frame one obtains an actual aligned
orthogonal frame on the same ray. Its first angular component is the positive
square root of the squared gradient and its second component vanishes. -/
theorem exists_gradient_ruler (T : V → Mat) (p : V) (r : ℝ) (E : Mat) (ort : E.transpose*E=1)
    (reg : 0<gradientSquare (sphereGram T p r E)) :
    let G:=sphereGram T p r E
    ∃ B : Mat,B.transpose*B=1 ∧ B 0=E 0 ∧
      (sphereGram T p r B) 0 0=G 0 0 ∧
      angularCovector (sphereGram T p r B) 0=Real.sqrt (gradientSquare G) ∧
      angularCovector (sphereGram T p r B) 1=0 ∧ gradientSquare (sphereGram T p r B)=gradientSquare G := by
  intro G
  let x:=angularCovector G 0
  let y:=angularCovector G 1
  let v:=Real.sqrt (gradientSquare G)
  let R:=gradientRotation x y v
  have vp : 0<v:=Real.sqrt_pos.mpr reg
  have sq : v^2=gradientSquare G:=Real.sq_sqrt reg.le
  have len : x^2+y^2=v^2:=by rw [sq];simp [x,y,gradientSquare,Fin.sum_univ_two]
  have op:=(gradient_rotation_orthogonal x y v vp.ne' len).1
  have row : (R*E) 0=E 0:=by
    funext k;simp [R,gradientRotation,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_three]
  have cg : sphereGram T p r (R*E)=BlockStress.conjugate R G := by
    simp only [sphereGram,row,BlockStress.conjugate,Matrix.transpose_mul,Matrix.mul_assoc,G]
  have radial : (BlockStress.conjugate R G) 0 0=G 0 0 := by
    simp [BlockStress.conjugate,R,gradientRotation,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_three]
  have a : angularCovector (BlockStress.conjugate R G) 0=v := by
    change 2*(BlockStress.conjugate R G) 1 0=v
    simp [BlockStress.conjugate,R,gradientRotation,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_three]
    have ex : 2*G 1 0=x:=rfl
    have ey : 2*G 2 0=y:=rfl
    field_simp [vp.ne'];linear_combination (norm := ring) len+x*ex+y*ey
  have b : angularCovector (BlockStress.conjugate R G) 1=0 := by
    change 2*(BlockStress.conjugate R G) 2 0=0
    simp [BlockStress.conjugate,R,gradientRotation,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_three]
    simp only [x,y,angularCovector,Fin.succ_one_eq_two,Fin.succ_zero_eq_one];ring
  refine ⟨R*E,?_,row,?_,?_,?_,?_⟩
  · calc
      _=E.transpose*(R.transpose*R)*E := by rw [Matrix.transpose_mul];simp only [Matrix.mul_assoc]
      _=_ := by rw [op,mul_one,ort]
  · rw [cg,radial]
  · rw [cg,a]
  · rw [cg,b]
  · rw [cg];simp [gradientSquare,Fin.sum_univ_two,a,b,sq]

end
end Ericksen.Plane.Dilation
