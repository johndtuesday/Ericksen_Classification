import Ericksen.ShapeCoordinateSlopes

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes

/-- The signed (n,Jn) reading of H expressed in a fixed parallel angular frame,
where n is the unit radius gradient and s is its squared length. -/
def signedAngularShear (G : Mat) :=
  let w:=angularCovector G
  let H:=angularShape G
  ((w 0^2-w 1^2)*H 0 1+w 0*w 1*(H 1 1-H 0 0))/gradientSquare G

/-- Rotation of a symmetric real two by two matrix to an orthonormal frame
with first vector parallel to (x,y). Both signs of its off-diagonal are kept. -/
theorem gradient_rotation (X Y Z x y : ℝ) (ns : x^2+y^2≠0) :
    let s:=x^2+y^2
    let D:=(x*(Z*x-Y*y)+y*(X*y-Y*x))/s
    let A:=X+Z-D
    let M:=((x^2-y^2)*Y+x*y*(Z-X))/s
    M^2=A*D-(X*Z-Y^2) ∧
    X=(A*x^2-2*M*x*y+D*y^2)/s ∧
    Y=((A-D)*x*y+M*(x^2-y^2))/s ∧
    Z=(A*y^2+2*M*x*y+D*x^2)/s := by
  dsimp only
  constructor
  · field_simp [ns];ring
  constructor
  · field_simp [ns];ring
  constructor <;> field_simp [ns] <;> ring

/-- On the regular set the two trace invariants and the signed shear
reconstruct all three parallel-frame coefficients, even where M is zero. -/
theorem regular_parallel_shape (G : Mat) (L K : ℝ) (sym : G.transpose=G) (vol : G.det=1)
    (tr : G.trace=L) (inv : G.adjugate.trace=K) (nu : G 0 0≠0) (ns : gradientSquare G≠0) :
    let u:=G 0 0
    let s:=gradientSquare G
    let w:=angularCovector G
    let H:=angularShape G
    let D:=transverseShape L K u s
    let A:=longitudinalShape L K u s
    let M:=signedAngularShear G
    M^2=A*D-1/u^3 ∧
    H 0 0=(A*w 0^2-2*M*w 0*w 1+D*w 1^2)/s ∧
    H 0 1=((A-D)*w 0*w 1+M*(w 0^2-w 1^2))/s ∧
    H 1 1=(A*w 1^2+2*M*w 0*w 1+D*w 0^2)/s := by
  intro u s w H D A M
  have ss : w 0^2+w 1^2=s:=by simp [s,w,gradientSquare,Fin.sum_univ_two]
  have wt:=transverse_shape_reading G sym vol nu ns
  rw [tr,inv] at wt
  have de : (w 0*(H 1 1*w 0-H 0 1*w 1)+w 1*(H 0 0*w 1-H 0 1*w 0))/s=D :=
    (div_eq_iff ns).mpr (wt.trans (mul_comm ..))
  have ht:=(shape_inverse_trace G sym vol nu).2
  rw [tr] at ht
  have ae : H 0 0+H 1 1-D=A := by
    rw [show H 0 0+H 1 1=H.trace by simp [Matrix.trace,Fin.sum_univ_two]]
    exact congrArg (fun z : ℝ=>z-D) ht
  have symH : H 1 0=H 0 1 := by
    have h:=congrArg (fun m : Mat=>m 1 2) sym
    change G 2 1=G 1 2 at h
    simp [H,angularShape,h,mul_comm]
  have det : H 0 0*H 1 1-H 0 1^2=1/u^3 := by
    have v:=(spherical_shape_blocks G sym vol nu).1
    change H.det=_ at v
    simpa [det_fin_two,symH,pow_two] using v
  have h:=gradient_rotation (H 0 0) (H 0 1) (H 1 1) (w 0) (w 1) (ss ▸ ns)
  dsimp only at h
  rw [ss,de,ae,det] at h
  exact h

end
end Ericksen.Plane.Dilation
