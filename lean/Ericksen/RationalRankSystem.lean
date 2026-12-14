import Ericksen.GradientRulerChoice

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes

/-- Square of the adapted shear from the fixed spectrum and (u,s). -/
def shearSquare (L K u s : ℝ) := longitudinalShape L K u s*transverseShape L K u s-1/u^3

/-- The u derivative of the squared shear. -/
def shearSquareU (L K u s : ℝ) :=
  transverseShape L K u s*longitudinalU L u s+longitudinalShape L K u s*transverseU L u s+3/u^4

/-- The s derivative of the squared shear. -/
def shearSquareS (L K u s : ℝ) :=
  transverseShape L K u s*longitudinalS L K u s+longitudinalShape L K u s*transverseS L K u s

/-- The rational coefficient matrix of (B) for the unknowns (a,b/M).
It depends only on the invariants and (u,s). -/
def rankMatrix (L K u s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let H:=shearSquare L K u s
  let T:=shearSquareS L K u s
  let A:=longitudinalShape L K u s
  let D:=transverseShape L K u s
  !![2*s*transverseS L K u s, -s*T;
    2*u-u*s*T/(2*H), -u*s*(longitudinalS L K u s+2*transverseS L K u s)-u*(A-D)-s/(2*u)]

/-- Right side of the rational system after the second row is divided by M. -/
def rankRhs (L K u s P Q : ℝ) : Fin 2 → ℝ :=
  let D:=transverseShape L K u s
  ![-Q/u-P*D-s*transverseU L u s+s*D/(2*u),
    (s+u*s*shearSquareU L K u s/(2*shearSquare L K u s)+3*u*P)/2]

/-- Neither sign choice for the shear changes the rational system, or its
determinant, at a physical point with nonzero M. -/
theorem signed_system_rational (L K u s M P Q a b : ℝ) (nm : M≠0)
    (sq : M^2=shearSquare L K u s) (sys : sphericalSystemB L K u s M P Q a b) :
    (rankMatrix L K u s).mulVec ![a,b/M]=rankRhs L K u s P Q := by
  have den : shearSquare L K u s≠0:=sq ▸ pow_ne_zero 2 nm
  funext i;fin_cases i
  · simp [rankMatrix,rankRhs,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
    have h:=sys.1
    dsimp only [shearS] at h
    unfold shearSquareS
    linear_combination (norm := (field_simp [nm] <;> ring)) h
  · simp [rankMatrix,rankRhs,Matrix.mulVec,dotProduct,Fin.sum_univ_two,←sq]
    have h:=sys.2
    dsimp only [shearU,shearS] at h
    unfold shearSquareS shearSquareU
    linear_combination (norm := (field_simp [nm] <;> ring)) (1/M)*h

/-- Cramer's two rational slope functions for the physical derivatives. -/
def rankSlopes (L K u s P Q : ℝ) : Fin 2 → ℝ :=
  let C:=rankMatrix L K u s
  let t:=rankRhs L K u s P Q
  ![(t 0*C 1 1-C 0 1*t 1)/C.det,(C 0 0*t 1-t 0*C 1 0)/C.det]

/-- Off the determinant and shear zero sets the angular derivatives a and
b/M equal the two stated rational functions. -/
theorem rank_cramer_slopes (L K u s M P Q a b : ℝ) (nm : M≠0) (sq : M^2=shearSquare L K u s)
    (nd : (rankMatrix L K u s).det≠0) (sys : sphericalSystemB L K u s M P Q a b) :
    a=rankSlopes L K u s P Q 0 ∧ b/M=rankSlopes L K u s P Q 1 := by
  let C:=rankMatrix L K u s
  let t:=rankRhs L K u s P Q
  let z:=b/M
  have eq:=signed_system_rational L K u s M P Q a b nm sq sys
  have row (i) : C i 0*a+C i 1*z=t i:=by
    simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_two] using congrFun eq i
  change a=(_*C 1 1-C 0 1*_)/C.det ∧ z=(C 0 0*_-_*C 1 0)/C.det
  constructor
  · apply (eq_div_iff nd).mpr
    change a*C.det=t 0*C 1 1-C 0 1*t 1
    rw [←row 0,←row 1,det_fin_two];ring
  · apply (eq_div_iff nd).mpr
    change z*C.det=C 0 0*t 1-t 0*C 1 0
    rw [←row 0,←row 1,det_fin_two];ring

end
end Ericksen.Plane.Dilation
