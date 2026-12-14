import Ericksen.RationalRankSystem

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes Polynomial

/-- The polynomial D in the inverse squared gradient z=1/s. -/
def transversePolynomial (L K u : ℝ) : ℝ[X] := 1+C (4*(u^2-L*u+K-1/u))*X

/-- Polynomial representing zA, including its finite value at z=0. -/
def scaledLongitudinal (L K u : ℝ) : ℝ[X] :=
  C (L/u-2)*X-C (1/(4*u^2))-C (4*(u^2-L*u+K-1/u))*X^2

/-- Polynomial representing z times the squared shear. -/
def scaledShear (L K u : ℝ) : ℝ[X] :=
  scaledLongitudinal L K u*transversePolynomial L K u-C (1/u^3)*X

/-- Polynomial representing the s derivative of the squared shear at s=1/z. -/
def shearSlopePolynomial (L K u : ℝ) : ℝ[X] :=
  let d:=C (4*(u^2-L*u+K-1/u))
  transversePolynomial L K u*(-C (1/(4*u^2))+d*X^2)-scaledLongitudinal L K u*d*X

/-- Cleared determinant, equal to z times the rank determinant times the
scaled shear polynomial on the regular set. -/
def scaledRankDet (L K u : ℝ) : ℝ[X] :=
  let d:=C (4*(u^2-L*u+K-1/u))
  let H:=scaledShear L K u
  let T:=shearSlopePolynomial L K u
  let bottom:=-C u*(-C (1/(4*u^2))-d*X^2)-C u*(scaledLongitudinal L K u-X*transversePolynomial L K u)-C (1/(2*u))
  (-2*d*X)*bottom*H+T*(2*C u*H-C (u/2)*T)

/-- Reciprocal-coordinate polynomial readings of the two diagonal entries,
the squared shear and its derivative. No formal coordinate is interpreted
as an actual physical radius. -/
theorem reciprocal_shape_values (L K u s : ℝ) (nu : u≠0) (ns : s≠0) :
    let z:=s⁻¹
    (transversePolynomial L K u).eval z=transverseShape L K u s ∧
    (scaledLongitudinal L K u).eval z=z*longitudinalShape L K u s ∧
    (scaledShear L K u).eval z=z*shearSquare L K u s ∧
    (shearSlopePolynomial L K u).eval z=shearSquareS L K u s := by
  intro z
  have d : (transversePolynomial L K u).eval z=transverseShape L K u s := by
    simp [transversePolynomial,transverseShape,z,div_eq_mul_inv]
  have a : (scaledLongitudinal L K u).eval z=z*longitudinalShape L K u s := by
    simp [scaledLongitudinal,z,longitudinalShape,transverseShape];field_simp [nu,ns];ring
  refine ⟨d,a,?_,?_⟩
  · simp [scaledShear,z,show s⁻¹=z from rfl,a,d,shearSquare];ring
  · simp only [shearSlopePolynomial,eval_sub,eval_mul,eval_add,eval_neg,eval_C,eval_X,eval_pow,d,a]
    simp only [shearSquareS,longitudinalS,transverseS,z];field_simp [nu,ns];ring

/-- After division by the nonzero shear, clearing the Cramer determinant
produces this exact polynomial identity for all nonzero u and s. -/
theorem reciprocal_rank_determinant (L K u s : ℝ) (nu : u≠0) (ns : s≠0) (nm : shearSquare L K u s≠0) :
    (scaledRankDet L K u).eval s⁻¹ =
      s⁻¹*(rankMatrix L K u s).det*(scaledShear L K u).eval s⁻¹ := by
  obtain ⟨d,a,h,t⟩:=reciprocal_shape_values L K u s nu ns
  simp only [scaledRankDet,eval_add,eval_mul,eval_neg,eval_C,eval_X,eval_pow,eval_sub,eval_ofNat,h,t,a,d]
  simp only [rankMatrix,det_fin_two,Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one]
  simp only [longitudinalS,transverseS]
  field_simp [ns,nu,nm];ring

/-- At z=0 both polynomials have explicit nonzero constant coefficients.
The quotient gives the manuscript's leading determinant coefficient -3/(8u). -/
theorem rank_polynomial_end (L K u : ℝ) (nu : u≠0) :
    (scaledShear L K u).eval 0= -1/(4*u^2) ∧ (scaledRankDet L K u).eval 0=3/(32*u^3) ∧
    (scaledRankDet L K u).eval 0/(scaledShear L K u).eval 0= -3/(8*u) := by
  simp [scaledShear,scaledRankDet,shearSlopePolynomial,transversePolynomial,scaledLongitudinal]
  constructor <;> field_simp [nu] <;> ring <;> simp

/-- At every fixed nonzero u, only finitely many nonzero s can be exceptional
for the shear or the rank determinant. This holds at arbitrary real traces. -/
theorem rank_exceptional_finite (L K u : ℝ) (nu : u≠0) :
    ∃ Z : Set ℝ,Z.Finite ∧ ∀ s : ℝ,s≠0 → s∉Z → shearSquare L K u s≠0 ∧ (rankMatrix L K u s).det≠0 := by
  have e:=rank_polynomial_end L K u nu
  have h : scaledShear L K u≠0 := by
    intro z;have h:=e.1;rw [z,eval_zero] at h
    exact (div_ne_zero (by norm_num) (mul_ne_zero (by norm_num) (pow_ne_zero 2 nu))) h.symm
  have d : scaledRankDet L K u≠0 := by
    intro z;have h:=e.2.1;rw [z,eval_zero] at h
    exact (div_ne_zero (by norm_num) (mul_ne_zero (by norm_num) (pow_ne_zero 3 nu))) h.symm
  let Z:=(fun s : ℝ=>s⁻¹) ⁻¹' {z | IsRoot (scaledShear L K u*scaledRankDet L K u) z}
  refine ⟨Z,(finite_setOf_isRoot (mul_ne_zero h d)).preimage inv_injective.injOn,?_⟩
  intro s ns ok
  have g : (scaledShear L K u).eval s⁻¹*(scaledRankDet L K u).eval s⁻¹≠0 := by simpa [Z,IsRoot] using ok
  have hv:=(reciprocal_shape_values L K u s nu ns).2.2.1
  have good:=left_ne_zero_of_mul g
  rw [hv] at good
  have n:=right_ne_zero_of_mul good
  have nd:=right_ne_zero_of_mul g
  rw [reciprocal_rank_determinant _ _ _ _ nu ns n] at nd
  exact ⟨n,right_ne_zero_of_mul (left_ne_zero_of_mul nd)⟩

end
end Ericksen.Plane.Dilation
