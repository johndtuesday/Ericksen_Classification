import AppendixJ.ScalePolynomial

namespace Ericksen.AppendixJ
open Matrix MvPolynomial
local notation "P" => MvPolynomial (Fin 17) ℂ
variable {K : Type*} [Field K] [Algebra ℂ K]
variable {B : Matrix (Fin 17) (Fin 3) P} {φ : P →ₐ[ℂ] K} {F : CurveFrame K}

/-- The first nine weight-one readings and their derivative columns.
The remaining eight slots are unnecessary for the moving obstruction. -/
structure BracketReadings (B : Matrix (Fin 17) (Fin 3) P)
    (φ : P →ₐ[ℂ] K) (F : CurveFrame K) : Prop where
  value : ∀ i j k, φ (bracketRow X i j k) = F.b i j k
  derivative : ∀ n : Fin 17, n.val < 9 → ∀ i,
    φ (B n i) = F.D i (φ (X n)) + F.h i * φ (X n)

theorem signed_derivative (R : BracketReadings B φ F) (i j k l : Fin 3) :
    φ (bracketRow (B.col i) j k l) = F.D i (F.b j k l) + F.h i * F.b j k l := by
  rw [← R.value]
  have pos (n : Fin 17) (e : n.val < 9) := R.derivative n e i
  have neg (n : Fin 17) (e : n.val < 9) :
      φ (-(B n i)) = F.D i (φ (-(X n))) + F.h i * φ (-(X n)) := by
    rw [map_neg,map_neg,map_neg,mul_neg,pos n e,neg_add]
  fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp only [bracketRow,Matrix.col,Fin.reduceFinMk,Fin.isValue,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;>
    first | apply pos; decide | apply neg; decide | simp

theorem gamma_row_field (R : BracketReadings B φ F) (w : Fin 3 → ℂ) (j k l : Fin 3) :
    φ (gammaRow X w j k l) = curveKoszul F w j l k := by
  have comp (a : ℂ) : φ (C a) = algebraMap ℂ K a := φ.commutes a
  simp only [gammaRow,curveKoszul,map_mul,map_add,map_sub,comp,R.value]

theorem gamma_derivative (R : BracketReadings B φ F) (w : Fin 3 → ℂ)
    (i j k l : Fin 3) :
    φ (gammaRow (B.col i) w j k l) =
    F.D i (curveKoszul F w j l k) + F.h i * curveKoszul F w j l k := by
  have comp (a : ℂ) : φ (C a) = algebraMap ℂ K a := φ.commutes a
  simp only [gammaRow,curveKoszul,map_mul,map_add,map_sub,comp,signed_derivative R,
    Derivation.leibniz,Derivation.map_algebraMap,smul_eq_mul]
  ring

theorem jacobi_to_curve (R : BracketReadings B φ F) (k : Fin 3) :
    φ (jacobiRow B k) = jacobiCycle F 0 1 2 k := by
  simp only [jacobiRow,jacobiCycle,jacobiPart,map_add,map_sum,map_mul,
    signed_derivative R,R.value,Finset.sum_add_distrib]
  ring

theorem curvature_to_curve (R : BracketReadings B φ F) (w : Fin 3 → ℂ)
    (i j k l : Fin 3) :
    φ (curvatureRow B w i j k l) = curveR F (curveKoszul F w) i j k l := by
  simp only [curvatureRow,curveR,map_add,map_sub,map_sum,map_mul,gamma_derivative R,
    gamma_row_field R,R.value,Matrix.sub_apply,Matrix.mul_apply,connectionAlong,
    Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Finset.sum_sub_distrib]
  simp only [Fin.sum_univ_three]
  ring

end Ericksen.AppendixJ
