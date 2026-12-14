import AppendixJ.RegularTangent

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
namespace Ericksen.AppendixJ
open Matrix MvPolynomial
local notation "P" => MvPolynomial (Fin 17) ℂ
variable {K : Type*} [Field K] {Z : Ideal P} {B : Matrix (Fin 17) (Fin 3) P}
  {C : ConeDifferential Z B} {φ χ : P →+* K} {p q : Fin 17} {t : K}

/-- The three consequences of homogeneity used in a change of scale. -/
structure WeightedChange (C : ConeDifferential Z B) (φ χ : P →+* K) (t : K) : Prop where
  nz : t ≠ 0
  readings : ∀ n, χ (X n) = t ^ cylinderWeight n * φ (X n)
  euler : ∀ n, χ (eulerRows n) = t ^ cylinderWeight n * φ (eulerRows n)
  columns : ∀ n i, χ (B n i) = t ^ (cylinderWeight n + 1) * φ (B n i)
  tangent : ∀ v, C.jac φ *ᵥ v = 0 →
    C.jac χ *ᵥ (fun n => t ^ cylinderWeight n * v n) = 0

variable (T : TangentFrame C φ p) (U : TangentFrame C χ q) (t : K)

/-- Logarithmic differential of the change from p = 1 to q = 1. -/
def shiftRow : Fin C.dim → K := fun j => -t * T.H q j

/-- The transported tangent vector is corrected by its scale component
before multiplying each reading by its weight factor. -/
noncomputable def shiftVector (v : Fin C.dim → K) : Fin 17 → K :=
  fun n => t ^ cylinderWeight n * ((T.H *ᵥ v) n + φ (eulerRows n) * (shiftRow (q := q) T t ⬝ᵥ v))

noncomputable def shiftMatrix : Matrix (Fin C.dim) (Fin C.dim) K :=
  fun i j => t ^ cylinderWeight (U.s i) *
    (T.H (U.s i) j + φ (eulerRows (U.s i)) * shiftRow (q := q) T t j)

theorem shiftRow_apply (v : Fin C.dim → K) :
    shiftRow (q := q) T t ⬝ᵥ v = -t * (T.H *ᵥ v) q := by
  simp [shiftRow,mulVec,dotProduct,Finset.mul_sum,mul_assoc]

theorem shiftMatrix_apply (v : Fin C.dim → K) :
    shiftMatrix T U t *ᵥ v = shiftVector (q := q) T t v ∘ U.s := by
  funext i
  simp only [shiftMatrix,shiftVector,Function.comp_apply,mulVec,dotProduct,
    mul_assoc,add_mul,Finset.mul_sum,Finset.sum_add_distrib,mul_add]

variable {t} (w : WeightedChange C φ χ t)
include w

theorem shiftVector_tangent (v : Fin C.dim → K) :
    C.jac χ *ᵥ shiftVector (q := q) T t v = 0 := by
  let a := shiftRow (q := q) T t ⬝ᵥ v
  have h : C.jac φ *ᵥ (T.H *ᵥ v + a • (fun n => φ (eulerRows n))) = 0 := by
    rw [mulVec_add,T.mul_tangent,mulVec_smul,C.euler_tangent φ T.point.hit,smul_zero,add_zero]
  convert w.tangent _ h using 2
  funext n
  simp only [shiftVector,Pi.add_apply,Pi.smul_apply,smul_eq_mul,a]
  rw [mul_comm (φ (eulerRows n))]

include U in
theorem shiftVector_pivot (v : Fin C.dim → K) :
    shiftVector (q := q) T t v q = 0 := by
  have e := w.euler q
  rw [U.point.euler,U.point.weight,pow_one] at e
  rw [shiftVector,shiftRow_apply]
  calc
    _ = t ^ cylinderWeight q * ((T.H *ᵥ v) q - t * φ (eulerRows q) * (T.H *ᵥ v) q) := by ring
    _ = 0 := by rw [← e,one_mul,sub_self,mul_zero]

theorem shiftMatrix_lift (v : Fin C.dim → K) :
    U.H *ᵥ (shiftMatrix T U t *ᵥ v) = shiftVector (q := q) T t v := by
  rw [shiftMatrix_apply]
  exact U.recover (shiftVector_tangent T w v) (shiftVector_pivot T U w v)

theorem shiftMatrix_unit : IsUnit (shiftMatrix T U t) := by
  apply mulVec_injective_iff_isUnit.mp
  intro v u eq
  have e := congrArg U.H.mulVec eq
  rw [shiftMatrix_lift T U w,shiftMatrix_lift T U w] at e
  have cancel (n : Fin 17) :=
    mul_left_cancel₀ (pow_ne_zero (cylinderWeight n) w.nz) (congrFun e n)
  have a := cancel p
  simp only [T.mul_pivot,T.point.euler,one_mul,zero_add] at a
  funext i
  have b := cancel (T.s i)
  rw [T.mul_axis,T.mul_axis,a] at b
  exact add_right_cancel b

theorem shiftMatrix_log {O : Subring K} (reg : ∀ i j, U.H i j ∈ O) (inv : t⁻¹ ∈ O) :
    ∃ b : Fin C.dim → K, (∀ j, b j ∈ O) ∧ b ᵥ* shiftMatrix T U t = shiftRow (q := q) T t := by
  refine ⟨fun j => t⁻¹ * U.H p j,fun j => O.mul_mem inv (reg p j),?_⟩
  funext i
  have a := congrFun (shiftMatrix_lift T U w (Pi.single i 1)) p
  rw [shiftVector,T.point.weight,pow_one,T.mul_pivot,T.point.euler,one_mul,zero_add,
    dotProduct_single_one,mulVec_single_one] at a
  change (∑ j, t⁻¹ * U.H p j * shiftMatrix T U t j i) = _
  simp only [mul_assoc,← Finset.mul_sum]
  change t⁻¹ * (U.H *ᵥ (shiftMatrix T U t)ᵀ i) p = _
  rw [a,inv_mul_cancel_left₀ w.nz]

end Ericksen.AppendixJ
