import AppendixJ.NormalBound

namespace Ericksen.AppendixJ.Quadratic
open MvPolynomial Jet Section Pivot Normal
noncomputable section
set_option maxHeartbeats 3800000
set_option maxRecDepth 9000
set_option synthInstance.maxHeartbeats 300000
local notation "P" => MvPolynomial (Fin 17) ℂ
local notation "D3" => Fin 3 → ℂ
local notation "V" => Fin 17 → ℂ

/-- Coefficient of the second power along an affine line through the cylinder. -/
def quad (a : ℂ) (z : V) : P →ₗ[ℂ] ℂ :=
  (2:ℂ)⁻¹ • (varC a z).comp (mkDerivation ℂ (C ∘ z)).toLinearMap

variable (a : ℂ) (z w : V)

theorem quad_X (i) : quad a z (X i) = 0 := by
  simp [quad,varC]

theorem quad_C (r : ℂ) : quad a z (C r) = 0 := by
  simp [quad]

theorem quad_mul (p q : P) : quad a z (p*q) =
    atC a p * quad a z q + varC a z p * varC a z q + quad a z p * atC a q := by
  let D : Derivation ℂ P P := mkDerivation ℂ (C ∘ z)
  change (2:ℂ)⁻¹ * varC a z (D (p*q)) =
    atC a p * ((2:ℂ)⁻¹ * varC a z (D q)) + varC a z p * varC a z q +
    ((2:ℂ)⁻¹ * varC a z (D p)) * atC a q
  have eq (r : P) : atC a (D r) = varC a z r := rfl
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_add,var_mul,var_mul,eq,eq]
  ring

theorem var_plus (p : P) : varC a (z+w) p = varC a z p + varC a w p := by
  simp only [var_sum,Pi.add_apply,mul_add,Finset.sum_add_distrib]

def polar (q : (V) → ℂ) (z w : V) := q (z+w)-q z-q w

/-- If the vector field vanishes at the point, the second variation of a
spatial derivative uses the linearized velocity and its quadratic term. -/
theorem stationary (D : Derivation ℂ P P) (zero : ∀ i, atC a (D (X i)) = 0) (p : P) :
    quad a z (D p) = varC a (fun i => quad a z (D (X i))) p +
      polar (fun v => quad a v p) z (fun i => varC a z (D (X i))) := by
  let t := fun i => varC a z (D (X i))
  let b := fun i => quad a z (D (X i))
  have val (q : P) : atC a (D q) = 0 ∧ varC a z (D q) = varC a t q := by
    have h := quotient_polynomial_chain (AlgHom.id ℂ P) D q
    simp only [AlgHom.id_apply] at h
    rw [h,map_sum,map_sum,var_sum a t]
    simp only [map_mul,var_mul,zero,mul_zero,add_zero,Finset.sum_const_zero,t,and_self]
  change _ = varC a b p + polar (fun v => quad a v p) z t
  unfold polar
  induction p using MvPolynomial.induction_on with
  | C r => simp [quad_C,varC]
  | add p q hp hq =>
    simp only [map_add,hp,hq]
    ring
  | mul_X p i hp =>
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_add,quad_mul,quad_mul,
      (val p).1,(val p).2,zero,hp]
    simp only [var_mul,quad_mul,var_plus,quad_X,var_X,Pi.add_apply]
    simp only [b,t]
    ring


/-- Split off the Euler field, leaving only variations of the velocity. -/
theorem radial_second {l : ℂ} {D : Derivation ℂ P P} (r : radial a l D)
    {n : ℂ} {p : P} (e : dilation p = n • p) :
    quad a z (D p) = l*n*quad a z p + varC a (fun i => quad a z (D (X i))) p +
      polar (fun v => quad a v p) z (Normal.transverse a l D z) := by
  let T := D - l • dilation
  have t (i) : atC a (T (X i)) = 0 := by simp [T,dil_X,r i,map_smul,at_X]
  have b : (fun i => quad a z (T (X i))) = (fun i => quad a z (D (X i))) := by
    ext i
    simp [T,dil_X,quad_X]
  have d : (fun i => varC a z (T (X i))) = Normal.transverse a l D z := by
    ext i
    simp [T,dil_X,Normal.transverse,var_X]
  have g : D p = l • n • p + T p := by simp [T,e]
  rw [g,map_add,map_smul,map_smul,stationary a z T t,b,d,smul_eq_mul,smul_eq_mul,
    ← mul_assoc,add_assoc]

end
end Ericksen.AppendixJ.Quadratic
