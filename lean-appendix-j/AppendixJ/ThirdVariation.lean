import AppendixJ.QuadVariation

namespace Ericksen.AppendixJ.Third
open MvPolynomial Jet Section Pivot Normal Quadratic
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 12000
local notation "P" => Poly 17
local notation "V" => Fin 17 → ℂ

/-- The homogeneous third term in a displacement from the cylinder. -/
def cube (a : ℂ) (z : V) : P →ₗ[ℂ] ℂ :=
  (3:ℂ)⁻¹ • (quad a z).comp (mkDerivation ℂ (C ∘ z)).toLinearMap

variable (a : ℂ) (z w : V)

theorem cube_X (i) : cube a z (X i) = 0 := by simp [cube,quad_C]
theorem cube_C (r : ℂ) : cube a z (C r) = 0 := by simp [cube]

theorem cube_mul (p q : P) :
    cube a z (p*q) = atC a p * cube a z q + varC a z p * quad a z q +
      quad a z p * varC a z q + cube a z p * atC a q := by
  let D : Derivation ℂ P P := mkDerivation ℂ (C ∘ z)
  have e (r : P) : atC a (D r) = varC a z r := rfl
  have f (r : P) : varC a z (D r) = 2 * quad a z r := by
    change _ = 2 * ((2:ℂ)⁻¹ * varC a z (D r))
    ring
  change (3:ℂ)⁻¹ * quad a z (D (p*q)) = atC a p * ((3:ℂ)⁻¹ * quad a z (D q)) +
    varC a z p * quad a z q + quad a z p * varC a z q + ((3:ℂ)⁻¹ * quad a z (D p)) * atC a q
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_add,quad_mul,quad_mul,e,e,f,f]
  ring

theorem var_minus (p : P) : varC a (z-w) p = varC a z p - varC a w p := by
  simp only [var_sum,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]

theorem parallelogram (p : P) :
    quad a (z-w) p = 2*quad a z p + 2*quad a w p - quad a (z+w) p := by
  induction p using MvPolynomial.induction_on with
  | C r => simp [quad_C]
  | add p q hp hq => simp only [map_add,hp,hq]; ring
  | mul_X p i hp =>
    simp only [quad_mul,quad_X,var_X,hp,var_plus,var_minus,Pi.add_apply,Pi.sub_apply]
    ring

/-- The derivative of the cubic term in direction w. Antisymmetrizing
cancels the term with two copies of w. -/
def odd (g : (V) → ℂ) (v w : V) := (g (v+w) - g (v-w) - 2*g w)/2

theorem odd_mul (p : P) (i : Fin 17) :
    odd (fun v => cube a v (p*X i)) z w =
      odd (fun v => cube a v p) z w * atC a (X i) + quad a z p * w i +
      polar (fun v => quad a v p) z w * z i := by
  simp only [odd,cube_mul,cube_X,quad_X,var_X,Pi.add_apply,Pi.sub_apply,polar,
    parallelogram a z w]
  ring

theorem stationary_third (D : Derivation ℂ P P) (zero : ∀ i, atC a (D (X i)) = 0) (p : P) :
    cube a z (D p) = varC a (fun i => cube a z (D (X i))) p +
      polar (fun v => quad a v p) z (fun i => quad a z (D (X i))) +
      odd (fun v => cube a v p) z (fun i => varC a z (D (X i))) := by
  let t := fun i => varC a z (D (X i))
  let b := fun i => quad a z (D (X i))
  let c := fun i => cube a z (D (X i))
  have val (q : P) : atC a (D q) = 0 ∧ varC a z (D q) = varC a t q := by
    have h := quotient_polynomial_chain (AlgHom.id ℂ P) D q
    simp only [AlgHom.id_apply] at h
    rw [h,map_sum,map_sum,var_sum a t]
    simp only [map_mul,var_mul,zero,mul_zero,add_zero,Finset.sum_const_zero,t,and_self]
  change _ = varC a c p + polar (fun v => quad a v p) z b + odd (fun v => cube a v p) z t
  induction p using MvPolynomial.induction_on with
  | C r => simp [odd,polar,cube_C,quad_C,varC]
  | add p q hp hq =>
    simp only [map_add,hp,hq,polar,odd]
    ring
  | mul_X p i hp =>
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_add,cube_mul,cube_mul,
      (val p).1,(val p).2,zero,hp,stationary a z D zero p,odd_mul]
    simp only [var_mul,polar,quad_mul,var_plus,quad_X,cube_X,var_X,Pi.add_apply,b,c,t]
    ring

/-- Remove the radial velocity before taking a third variation.
No fourth derivative of the differentiated equation is needed. -/
theorem radial_third {l : ℂ} {D : Derivation ℂ P P} (r : radial a l D)
    {n : ℂ} {p : P} (e : dilation p = n • p) :
    cube a z (D p) = l*n*cube a z p + varC a (fun i => cube a z (D (X i))) p +
      polar (fun v => quad a v p) z (fun i => quad a z (D (X i))) +
      odd (fun v => cube a v p) z (Normal.transverse a l D z) := by
  let T := D - l • dilation
  have t (i) : atC a (T (X i)) = 0 := by simp [T,dil_X,r i,map_smul,at_X]
  have b : (fun i => quad a z (T (X i))) = (fun i => quad a z (D (X i))) := by
    funext i
    simp [T,dil_X,quad_X]
  have c : (fun i => cube a z (T (X i))) = (fun i => cube a z (D (X i))) := by
    funext i
    simp [T,dil_X,cube_X]
  have d : (fun i => varC a z (T (X i))) = Normal.transverse a l D z := by
    funext i
    simp [T,dil_X,Normal.transverse,var_X]
  have g : D p = l • n • p + T p := by simp [T,e]
  rw [g,map_add,map_smul,map_smul,stationary_third a z T t,b,c,d,smul_eq_mul,smul_eq_mul,
    ← mul_assoc,add_assoc,add_assoc,add_assoc]

end
end Ericksen.AppendixJ.Third
