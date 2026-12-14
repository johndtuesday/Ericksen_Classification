import AppendixJ.PivotBound

namespace Ericksen.AppendixJ.Normal
open MvPolynomial Jet Section Pivot
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 240000
local notation "P" => MvPolynomial (Fin 17) ℂ
local notation "D3" => Fin 3 → ℂ
local notation "V" => Fin 17 → ℂ

def atC (a : ℂ) : P →ₐ[ℂ] ℂ := aeval (cylinderPoint a)

def varC (a : ℂ) (z : V) : P →ₗ[ℂ] ℂ :=
  (atC a).toLinearMap.comp (mkDerivation ℂ (C ∘ z)).toLinearMap

variable (a : ℂ) (z : V)

theorem at_X (j : Fin 17) : atC a (X j) = cylinderPoint a j := aeval_X _ _
theorem var_X (j : Fin 17) : varC a z (X j) = z j := by
  simp [varC,atC]

theorem var_mul (p q : P) :
    varC a z (p*q) = atC a p * varC a z q + varC a z p * atC a q := by
  simp [varC,Derivation.leibniz,mul_comm,add_comm]

theorem var_sum (p : P) :
    varC a z p = ∑ j, atC a (pderiv j p) * z j := by
  have e := quotient_polynomial_chain (AlgHom.id ℂ P) (mkDerivation ℂ (C ∘ z)) p
  simp only [AlgHom.id_apply,mkDerivation_X,Function.comp_apply] at e
  simp [varC,e,atC]

def wt : V := point (fun _ => 1) (fun _ => 2) (fun _ => 3)

def dilation : Derivation ℂ P P := mkDerivation ℂ (fun i => wt i • (X i : P))

theorem dil_X (j : Fin 17) : dilation (X j) = wt j • X j := mkDerivation_X _ _ _

def radial (a l : ℂ) (D : Derivation ℂ P P) :=
  ∀ i, atC a (D (X i)) = l * (wt i * cylinderPoint a i)

def transverse (a l : ℂ) (D : Derivation ℂ P P) (z : V) : V :=
  fun i => varC a z (D (X i)) - l * (wt i * z i)

/-- Remove the velocity along the scale ray before linearizing.
Only the values of the remaining derivation on the coordinates enter. -/
theorem split_radial {l : ℂ} {D : Derivation ℂ P P} (r : radial a l D)
    {n : ℂ} {p : P} (e : dilation p = n • p) :
    atC a (D p) = l * n * atC a p ∧
    varC a z (D p) = l * n * varC a z p + varC a (transverse a l D z) p := by
  let T := D - l • dilation
  have t (i) : atC a (T (X i)) = 0 := by
    simp [T,dil_X,r i,map_smul,at_X]
  have v (i) : varC a z (T (X i)) = transverse a l D z i := by
    simp [T,dil_X,var_X,transverse]
  have h := quotient_polynomial_chain (AlgHom.id ℂ P) T p
  simp only [AlgHom.id_apply] at h
  have g : D p = l • n • p + T p := by simp [T,e]
  rw [g,h,map_add,map_add,map_smul,map_smul,map_smul,map_smul,map_sum,map_sum,
    var_sum a (transverse a l D z)]
  simp only [map_mul,var_mul,t,v,mul_zero,add_zero,Finset.sum_const_zero,smul_eq_mul,mul_assoc]
  exact ⟨trivial,trivial⟩

end
end Ericksen.AppendixJ.Normal
