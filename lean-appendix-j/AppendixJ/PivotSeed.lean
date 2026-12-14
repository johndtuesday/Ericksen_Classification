import AppendixJ.PivotDiff
import Mathlib.Algebra.TrivSqZeroExt

namespace Ericksen.AppendixJ.Pivot
open MvPolynomial Jet Section TrivSqZeroExt
noncomputable section
set_option maxHeartbeats 5500000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 280000

def mask {M : Type} [Zero M] (z : Fin 17 → M) (i : Fin 17) :=
  if i = 0 ∨ i = 1 ∨ i = 4 then 0 else z i

variable {M : Type} [AddCommGroup M] [Module ℂᵐᵒᵖ M] [Module ℂ M] [IsCentralScalar ℂ M]

def inc (z : Fin 17 → M) : Fin 17 → TrivSqZeroExt ℂ M := fun i => inr (mask z i)

theorem on_seed {s u : ℝ} (a : ℂ) (spec : Angle.Simple s u) (z : Fin 17 → M) :
    aeval (inc z) (raw s u a 0) =
      (-4 : ℂ) • inr (a^2 • z 3 + a • z 6 + a • z 10 + gap s u • (z 7+z 11)) := by
  have ne := sub_ne_zero.mpr spec.su
  have s1 := sub_ne_zero.mpr spec.s1
  have u1 := sub_ne_zero.mpr (Ne.symm spec.u1)
  have r : labelRatio (ascending s u) ≠ 0 := div_ne_zero s1 u1
  have t : labelRatio (ascending s u)+1 ≠ 0 := by
    change ((s:ℂ)-1)/(1-u)+1 ≠ 0
    field_simp [u1]
    exact ne
  rw [first_seed,translated,aeval_bind₁]
  dsimp [forceAt,pairAt,left,right,labelIndex,finProdFinEquiv,labelPart,transport,labelCoeff]
  simp only [diff_add,diff_smul,diff_pair,Fin.sum_univ_three]
  dsimp [labelJet,labelPart,labelSymbol,labelIndex,finProdFinEquiv,labelCoeff]
  simp only [map_smul,map_add,map_sub,map_mul,map_zero,bx,qx,aeval_X]
  ext
  · simp [labelJet,labelPart,labelSymbol,labelIndex,finProdFinEquiv,inc,mask,bx,qx,
      cylinderPoint,cylinderPolynomials,op_smul_eq_smul,Algebra.algebraMap_eq_smul_one]
  · simp [labelJet,labelPart,labelSymbol,labelIndex,finProdFinEquiv,inc,mask,bx,qx,
      cylinderPoint,cylinderPolynomials,op_smul_eq_smul,Algebra.algebraMap_eq_smul_one]
    have e : labelRatio (ascending s u)+1 = ((s:ℂ)-u)/(1-u) := by
      change ((s:ℂ)-1)/(1-u)+1 = _
      field_simp [u1]
    simp only [show ascending s u 0 = (s:ℂ) from rfl,
      show ascending s u 1 = 1 from rfl,show ascending s u 2 = (u:ℂ) from rfl,e,gap]
    have opp (b : ℂᵐᵒᵖ) (x : M) : b • x = MulOpposite.unop b • x :=
      op_smul_eq_smul (MulOpposite.unop b) x
    try simp only [opp,MulOpposite.unop_op,MulOpposite.unop_add,MulOpposite.unop_mul,
      MulOpposite.unop_neg,MulOpposite.unop_zero,MulOpposite.unop_one,MulOpposite.unop_sub]
    match_scalars
    all_goals simp [show labelRatio (ascending s u) = ((s:ℂ)-1)/(1-u) from rfl]
    all_goals field_simp (config := {maxDischargeDepth := 36}) [ne,s1,u1,spec.s0,spec.u0]
    all_goals ring

end
end Ericksen.AppendixJ.Pivot
