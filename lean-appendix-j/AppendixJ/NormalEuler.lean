import AppendixJ.NormalGrade

namespace Ericksen.AppendixJ.Normal
open MvPolynomial Jet Section Pivot
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 240000
local notation "P" => MvPolynomial (Fin 17) ℂ
local notation "D3" => Fin 3 → ℂ
local notation "V" => Fin 17 → ℂ

theorem grade_b (k) : dilation (bx k) = (1 : ℂ) • bx k := by
  simp [bx,dil_X,wt,point]

theorem grade_q (k) : dilation (qx k) = (2 : ℂ) • qx k := by
  simp [qx,dil_X,wt,point]

theorem grade_t (k) : dilation (tx k) = (3 : ℂ) • tx k := by
  simp [tx,dil_X,wt,point]

variable (d : D3)

theorem grade_y (i k) : dilation (labelJet d bx qx i k) = (2 : ℂ) • labelJet d bx qx i k := by
  simpa only [mul_one] using jet_weight grade_b (by simpa using grade_q) d i k

theorem grade_r (k) : dilation (forceAt d bx qx k) = (3 : ℂ) • forceAt d bx qx k := by
  simpa only [mul_one] using force_weight grade_b (by simpa using grade_q) d k

theorem grade_e (i k) : dilation (second d bx qx tx i k) = (3 : ℂ) • second d bx qx tx i k := by
  fin_cases i <;> fin_cases k <;>
    simp only [second,restore,map_add,dsmul,grade_r,grade_t,smul_add,smul_comm (3 : ℂ)]

theorem dir_b (i k) : spatial d i (bx k) = labelJet d bx qx i k := by
  simp [bx,spatial_X,velocity,point]

theorem dir_q (i k) : spatial d i (qx k) = second d bx qx tx i k := by
  simp [qx,spatial_X,velocity,point]

theorem dir_t (i k) : spatial d i (tx k) = lastField d bx qx tx i k := by
  simp [tx,spatial_X,velocity,point]

theorem as_derivative (i k) : top d bx qx (second d bx qx tx) i k =
    spatial d i (forceAt d bx qx k) := by
  have hb : spatial d i ∘ bx = labelJet d bx qx i := funext (dir_b d i)
  have hq : spatial d i ∘ qx = second d bx qx tx i := funext (dir_q d i)
  rw [top,← hb,← hq,← map_join,diff_chain,eval_forcing]

/-- The bracket of dilation and a spatial derivative, less the
spatial derivative. This vanishes on the bracket and gradient variables. -/
def errorField (i : Fin 3) : Derivation ℂ P P where
  toLinearMap := dilation.toLinearMap.comp (spatial d i).toLinearMap -
    (spatial d i).toLinearMap.comp dilation.toLinearMap - (spatial d i).toLinearMap
  map_one_eq_zero' := by simp
  leibniz' := by
    intro p q
    have coe (D : Derivation ℂ P P) (x) : D.toLinearMap x = D x := rfl
    simp only [LinearMap.sub_apply,LinearMap.comp_apply,coe,
      Derivation.leibniz,smul_eq_mul,map_add]
    ring

theorem error_apply (i : Fin 3) (p : P) : errorField d i p =
    dilation (spatial d i p) - spatial d i (dilation p) - spatial d i p := rfl

theorem grade_top (i k) : dilation (top d bx qx (second d bx qx tx) i k) =
    (4 : ℂ) • top d bx qx (second d bx qx tx) i k := by
  have hb (j) : errorField d i (bx j) = (0:ℂ) • bx j := by
    rw [error_apply,dir_b,grade_y,grade_b,one_smul,dir_b,zero_smul]
    norm_num [two_smul]
  have hq (j) : errorField d i (qx j) = (2*(0:ℂ)) • qx j := by
    rw [error_apply,dir_q,grade_e,grade_q,dsmul,dir_q,mul_zero,zero_smul]
    module
  have h := force_weight hb hq d k
  rw [error_apply,grade_r,dsmul,mul_zero,zero_smul] at h
  rw [as_derivative]
  linear_combination (norm := module) h

theorem grade_transport (i k) : dilation (transport bx (second d bx qx tx) i k) =
    (4 : ℂ) • transport bx (second d bx qx tx) i k := by
  rw [transport_weight grade_b _ (grade_e d)]
  norm_num

theorem grade_last (i k) : dilation (lastField d bx qx tx i k) =
    (4 : ℂ) • lastField d bx qx tx i k := by
  fin_cases i <;> fin_cases k <;> simp only [lastField,terminal,dsmul,map_add,
    grade_top,grade_transport,smul_add,smul_comm (4:ℂ)]

end
end Ericksen.AppendixJ.Normal
