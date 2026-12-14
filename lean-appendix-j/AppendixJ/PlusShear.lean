import AppendixJ.PlusRows
import AppendixJ.TiltPowers

namespace Ericksen.AppendixJ.Plus
open MvPolynomial Section Pivot Sweep Filter Topology
noncomputable section
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 240000
local notation "P" => MvPolynomial (Fin 17) ℂ

/-- Carry the two changing linear forms to their values at a, keeping
z₁₅ free. This time the angle is fixed only after transporting the plane. -/
def shear (a t : ℂ) : Fin 7 → Poly 7 :=
  let h := C (1/(2*a) - 1/(2*t))*X 6
  ![X 0,X 1,X 2-h,X 3,X 4+h,X 5,X 6]

theorem shear_center (a : ℂ) (p : Poly 7) : bind₁ (shear a a) p = p := by
  have h : shear a a = X := by funext i; fin_cases i <;> simp [shear]
  rw [h,← aeval_eq_bind₁,aeval_X_left,AlgHom.id_apply]

theorem shear_family {a : ℂ} (h : a ≠ 0) (i : Fin 7) :
    Family a (fun t => shear a t i) := by
  have n := mul_ne_zero (show (2:ℂ) ≠ 0 from two_ne_zero) h
  have g : ContinuousAt (fun t : ℂ => 1/(2*a) - 1/(2*t)) a := by fun_prop (disch := assumption)
  have k := (Family.scalar g).mul (Family.fixed (X (6:Fin 7)))
  fin_cases i
  any_goals exact Family.fixed _
  · exact (Family.fixed _).sub k
  · exact (Family.fixed _).add k

theorem shear_linear (a t : ℂ) (i : Fin 7) : (shear a t i).IsHomogeneous 1 := by
  have h := (isHomogeneous_C (Fin 7) (1/(2*a) - 1/(2*t))).mul
    (isHomogeneous_X ℂ (6:Fin 7))
  fin_cases i
  any_goals exact isHomogeneous_X ℂ _
  · exact (homogeneousSubmodule (Fin 7) ℂ 1).sub_mem (isHomogeneous_X ℂ _) h
  · exact (isHomogeneous_X ℂ _).add h

theorem shear_variables (a t : ℂ) (i : Fin 7) : shear a t i ∈ vars 7 := by
  have vmem (j : Fin 7) : X j ∈ vars 7 := Ideal.subset_span (Set.mem_range_self j)
  have h := (Section.vars 7).mul_mem_left (C (1/(2*a) - 1/(2*t))) (vmem (6:Fin 7))
  fin_cases i
  any_goals exact vmem _
  · exact Ideal.sub_mem _ (vmem _) h
  · exact Ideal.add_mem _ (vmem _) h

theorem carry_plane (a t : ℂ) :
    stageThree t ≤ Ideal.comap (bind₁ (shear a t)) (stageThree a) := by
  have v : bind₁ (shear a t) (L t) = L a := by
    simp only [L,map_add,map_mul,bind₁_C_right,bind₁_X_right]
    rw [show shear a t 4 = X 4+C (1/(2*a)-1/(2*t))*X 6 from rfl,
      show shear a t 6 = X 6 from rfl,map_sub]
    ring
  have w : bind₁ (shear a t) (T t) = T a := by
    simp only [T,map_sub,map_mul,bind₁_C_right,bind₁_X_right]
    rw [show shear a t 2 = X 2-C (1/(2*a)-1/(2*t))*X 6 from rfl,
      show shear a t 6 = X 6 from rfl,map_sub]
    ring
  apply stageThree_le
  · rw [Ideal.mem_comap,bind₁_X_right,show shear a t 5 = X 5 from rfl]
    exact Ideal.subset_span (by simp)
  · rw [Ideal.mem_comap,bind₁_X_right,show shear a t 1 = X 1 from rfl]
    exact Ideal.subset_span (by simp)
  · rw [Ideal.mem_comap,v]; exact Ideal.subset_span (by simp)
  · rw [Ideal.mem_comap,w]; exact Ideal.subset_span (by simp)

end
end Ericksen.AppendixJ.Plus
