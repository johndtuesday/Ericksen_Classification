import AppendixJ.MinusMoving
import AppendixJ.MinusUncut

namespace Ericksen.AppendixJ.Minus
open MvPolynomial Section Sweep Quadratic
open Pivot (ratio gap)
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 10000
local notation "P" => MvPolynomial (Fin 17) ℂ

/-- A scalar coefficient comparison at the central angle, on the whole
nine-dimensional plane. There are no ideal or neighborhood conditions here. -/
def Entry (s u a : ℂ) (j : Fin 22) :=
  ∀ y : Fin 17 → ℂ,
    denominator a (radius s a) j *
      restricted a (quad a (plane a (gap s u) (ratio s u) y) ∘ source s u) (index j) =
        value a (radius s a) y (numerator j)

def Comparison (s u a : ℂ) := ∀ j, Entry s u a j

variable {s u a : ℂ} (on : Bool) (c : Domain s u a) (t : First s u)
    (prog : on = true → radius s a = 1)
include c t prog

theorem initial (j : Fin 22) (e : Entry s u a j) :
    ∃ q, bind₁ (tangent on a (gap s u) (ratio s u))
          (translated a (corrected s u a (index j))) - q ∈ vars 7^3 ∧
      C (denominator a (radius s a) j)*q =
        C (factor a (ratio s u) (index j))*polynomial on a (radius s a) (numerator j) := by
  have flat := begins c.spec t a j
  obtain ⟨l,q,E⟩ := expand a (centered on a (gap s u) (ratio s u))
    (linear on a (gap s u) (ratio s u)) (corrected s u a (index j))
  have zero : l = 0 := by
    apply MvPolynomial.funext
    intro y
    rw [E.linear,flat.2,map_zero]
  refine ⟨q,by simpa only [pull,flat.1,map_zero,zero,sub_zero] using E.error,?_⟩
  apply MvPolynomial.funext
  intro x
  have h := e (restrict on x)
  rw [evaluate_cuts _ _ _ prog,plane_cuts] at h
  rw [map_mul,map_mul,eval_C,eval_C,E.square,evaluate,corrected,adjust_map,
    specialize c.loss,mul_left_comm,h]

theorem relative_row (j : Fin 22) (e : Entry s u a j) :
    germ (ambient on s u a ⊔ vars 17 * transverse^2)
      (bind₁ (free on) (polynomial on a (radius s a) (numerator j))) := by
  let K := ambient on s u a ⊔ vars 17 * transverse^2
  have high (b) := flat_order (begins c.spec t b j)
  have z := central (g := fun b => corrected s u b (index j))
    (corrected_lift on a (ratio s u) (source s u) (index j)) high
  obtain ⟨q,h,v⟩ := initial on c t prog j e
  have ok (i) : free on i ∈ transverse := normal_mem _
  have w := on_graph _ (centered on a (gap s u) (ratio s u)) transverse_le normal_mem ok
    (moving_graph on c t) (high a) z h
  apply unit_germ
  apply (K.unit_mul_mem_iff_mem ((isUnit_iff_ne_zero.mpr
    (factor_ne c.nz c.data.hp c.data.jp (index j))).map C)).mp
  have r := congrArg (bind₁ (free on)) v
  rw [map_mul,map_mul,bind₁_C_right,bind₁_C_right] at r
  rw [← r,← aeval_eq_bind₁]
  exact K.mul_mem_left _ w

theorem relative (e : Comparison s u a)
    (powers : PowerWitness (forms on a (radius s a))
      (Minus.layout on).readings (Minus.layout on).powers) :
    RelativeData (ambient on s u a) (Minus.layout on) := by
  refine ⟨solved on c t,_,powers,?_⟩
  rintro _ ⟨ts,h,rfl⟩
  refine ⟨quadratic on a (radius s a) ts,?_⟩
  change ts ∈ table at h
  rw [table_index,List.mem_ofFn] at h
  obtain ⟨j,rfl⟩ := h
  exact relative_row on c t prog j (e j)

end
end Ericksen.AppendixJ.Minus
