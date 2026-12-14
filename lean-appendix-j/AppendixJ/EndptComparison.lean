import AppendixJ.EndptMoving
import AppendixJ.EndptFlat
import AppendixJ.EndptPowers

namespace Ericksen.AppendixJ.Ends
open MvPolynomial Jet Section Pivot Normal Quadratic
noncomputable section
set_option maxHeartbeats 16000000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 300000
local notation "P" => MvPolynomial (Fin 17) ℂ
local notation "V" => Fin 17 → ℂ

open Sweep
variable (c : Cut) {s u : ℝ} (spec : Angle.Simple s u)
  (line : c = .gap → height s u = 2)
include spec line

theorem initial (j : Fin 40) (e : Entry s u j) :
    ∃ q, bind₁ (tangent c (half s u))
          (translated 0 (corrected s u 0 (index j))) - q ∈ vars 8^3 ∧
      C (co (denominator j) (height s u) u)*q =
        C (factor (gap s u) (ratio s u) (index j)) *
          polynomial c (height s u) u (numerator j) := by
  have flat := begins spec 0 j
  obtain ⟨l,q,E⟩ := expand 0 (centered c (half s u)) (linear c (half s u))
    (corrected s u 0 (index j))
  have zero : l = 0 := by
    apply MvPolynomial.funext
    intro y
    rw [E.linear,flat.2,map_zero]
  refine ⟨q,by simpa only [pull,flat.1,map_zero,zero,sub_zero] using E.error,?_⟩
  apply MvPolynomial.funext
  intro x
  have h := e (restrict c x)
  rw [evaluate _ _ _ line] at h
  rw [map_mul,map_mul,eval_C,eval_C,E.square,evaluate_graph,h]

theorem relative_row (j : Fin 40) (e : Entry s u j) :
    germ (ambient c s u ⊔ vars 17 * Section.transverse^2)
      (bind₁ (free c) (polynomial c (height s u) u (numerator j))) := by
  let K := ambient c s u ⊔ vars 17 * Section.transverse^2
  have high (b) := Minus.flat_order (begins spec b j)
  have z := Minus.central (g := fun b => corrected s u b (index j))
    (corrected_lift c s u (index j)) high
  obtain ⟨q,h,v⟩ := initial c spec line j e
  have ok (i) : free c i ∈ Section.transverse := normal_mem _
  have w := on_graph _ (centered c (half s u)) transverse_le normal_mem ok
    (moving_graph c spec) (high 0) z h
  apply unit_germ
  have d := Minus.coordinates spec
  apply (K.unit_mul_mem_iff_mem ((isUnit_iff_ne_zero.mpr
    (factor_ne d.hm d.hp d.jp (index j))).map C)).mp
  have r := congrArg (bind₁ (free c)) v
  rw [map_mul,map_mul,bind₁_C_right,bind₁_C_right] at r
  rw [← r,← aeval_eq_bind₁]
  exact K.mul_mem_left _ w

theorem relative (e : Comparison s u) (nz : (gate c).read (height s u) u ≠ 0) :
    RelativeData (ambient c s u) (layout c) := by
  refine ⟨solved c spec,_,powers c nz,?_⟩
  rintro _ ⟨j,rfl⟩
  exact ⟨quadratic c _ _ _,relative_row c spec line j (e j)⟩

end
end Ericksen.AppendixJ.Ends
