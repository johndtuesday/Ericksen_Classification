import AppendixJ.PlusGraph

namespace Ericksen.AppendixJ.Plus
open MvPolynomial Section Pivot Sweep Filter Topology
noncomputable section
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 240000
local notation "P" => MvPolynomial (Fin 17) ℂ

/-- The actual seven indices in the manuscript, in its order. -/
def seven : Fin 7 → Fin 214 := ![0,7,18,40,52,55,79]

def firstOrder (s u : ℝ) (a : ℂ) : Ideal P :=
  (cuts ⊔ vars 17^2) ⊔ Ideal.span (Set.range (raw s u a ∘ seven))

def graphIdeal (s u a : ℂ) : Ideal P :=
  vars 17^2 ⊔ Ideal.span (Set.range (fun i : Fin 17 =>
    X i - bind₁ (X ∘ collisionSlots.free) (tangent s u a i)))

variable {s u : ℝ} {a : ℂ}

theorem from_seven (s u : ℝ) (a : ℂ) (i : Fin 7) :
    raw s u a (seven i) ∈ firstOrder s u a :=
  (show Ideal.span (Set.range (raw s u a ∘ seven)) ≤ firstOrder s u a from le_sup_right)
    (Ideal.subset_span (Set.mem_range_self i))

theorem seven_span (c : Domain s u a) (loss : r s u a = -1) :
    enlarged s u a ≤ firstOrder s u a := by
  let J := firstOrder s u a
  have small : vars 17^2 ≤ J := le_sup_right.trans le_sup_left
  have base : cuts ≤ J := le_sup_left.trans le_sup_left
  have f (i : Fin 7) : F s u a (seven i) ∈ J := by
    simpa only [sub_add_cancel] using J.add_mem (base (cut_error s u a (seven i)))
      (from_seven s u a i)
  have z : F s u a 40 ∈ J := f 3
  have v := small (residual_small c (Normal.full_trace c.spec))
  change C (ratio s u)*(C (ratio s u+1)*F s u a 40 - F s u a 44) +
    C (4*(ratio s u+1)*(r s u a+1))*deficit (ratio s u) a ∈ J at v
  rw [loss,neg_add_cancel,mul_zero,map_zero,zero_mul,add_zero] at v
  have h := (J.unit_mul_mem_iff_mem ((isUnit_iff_ne_zero.mpr c.data.hp).map C)).mp v
  have m := J.sub_mem (J.mul_mem_left (C (ratio s u+1)) z) h
  rw [sub_sub_cancel] at m
  have j : raw s u a 44 ∈ J := by
    simpa only [sub_sub_cancel] using J.sub_mem m (base (cut_error s u a 44))
  refine sup_le (sup_le (sup_le (Ideal.span_le.mpr ?_) base) small)
    ((Ideal.span_singleton_le_iff_mem _).mpr (f 5))
  rintro _ ⟨i,rfl⟩
  fin_cases i
  exacts [from_seven s u a 0,from_seven s u a 1,from_seven s u a 2,
    from_seven s u a 3,j,from_seven s u a 4,from_seven s u a 6]

theorem graph_le (c : Domain s u a) (loss : r s u a = -1) :
    graphIdeal s u a ≤ firstOrder s u a := by
  refine sup_le (le_sup_right.trans le_sup_left) (Ideal.span_le.mpr ?_)
  rintro _ ⟨i,rfl⟩
  exact seven_span c loss (repaired_terms c loss (Normal.full_trace c.spec) i)

end
end Ericksen.AppendixJ.Plus
