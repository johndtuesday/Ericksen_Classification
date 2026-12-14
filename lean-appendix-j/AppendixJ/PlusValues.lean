import AppendixJ.PlusBinary
import AppendixJ.PlusInterpolation

namespace Ericksen.AppendixJ.Plus
open MvPolynomial Section Pivot Sweep Filter Topology
noncomputable section
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 240000
local notation "P" => MvPolynomial (Fin 17) ℂ

variable {s u : ℝ} {a : ℂ}

/-- After lifting the three quartics, only seven evaluations are
needed. The last two need not have a prescribed normalization. -/
theorem seven_values (G : Reduction (fullSystem s u a) collisionSlots.free)
    (e : G.tangent = tangent s u a)
    {f g k : Poly 7} (hf : f ∈ quartics G) (hg : g ∈ quartics G) (hk : k ∈ quartics G)
    (mixed : ∀ i : Fin 5, eval (collisionPlane a (i.val:ℂ) 1) f = (i.val:ℂ)^2)
    (first : eval (collisionPlane a 1 0) g ≠ 0)
    (second : eval (collisionPlane a 0 1) k ≠ 0) : BinaryTest s u a := by
  apply axes_suffice G e hf hg hk
  · intro x t zero
    by_cases nt : t = 0
    · simp [nt]
    have h := plane_scale hf.1 a (x/t) 1 t
    rw [mul_div_cancel₀ _ nt,mul_one,zero,five_values hf.1 mixed] at h
    have v := (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ nt)
    exact mul_eq_zero_of_left ((div_eq_zero_iff.mp (pow_eq_zero v)).resolve_right nt) t
  · intro x zero
    have h := plane_scale hg.1 a 1 0 x
    rw [mul_one,mul_zero,zero] at h
    exact pow_eq_zero ((mul_eq_zero.mp h.symm).resolve_right first)
  · intro t zero
    have h := plane_scale hk.1 a 0 1 t
    rw [mul_zero,mul_one,zero] at h
    exact pow_eq_zero ((mul_eq_zero.mp h.symm).resolve_right second)

/-- At a pole any number of quartics may be used. On the affine
chart it suffices that their restrictions generate the unit ideal.
A single nonvanishing value treats the remaining point. -/
theorem unit_test (G : Reduction (fullSystem s u a) collisionSlots.free)
    (e : G.tangent = tangent s u a) (Q : Set (Poly 7)) (hq : Q ⊆ quartics G)
    (unit : (1 : Polynomial ℂ) ∈ Ideal.span (dehom a '' Q))
    (inf : ∃ g ∈ quartics G, eval (collisionPlane a 1 0) g ≠ 0) : BinaryTest s u a := by
  refine ⟨G,e,fun x t h => ?_⟩
  by_cases nt : t = 0
  · subst t
    obtain ⟨g,hg,nz⟩ := inf
    have u := plane_scale hg.1 a 1 0 x
    rw [mul_one,mul_zero,h g hg] at u
    exact ⟨pow_eq_zero ((mul_eq_zero.mp u.symm).resolve_right nz),rfl⟩
  have le : Ideal.span (dehom a '' Q) ≤ RingHom.ker (Polynomial.evalRingHom (x/t)) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨q,v,rfl⟩
    have u := plane_scale (hq v).1 a (x/t) 1 t
    rw [mul_div_cancel₀ _ nt,mul_one,h q (hq v)] at u
    change (dehom a q).eval (x/t) = 0
    rw [dehom_eval]
    exact (mul_eq_zero.mp u.symm).resolve_left (pow_ne_zero _ nt)
  have bad := le unit
  rw [RingHom.mem_ker,map_one] at bad
  exact (one_ne_zero bad).elim

end
end Ericksen.AppendixJ.Plus
