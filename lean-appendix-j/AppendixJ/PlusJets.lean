import AppendixJ.PlusComparisons
import AppendixJ.PlusMoving

namespace Ericksen.AppendixJ.Plus
open MvPolynomial Section Pivot Sweep Filter Topology
noncomputable section
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 240000
local notation "P" => MvPolynomial (Fin 17) ℂ

variable {s u : ℝ} {a : ℂ}

def jets (s u : ℝ) (a : ℂ) : Set (Poly 7) :=
  {q | q.IsHomogeneous 2 ∧
    (∃ f ∈ shortSystem s u a, agrees (tangent s u a) f 2 q) ∧
    germ (ambient s u a ⊔ vars 17 * transverse^2) (bind₁ sevenFree q)}

/-- Specialize the complete second-order jet, then identify its value
modulo I. The estimate in the moving ideal precedes use of the graph. -/
theorem specialize_jet (c : Domain s u a) (loss : r s u a = -1)
    {f : ℂ → P} {b : ℂ → Poly 7} {I : Ideal (Poly 7)}
    (h : Row s u a f) (k : Family a b)
    (ordinary : ∀ t, Chart s u t → matchJet s u t (f t) (b t) I) :
    ∃ q ∈ jets s u a, q-b a ∈ I := by
  have mem : ∀ᶠ t in 𝓝[≠] a, (bind₁ (tangent s u t) (f t),b t) ∈ compatible I := by
    filter_upwards [c.near] with t ct
    obtain ⟨_,v,w⟩ := ordinary t ct
    exact agree v.2.1 v.2.2 w
  obtain ⟨q,hom,val,eq⟩ := compare_at (h.pullback c) k mem
  obtain ⟨high,zero⟩ := h.limit c (d := 2) (fun t ct => (ordinary t ct).choose_spec.1.1)
  refine ⟨q,⟨hom,⟨f a,h.member,high,hom,val⟩,unit_germ ?_⟩,eq⟩
  have small : aeval cut (f a) ∈ ambient s u a ⊔ vars 17 * transverse^2 := by
    rw [aeval_eq_bind₁,h.fixed]
    exact zero
  rw [← aeval_eq_bind₁]
  exact on_graph (tangent s u a) (centered s u a) transverse_le cut_mem
    seven_normal (moving_graph c loss) high small val

theorem middle_family {m : ℂ} (an : a ≠ 0) (i : Fin 5) :
    Family a (fun t => C (multiples t i)*middle t m i) := by
  apply Family.mul
  · apply Family.scalar
    fin_cases i <;> simp [multiples] <;> fun_prop
  have n := pow_ne_zero 2 an
  fin_cases i <;> simp [middle,block]
  all_goals
    repeat' first | exact Family.fixed _ | apply Family.scalar; fun_prop (disch := assumption) | apply Family.add | apply Family.sub | apply Family.mul

theorem side_family (s u : ℝ) (an : a ≠ 0) :
    Family a (fun t => C (nextFactor s u t)*L t^2) := by
  apply Family.mul (Family.scalar (next_cont s u a))
  have nz := mul_ne_zero (show (2:ℂ) ≠ 0 from two_ne_zero) an
  unfold L
  apply Family.pow
  apply Family.add (Family.fixed _)
  apply Family.mul _ (Family.fixed _)
  apply Family.scalar
  fun_prop (disch := assumption)

end
end Ericksen.AppendixJ.Plus
