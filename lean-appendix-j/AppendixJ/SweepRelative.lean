import AppendixJ.SweepWeights
import AppendixJ.SweepSquares

namespace Ericksen.AppendixJ.Sweep
open MvPolynomial Section Pivot
noncomputable section
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 240000
local notation "P" => MvPolynomial (Fin 17) ℂ

variable {s u : ℝ} {a : ℂ} {q : Fin 214 → Poly 7} (c : Chart s u a)
    (data : Quadratics s u a (coefficients s u a) q)
include c data

theorem jet (i : Fin 214) (hi : i ∈ indices) :
    (bind₁ restrictToSix (q i)).IsHomogeneous 2 ∧
    germ (system s u a ⊔ vars 17 * transverse^2)
      (bind₁ freeSix (bind₁ restrictToSix (q i))) := by
  obtain ⟨high,hom,val⟩ := data.check i hi
  refine ⟨quadratic hom,unit_germ ?_⟩
  have zero : aeval cut (corrected s u a (coefficients s u a) i) ∈
      system s u a ⊔ vars 17 * transverse^2 := by
    rw [aeval_eq_bind₁,corrected,show cutVar = cut from rfl,again]
    exact uniform c i hi
  have h := on_graph (tangent s u a) (centered s u a) transverse_le cut_mem
    free_normal (graph c) high zero val
  rw [aeval_eq_bind₁] at h
  rw [bind₁_bind₁]
  exact h

theorem all_jets {f : Poly 7} (hf : f ∈ listQ q) :
    (bind₁ restrictToSix f).IsHomogeneous 2 ∧
    germ (system s u a ⊔ vars 17 * transverse^2)
      (bind₁ freeSix (bind₁ restrictToSix f)) := by
  rcases hf with (rfl|rfl|rfl|rfl) | ⟨i,rfl⟩
  · exact jet c data 156 (Or.inl (by simp))
  · exact jet c data 51 (Or.inl (by simp))
  · exact jet c data 55 (Or.inl (by simp))
  · exact jet c data 178 (Or.inl (by simp))
  · exact jet c data (five i) (Or.inr (Set.mem_range_self _))

omit data in
/-- J.7.2 for the actual first ambient list. The moving parameter is
free. There is no hypothesis on any further ordinary factor. -/
theorem ordinary : Relative s u a (layout a) := by
  obtain ⟨g,h⟩ := Pencil.nine c 0
  refine ⟨solved_rows c,(bind₁ restrictToSix) '' listQ g,six c h.table,?_⟩
  rintro _ ⟨p,hp,rfl⟩
  exact all_jets c h hp

end
end Ericksen.AppendixJ.Sweep
