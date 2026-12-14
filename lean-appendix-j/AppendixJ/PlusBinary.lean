import AppendixJ.PlusPlane
import AppendixJ.PlusExact

namespace Ericksen.AppendixJ.Plus
open MvPolynomial Section Pivot Sweep Filter Topology
noncomputable section
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 240000
local notation "P" => MvPolynomial (Fin 17) ℂ

variable {s u : ℝ} {a : ℂ}

theorem full_le (s u : ℝ) (a : ℂ) : shortSystem s u a ≤ fullSystem s u a := by
  refine sup_le (Ideal.span_le.mpr ?_) le_sup_right
  rintro _ ⟨i,rfl⟩
  have h : Ideal.span (Set.range (translated a ∘ Jet.ambient (Jet.ascending s u))) ≤
      fullSystem s u a := le_sup_left
  apply h
  apply Ideal.subset_span
  refine ⟨Fin.castAdd 486 i,?_⟩
  simp only [Function.comp_apply,Jet.ambient,Fin.append_left]

theorem reduction_exists (c : Domain s u a) (loss : r s u a = -1) :
    ∃ G : Reduction (fullSystem s u a) collisionSlots.free, G.tangent = tangent s u a := by
  have h : firstOrder s u a ≤ fullSystem s u a ⊔ vars 17^2 := by
    refine sup_le (sup_le ((cuts_le s u a).trans ((full_le s u a).trans le_sup_left))
      le_sup_right) (Ideal.span_le.mpr ?_)
    rintro _ ⟨i,rfl⟩
    exact ((full_le s u a).trans (show fullSystem s u a ≤ fullSystem s u a ⊔ vars 17^2
      from le_sup_left)) (raw_mem s u a (seven i))
  refine reduction_of_linear _ (centered s u a) (fun i => h ?_)
  rw [seven_exact c loss]
  exact (show Ideal.span (Set.range (fun j : Fin 17 =>
    X j - bind₁ (X ∘ collisionSlots.free) (tangent s u a j))) ≤ graphIdeal s u a
    from le_sup_right) (Ideal.subset_span (Set.mem_range_self i))

theorem fixed_jet (G : Reduction (fullSystem s u a) collisionSlots.free)
    (e : G.tangent = tangent s u a) {q : Poly 7} (h : q ∈ jets s u a) :
    q ∈ G.jet 1 := by
  obtain ⟨p,hp,high,_,v⟩ := h.2.1
  apply G.discard 1 (G.generator 1 (full_le s u a hp) high)
  rw [Pivot.graph_one,e]
  exact v

def quartics {K : Ideal P} (G : Reduction K collisionSlots.free) :=
  {q : Poly 7 | q.IsHomogeneous 4 ∧ q ∈ G.jet 3}

/-- The remaining restriction is binary. It is only the common zero
on the plane that matters, even at a pole of a chosen formula. -/
def BinaryTest (s u : ℝ) (a : ℂ) :=
  ∃ G : Reduction (fullSystem s u a) collisionSlots.free,
    G.tangent = tangent s u a ∧ ∀ x t : ℂ,
      (∀ q ∈ quartics G, eval (collisionPlane a x t) q = 0) → x = 0 ∧ t = 0

theorem axes_suffice (G : Reduction (fullSystem s u a) collisionSlots.free)
    (e : G.tangent = tangent s u a)
    {f g k : Poly 7} (hf : f ∈ quartics G) (hg : g ∈ quartics G) (hk : k ∈ quartics G)
    (mixed : ∀ x t, eval (collisionPlane a x t) f = 0 → x*t = 0)
    (first : ∀ x, eval (collisionPlane a x 0) g = 0 → x = 0)
    (second : ∀ t, eval (collisionPlane a 0 t) k = 0 → t = 0) : BinaryTest s u a := by
  refine ⟨G,e,fun x t h => ?_⟩
  rcases mul_eq_zero.mp (mixed _ _ (h f hf)) with rfl | rfl
  · exact ⟨rfl,second t (h k hk)⟩
  · exact ⟨first x (h g hg),rfl⟩

theorem plane_isolated (c : Domain s u a) (loss : r s u a = -1)
    (G : Reduction (fullSystem s u a) collisionSlots.free)
    (test : ∀ x t : ℂ, (∀ q ∈ quartics G, eval (collisionPlane a x t) q = 0) → x = 0 ∧ t = 0)
    (v : Fin 7 → ℂ) (h : ∀ q ∈ jets s u a ∪ quartics G, eval v q = 0) : v = 0 := by
  have plane := to_plane c loss v (fun q hq => h q (Or.inl hq))
  obtain ⟨x,t⟩ := test (v 0) (v 6) (fun q hq => by rw [← plane]; exact h q (Or.inr hq))
  rw [plane,x,t]
  funext i
  fin_cases i <;> simp [collisionPlane]

end
end Ericksen.AppendixJ.Plus
