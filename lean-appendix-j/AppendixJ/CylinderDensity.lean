import AppendixJ.CylinderParameters

namespace Ericksen.AppendixJ
open MvPolynomial

/-- The real parameter plane is Zariski dense in each complex cylinder
cone. Restrict to a polynomial line twice, once in each independent
bracket parameter. This includes both chart boundaries. -/
theorem cylinder_complexification (m : Fin 3) (I : Ideal (MvPolynomial (Fin 17) ℂ))
    (realPoints : ∀ a b : ℝ, ∀ f ∈ I, eval (cylinderState m (a : ℂ) (b : ℂ)) f = 0)
    (a b : ℂ) : ∀ f ∈ I, eval (cylinderState m a b) f = 0 := by
  have many : (Set.range ((↑) : ℝ → ℂ)).Infinite := Set.infinite_range_of_injective Complex.ofReal_injective
  have first (v : ℝ) (u : ℂ) : ∀ f ∈ I, eval (cylinderState m u (v : ℂ)) f = 0 := by
    let L := cylinderState m (Polynomial.X : Polynomial ℂ) (Polynomial.C (v : ℂ))
    have atLine (z : ℂ) : (fun i => (L i).eval z) = cylinderState m z (v : ℂ) := by
      funext i
      simpa [L] using cylinderState_map (Polynomial.evalRingHom z) m Polynomial.X (Polynomial.C (v : ℂ)) i
    rw [← atLine]
    apply polynomial_line_containment L I _ many
    rintro _ ⟨r,rfl⟩
    rw [atLine]
    exact realPoints r v
  let L := cylinderState m (Polynomial.C a) (Polynomial.X : Polynomial ℂ)
  have atLine (z : ℂ) : (fun i => (L i).eval z) = cylinderState m a z := by
    funext i
    simpa [L] using cylinderState_map (Polynomial.evalRingHom z) m (Polynomial.C a) Polynomial.X i
  rw [← atLine]
  apply polynomial_line_containment L I _ many
  rintro _ ⟨r,rfl⟩
  rw [atLine]
  exact first r a

end Ericksen.AppendixJ
