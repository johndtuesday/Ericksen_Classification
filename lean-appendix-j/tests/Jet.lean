import AppendixJ.JetBound
open Ericksen.AppendixJ MvPolynomial
open scoped BigOperators
local notation "P" => MvPolynomial (Fin 17) ℂ

-- The normalized bracket at the distinguished center has 8 zero derivatives.
example {s u v w : ℂ} (h : SimpleRuler s 1 u) (n : jointNullCenter s u ![1,v,w]) :
    ∀ i, eval (heisenbergState v w) (Jet.rows ![s,1,u] i) = 0 :=
  Jet.center_equations h n

-- Endpoints of the two lower blocks and both derivative levels.
example : Jet.seedIndex 0 = 0 ∧ Jet.seedIndex 6 = 10 ∧ Jet.seedIndex 7 = 11 ∧
    Jet.seedIndex 51 = 55 := by decide

example (d : Fin 3 → ℂ) :
    Jet.ambient d 52 = Jet.defect d 0 1 (Jet.tx 0) ∧
    Jet.ambient d 57 = Jet.defect d 1 2 (Jet.tx 1) := ⟨rfl,rfl⟩

example (d : Fin 3 → ℂ) :
    Jet.ambient d 58 = Jet.spatial d 0 (Jet.seeds d 0) ∧
    Jet.ambient d 213 = Jet.spatial d 2 (Jet.seeds d 51) :=
  ⟨Jet.first_at d 0 0,Jet.first_at d 51 2⟩

example (d : Fin 3 → ℂ) :
    Jet.ambient d 214 = Jet.spatial d 0 (Jet.ambient d 52) ∧
    Jet.ambient d 699 = Jet.spatial d 2 (Jet.ambient d 213) :=
  ⟨Jet.extra_at d 0 0,Jet.extra_at d 161 2⟩

-- No generation or domain hypothesis is needed for row membership.
example {A : Type} [CommRing A] [Algebra ℂ A] (F : LabelFrame A) :
    Jet.finiteIdeal F.d ≤ F.relations := Jet.finite_le F

#print axioms Jet.necessary
#print axioms Jet.center_matrix
#print axioms Jet.frame_tangent
#print axioms Jet.terminal_image
#print axioms Jet.ambient_needed
#print axioms Jet.normal_cut
#print axioms Jet.finite_dimension
