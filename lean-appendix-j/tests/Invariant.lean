import AppendixJ.ConeFromCoframe
import AppendixJ.RealProlongation

open Ericksen.AppendixJ MvPolynomial
local notation "P" => MvPolynomial (Fin 17) ℂ

-- A family supported only at the origin is inadmissible.
example : ¬ HasPuncture (RingHom.ker (eval (0 : Fin 17 → ℂ) : P →+* ℂ)) := by
  rintro ⟨x,hx,nx⟩
  apply nx
  funext j
  simpa using hx (X j) (RingHom.mem_ker.mpr (by simp))

-- The empty word keeps every seed, and two letters act in the printed order.
example (B : Matrix (Fin 17) (Fin 3) P) (p : P) :
    stateDeriv B (some 1) (stateDeriv B (some 2) p) ∈ prolongation B {p} :=
  word_equation B {p} (Set.mem_singleton p) [1,2]

-- The solution reads the fourth free entry from the sixth bracket.
example {s u : ℂ} {x : Fin 17 → ℂ} {F : Matrix (Fin 17) (Fin 3) ℂ}
    (sp : SimpleRuler s 1 u) (h : SpatialCoframe s u x F) : F 5 2 = x 12 := by
  simpa [labelJet,labelPart,labelIndex,finProdFinEquiv,labelSymbol] using h.reconstruct sp 2 5

-- The last coordinate is the derivative of q₄ in the third direction.
example {s u : ℂ} {x : Fin 17 → ℂ} {F : Matrix (Fin 17) (Fin 3) ℂ}
    (h : SpatialCoframe s u x F) : F 13 2 = x 16 := h.selected_last 1

#print axioms PreservesEquations.component
#print axioms MinimalPuncture.prime
#print axioms MinimalPuncture.jacobian_rank
#print axioms MinimalPuncture.fixed
#print axioms InvariantData.exists_orbit
#print axioms SpatialCoframe.reconstruct
#print axioms ComponentFields.from_coframe
#print axioms InvariantData.incidence
#print axioms cone_dimension_from_coframe
#print axioms realWordIdeal_data
