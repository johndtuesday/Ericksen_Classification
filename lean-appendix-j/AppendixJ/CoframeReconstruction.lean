import AppendixJ.CoframeSolve0
import AppendixJ.CoframeSolve1
import AppendixJ.CoframeSolve2

namespace Ericksen.AppendixJ
open MvPolynomial
set_option maxHeartbeats 1700000
set_option maxRecDepth 12000

/-- At a simple ruler the 21 geometric equations with six specified
readings force the full array used in the change of labels. -/
theorem SpatialCoframe.reconstruct {s u : ℂ} {x : Fin 17 → ℂ}
    {F : Matrix (Fin 17) (Fin 3) ℂ} (sp : SimpleRuler s 1 u) (h : SpatialCoframe s u x F)
    (i : Fin 3) (j : Fin 9) :
    F (Fin.castAdd 2 (Fin.castAdd 6 j)) i =
      labelJet ![s,1,u] (bracketHead x) (frameSix x) i j := by
  fin_cases i <;> fin_cases j
  · exact SpatialCoframe.read_0_0 sp h
  · exact SpatialCoframe.read_0_1 sp h
  · exact SpatialCoframe.read_0_2 sp h
  · exact SpatialCoframe.read_0_3 h
  · exact SpatialCoframe.read_0_4 sp h
  · exact SpatialCoframe.read_0_5 sp h
  · exact SpatialCoframe.read_0_6 h
  · exact SpatialCoframe.read_0_7 h
  · exact SpatialCoframe.read_0_8 sp h
  · exact SpatialCoframe.read_1_0 sp h
  · exact SpatialCoframe.read_1_1 h
  · exact SpatialCoframe.read_1_2 sp h
  · exact SpatialCoframe.read_1_3 h
  · exact SpatialCoframe.read_1_4 h
  · exact SpatialCoframe.read_1_5 sp h
  · exact SpatialCoframe.read_1_6 sp h
  · exact SpatialCoframe.read_1_7 h
  · exact SpatialCoframe.read_1_8 sp h
  · exact SpatialCoframe.read_2_0 h
  · exact SpatialCoframe.read_2_1 h
  · exact SpatialCoframe.read_2_2 h
  · exact SpatialCoframe.read_2_3 sp h
  · exact SpatialCoframe.read_2_4 sp h
  · exact SpatialCoframe.read_2_5 h
  · exact SpatialCoframe.read_2_6 h
  · exact SpatialCoframe.read_2_7 sp h
  · exact SpatialCoframe.read_2_8 h

/-- The complex scalar coefficients are fixed under each character.
This comparison requires no choice of representative for a residue class. -/
theorem labelJet_character {A : Type} [CommRing A] [Algebra ℂ A] (χ : A →ₐ[ℂ] ℂ)
    (d : Fin 3 → ℂ) (b : Fin 9 → A) (q : Fin 6 → A) (i j) :
    χ (labelJet d b q i j) = labelJet d (χ ∘ b) (χ ∘ q) i j := by
  unfold labelJet
  rw [map_add]
  generalize labelIndex i j = k
  fin_cases k <;> simp [labelPart,labelSymbol,map_smul]

end Ericksen.AppendixJ
