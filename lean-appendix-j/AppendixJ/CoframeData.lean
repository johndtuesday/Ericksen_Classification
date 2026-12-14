import AppendixJ.ComponentLabels

namespace Ericksen.AppendixJ
variable {s u : ℂ} {x : Fin 17 → ℂ} {F : Matrix (Fin 17) (Fin 3) ℂ}
  (h : SpatialCoframe s u x F)

/-- The quadratic expansion is recovered from the geometric equations
with the original six readings fixed. The linear combinations follow
FrameCoefficients.aRight in Jacobi, curvature, and curl order. -/
noncomputable def frameSix (x : Fin 17 → ℂ) (j : Fin 6) : ℂ :=
  x (Fin.castAdd 2 (Fin.natAdd 9 j))

include h

theorem SpatialCoframe.selected_six (j : Fin 6) :
    selectSix (fun i k => F (Fin.castAdd 2 (Fin.castAdd 6 k)) i) j = frameSix x j := by
  obtain ⟨a,b,c,d,e,f,_,_⟩ := h.selected
  fin_cases j
  · exact a.symm
  · exact b.symm
  · exact c.symm
  · exact d.symm
  · exact e.symm
  · exact f.symm

theorem SpatialCoframe.selected_last (j : Fin 2) :
    F (Fin.castAdd 2 (Fin.natAdd 9 (![0,4] j : Fin 6))) 2 = x (Fin.natAdd 15 j) := by
  obtain ⟨_,_,_,_,_,_,a,b⟩ := h.selected
  fin_cases j
  · exact a.symm
  · exact b.symm

end Ericksen.AppendixJ
