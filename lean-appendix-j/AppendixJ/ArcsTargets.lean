import AppendixJ.ArcsPaths

namespace Ericksen.AppendixJ.ArcJet
open MvPolynomial Jet Section Radix Collision
noncomputable section
set_option maxHeartbeats 28000000
set_option maxRecDepth 30000
set_option synthInstance.maxHeartbeats 280000
variable {s u : ℝ} {a : ℂ}

def extreme (v : Axial.Terms) := v.all (fun z => decide (z.1 = 0 ∨ z.1 = 4))

theorem ends_only (i : Fin 21) : extreme (Axial.source i).axesValues = true := by
  fin_cases i <;> decide +kernel

theorem edge_values {v : Axial.Terms} (h : extreme v = true) (a x t : ℂ) :
    Axial.read a (Axial.monomial (pt x 0)) (edge true v) = Axial.read a (Axial.binary x 0) v ∧
    Axial.read a (Axial.monomial (pt 0 t)) (edge false v) = Axial.read a (Axial.binary 0 t) v := by
  induction v with
  | nil => simp [edge,Axial.read]
  | cons z l ih =>
    rcases z with ⟨k,p⟩
    simp only [extreme,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨hx,ht⟩ := ih h.2
    unfold edge at hx ht ⊢
    rcases h.1 with rfl | rfl <;>
      norm_num [Axial.read,hx,ht,Axial.binary,Axial.monomial,Minus.Sparse.mon,pt,Fin.ofNat'] at hx ht ⊢
    all_goals simp_all

end
end Ericksen.AppendixJ.ArcJet
