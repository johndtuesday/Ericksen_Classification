import AppendixJ.JetDeterminants

namespace Ericksen.AppendixJ.Jet
noncomputable section
set_option maxHeartbeats 6800000
set_option maxRecDepth 17000

/-- Direct substitution in the coframe reconstruction. No reality
condition is imposed on either square root. -/
theorem still_jet_0 {s u v w : ℂ} (sp : SimpleRuler s 1 u)
    (null : jointNullCenter s u ![1,v,w]) :
    labelJet ![s,1,u] (centerHead v w) 0 0 = 0 := by
  have nu := sub_ne_zero.mpr sp.bc.symm
  have hs := sub_ne_zero.mpr sp.ab
  have hu := sub_ne_zero.mpr sp.bc
  have hsu := sub_ne_zero.mpr sp.ca.symm
  obtain ⟨a,b⟩ := (normalized_center_iff sp.bc.symm
    (div_mul_cancel₀ (s-1) nu).symm v w).mp null
  have a3 : v^3 = ((s-1)/(u-1)-1)*v := by rw [← a]; ring
  have b3 : w^3 = (-((s-1)/(u-1)))*w := by rw [← b]; ring
  have a4 : v^4 = ((s-1)/(u-1)-1)^2 := by rw [← a]; ring
  have b4 : w^4 = (-((s-1)/(u-1)))^2 := by rw [← b]; ring
  generalize hh : (s-1)/(u-1) = z at a b a3 b3 a4 b4
  have eq : s = 1 + z*(u-1) := by rw [← hh,div_mul_cancel₀ _ nu]; ring
  funext j
  fin_cases j <;>
    simp [labelJet,labelPart,labelSymbol,labelIndex,finProdFinEquiv,centerHead,smul_eq_mul]
  all_goals
    try field_simp (config := {maxDischargeDepth := 32}) [sp.a,sp.c,hs,hu,hsu,nu]
  all_goals ring_nf
  all_goals try simp only [a,b,a3,b3,a4,b4]
  all_goals try rw [eq]
  all_goals ring

end
end Ericksen.AppendixJ.Jet
