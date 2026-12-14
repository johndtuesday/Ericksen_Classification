import Ericksen.CyclicBracketJetFormula

namespace Ericksen.Plane
noncomputable section
open Frame Local Compatibility
variable {A : Type*} [CommRing A] [Algebra ℝ A]
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

/-- All nine bracket-coordinate derivatives in cyclic direction 1 commute
with the published first reconstruction at simple nonzero spectrum. -/
theorem cyclic_second_bracket_jet (d : V) (sp : Spectrum d) (b : Fin 9 → A) (q : Fin 6 → A) (j : Fin 9) :
    cyclicBracketJetLaw d b q 1 j := by
  fin_cases j
  all_goals unfold cyclicBracketJetLaw
  all_goals rw [cycle_stored_q_entries]
  all_goals dsimp [cycleBracketReadings,bracketJetValue,nRow,expandedFirst,idx,finProdFinEquiv,
    Spectrum.nextIndex,ratio,row,Function.comp]
  all_goals try simp only [neg_mul,mul_neg,neg_neg,mul_comm]
  all_goals match_scalars
  all_goals field_simp [sp.unit0,sp.unit1,sp.unit2,sp.gap01,sp.gap02,sp.gap12,
    sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp sp.gap01)),sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp sp.gap02)),
    sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp sp.gap12))] <;> ring

end
end Ericksen.Plane
