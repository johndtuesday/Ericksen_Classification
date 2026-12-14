import AppendixJ.LabelJet

namespace Ericksen.AppendixJ
set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

theorem planar_jet_2 {A : Type*} [CommRing A] [Algebra ℂ A]
    (d : Fin 3 → ℂ) (sp : SimpleRuler (d 0) (d 1) (d 2)) (b : Fin 9 → A) (q : Fin 6 → A)
    (j : Fin 9) :
    planarNine (labelJet d b q (planarAxes 2)) j =
      labelJet (d ∘ planarAxes) (planarNine b)
        (selectSix fun k => planarNine (labelJet d b q (planarAxes k))) 2 j := by
  fin_cases j
  all_goals dsimp [planarNine,planarAxes,selectSix,labelJet,labelPart,labelSymbol,labelIndex,
    finProdFinEquiv,labelRatio,Function.comp]
  all_goals try simp only [neg_mul,mul_neg,neg_neg,mul_comm]
  all_goals match_scalars
  all_goals field_simp [sp.a,sp.b,sp.c,sub_ne_zero.mpr sp.ab,sub_ne_zero.mpr sp.bc,
    sub_ne_zero.mpr sp.ca,sub_ne_zero.mpr sp.ab.symm,sub_ne_zero.mpr sp.bc.symm,
    sub_ne_zero.mpr sp.ca.symm] <;> ring

end Ericksen.AppendixJ
