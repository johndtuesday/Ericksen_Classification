import AppendixJ.LabelSigns

namespace Ericksen.AppendixJ
set_option maxRecDepth 15000
set_option maxHeartbeats 6500000

theorem LabelFrame.sign_first_1 {A : Type} [CommRing A] [Algebra ℂ A]
    (F : LabelFrame A) (v : Bool) (j : Fin 9) :
    signAxes v F.D 1 (signNine v F.b j) =
      labelJet F.d (signNine v F.b) (readSix (signAxes v F.D) (signNine v F.b)) 1 j := by
  have law (i k) : F.D i (F.b k) = labelJet F.d F.b F.q i k := F.first _ _
  cases v <;> fin_cases j <;>
    dsimp [readSix,selectSix,signAxes,signNine] <;>
    simp only [Derivation.neg_apply,map_neg,law] <;>
    dsimp [labelJet,labelPart,labelSymbol,labelIndex,finProdFinEquiv] <;>
    simp [neg_mul,mul_neg,LabelFrame.q,readSix,selectSix] <;> abel

end Ericksen.AppendixJ
