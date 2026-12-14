import AppendixJ.FlashSetup

namespace Ericksen.AppendixJ.Collision
open MvPolynomial Jet Section Radix
noncomputable section
set_option maxHeartbeats 40000000
set_option maxRecDepth 32000
set_option synthInstance.maxHeartbeats 260000
variable {s u : ℝ} {a : ℂ}

def w0 : Ratio := ⟨(.c 2), 0⟩
def w1 : Ratio := ⟨(.c 1), 0⟩
def w2 : Ratio := ⟨(.opp (.c 1)), 0⟩
def w3 : Ratio := ⟨(.add (.mul (.c 4) (.pow .h 6)) (.add (.opp (.mul (.c 8) (.pow .h 4))) (.mul (.c 4) (.pow .h 2)))), 1⟩
def w4 : Ratio := ⟨(.opp (.mul (.c 3) (.pow .h 4))), 1⟩
def w5 : Ratio := ⟨(.add (.mul (.c 2) (.pow .h 6)) (.opp (.mul (.c 2) (.pow .h 4)))), 1⟩
def w6 : Ratio := ⟨(.opp (.mul (.c 4) (.pow .h 4))), 1⟩
def w7 : Ratio := ⟨(.add (.pow .h 8) (.add (.opp (.pow .h 6)) (.pow .h 4))), 1⟩
def w8 : Ratio := ⟨(.mul (.c 2) (.pow .h 4)), 1⟩
def w9 : Ratio := ⟨(.pow .h 2), 1⟩
def w10 : Ratio := ⟨(.add (.mul (.c 8) (.pow .h 6)) (.add (.opp (.mul (.c 16) (.pow .h 4))) (.mul (.c 8) (.pow .h 2)))), 1⟩
def w11 : Ratio := ⟨(.add (.mul (.c 8) (.pow .h 4)) (.opp (.mul (.c 8) (.pow .h 2)))), 1⟩
def w12 : Ratio := ⟨(.add (.opp (.mul (.c 4) (.pow .h 4))) (.mul (.c 4) (.pow .h 2))), 1⟩
def w13 : Ratio := ⟨(.c 0), 0⟩
def w14 : Ratio := ⟨(.add (.mul (.c 2) (.pow .h 4)) (.opp (.mul (.c 2) (.pow .h 2)))), 1⟩
def w15 : Ratio := ⟨(.add (.opp (.mul (.c 3) (.pow .h 8))) (.add (.mul (.c 6) (.pow .h 6)) (.opp (.mul (.c 3) (.pow .h 4))))), 1⟩
def w16 : Ratio := ⟨(.add (.opp (.pow .h 4)) (.add (.mul (.c 2) (.pow .h 2)) (.opp (.c 1)))), 1⟩
def w17 : Ratio := ⟨(.opp (.mul (.c 3) (.pow .h 6))), 1⟩
def w18 : Ratio := ⟨(.opp (.mul (.c 4) (.pow .h 6))), 1⟩
def w19 : Ratio := ⟨(.pow .h 8), 1⟩
def w20 : Ratio := ⟨(.mul (.c 2) (.pow .h 6)), 1⟩
def w21 : Ratio := ⟨(.add (.pow .h 6) (.add (.opp (.pow .h 4)) (.pow .h 2))), 1⟩
def w22 : Ratio := ⟨(.add (.opp (.mul (.c 2) (.pow .h 2))) (.c 2)), 0⟩
def w23 : Ratio := ⟨(.add (.mul (.c 2) (.pow .h 2)) (.opp (.c 2))), 0⟩
def w24 : Ratio := ⟨(.opp (.c 2)), 0⟩
def w25 : Ratio := ⟨(.opp (.mul (.c 2) (.pow .h 2))), 0⟩
def w26 : Ratio := ⟨(.mul (.c 2) (.pow .h 2)), 0⟩
def w27 : Ratio := ⟨(.pow .h 2), 0⟩
def w28 : Ratio := ⟨(.c 0), 0⟩
def w29 : Ratio := ⟨(.add (.opp (.mul (.c 2) (.pow .h 8))) (.mul (.c 2) (.pow .h 6))), 1⟩
def w30 : Ratio := ⟨(.add (.opp (.mul (.c 2) (.pow .h 6))) (.mul (.c 2) (.pow .h 4))), 1⟩
def w31 : Ratio := ⟨(.add (.pow .h 10) (.add (.opp (.mul (.c 2) (.pow .h 8))) (.pow .h 6))), 1⟩
def w32 : Ratio := ⟨(.add (.mul (.c 3) (.pow .h 6)) (.add (.opp (.mul (.c 6) (.pow .h 4))) (.mul (.c 3) (.pow .h 2)))), 1⟩
def w33 : Ratio := ⟨(.add (.mul (.c 4) (.pow .h 6)) (.add (.opp (.mul (.c 8) (.pow .h 4))) (.mul (.c 4) (.pow .h 2)))), 1⟩
def w34 : Ratio := ⟨(.add (.pow .h 6) (.opp (.pow .h 4))), 1⟩
def w35 : Ratio := ⟨(.add (.opp (.mul (.c 2) (.pow .h 6))) (.add (.mul (.c 4) (.pow .h 4)) (.opp (.mul (.c 2) (.pow .h 2))))), 1⟩
def w36 : Ratio := ⟨(.add (.opp (.mul (.c 3) (.pow .h 8))) (.mul (.c 3) (.pow .h 6))), 1⟩
def w37 : Ratio := ⟨(.add (.add (.pow .h 6) (.opp (.mul (.c 2) (.pow .h 4)))) (.add (.mul (.c 2) (.pow .h 2)) (.opp (.c 1)))), 1⟩
def w38 : Ratio := ⟨(.add (.opp (.mul (.c 8) (.pow .h 4))) (.mul (.c 8) (.pow .h 2))), 1⟩
def w39 : Ratio := ⟨(.add (.pow .h 2) (.opp (.c 1))), 0⟩
def w40 : Ratio := ⟨(.add (.pow .h 6) (.opp (.pow .h 4))), 1⟩
def w41 : Ratio := ⟨(.add (.opp (.mul (.c 2) (.pow .h 8))) (.add (.mul (.c 4) (.pow .h 6)) (.opp (.mul (.c 2) (.pow .h 4))))), 1⟩
def w42 : Ratio := ⟨(.add (.add (.pow .h 10) (.opp (.mul (.c 2) (.pow .h 8)))) (.add (.mul (.c 2) (.pow .h 6)) (.opp (.pow .h 4)))), 1⟩
def w43 : Ratio := ⟨(.add (.opp (.mul (.c 3) (.pow .h 4))) (.mul (.c 3) (.pow .h 2))), 1⟩
def w44 : Ratio := ⟨(.add (.mul (.c 2) (.pow .h 6)) (.add (.opp (.mul (.c 4) (.pow .h 4))) (.mul (.c 2) (.pow .h 2)))), 1⟩
def w45 : Ratio := ⟨(.add (.mul (.c 8) (.pow .h 6)) (.add (.opp (.mul (.c 16) (.pow .h 4))) (.mul (.c 8) (.pow .h 2)))), 1⟩
def w46 : Ratio := ⟨(.add (.mul (.c 8) (.pow .h 4)) (.opp (.mul (.c 8) (.pow .h 2)))), 1⟩
def w47 : Ratio := ⟨(.opp (.c 1)), 0⟩
def w48 : Ratio := ⟨(.add (.opp (.mul (.c 2) (.pow .h 2))) (.c 2)), 0⟩
def w49 : Ratio := ⟨(.opp (.mul (.c 2) (.pow .h 2))), 0⟩
def w50 : Ratio := ⟨(.add (.opp (.mul (.c 4) (.pow .h 4))) (.mul (.c 4) (.pow .h 2))), 1⟩
def w51 : Ratio := ⟨(.mul (.c 2) (.pow .h 4)), 1⟩
def w52 : Ratio := ⟨(.add (.opp (.mul (.c 2) (.pow .h 6))) (.mul (.c 2) (.pow .h 4))), 1⟩
def w53 : Ratio := ⟨(.opp (.mul (.c 8) (.pow .h 6))), 1⟩
def w54 : Ratio := ⟨(.add (.mul (.c 2) (.pow .h 8)) (.opp (.mul (.c 2) (.pow .h 6)))), 1⟩
def w55 : Ratio := ⟨(.mul (.c 8) (.pow .h 6)), 1⟩
def w56 : Ratio := ⟨(.mul (.c 2) (.pow .h 6)), 1⟩
def w57 : Ratio := ⟨(.mul (.c 2) (.pow .h 4)), 1⟩
def w58 : Ratio := ⟨(.opp (.mul (.c 8) (.pow .h 6))), 1⟩
def w59 : Ratio := ⟨(.mul (.c 8) (.pow .h 6)), 1⟩
def w60 : Ratio := ⟨(.add (.mul (.c 2) (.pow .h 8)) (.opp (.mul (.c 2) (.pow .h 6)))), 1⟩
def w61 : Ratio := ⟨(.mul (.c 16) (.pow .h 12)), 2⟩
def w62 : Ratio := ⟨(.opp (.mul (.c 4) (.pow .h 6))), 1⟩
def w63 : Ratio := ⟨(.pow .h 2), 0⟩
def w64 : Ratio := ⟨(.opp (.mul (.c 4) (.pow .h 4))), 1⟩
def w65 : Ratio := ⟨(.mul (.c 8) (.pow .h 4)), 1⟩
def w66 : Ratio := ⟨(.add (.opp (.mul (.c 2) (.pow .h 2))) (.c 2)), 0⟩
def w67 : Ratio := ⟨(.opp (.mul (.c 2) (.pow .h 6))), 1⟩
def w68 : Ratio := ⟨(.opp (.mul (.c 8) (.pow .h 4))), 1⟩
def w69 : Ratio := ⟨(.opp (.mul (.c 2) (.pow .h 2))), 0⟩
def w70 : Ratio := ⟨(.opp (.mul (.c 2) (.pow .h 4))), 1⟩
def w71 : Ratio := ⟨(.add (.opp (.mul (.c 2) (.pow .h 8))) (.mul (.c 2) (.pow .h 6))), 1⟩
def w72 : Ratio := ⟨(.mul (.c 2) (.pow .h 6)), 1⟩

end
end Ericksen.AppendixJ.Collision
