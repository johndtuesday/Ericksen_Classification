import AppendixJ.RadixForm

namespace Ericksen.AppendixJ.Radix
noncomputable section
set_option maxHeartbeats 6400000
set_option maxRecDepth 14000

def row0 : Fin 14 → Form :=
  ![(.sub (.add (.sub (.sub (.add (.add (.sub (.add (.mul (.mul (.c 8) (.pow .h 6)) (.pow .u 2)) (.mul (.mul (.c 8) (.pow .h 6)) .u)) (.mul (.mul (.c 52) (.pow .h 5)) (.pow .u 2))) (.mul (.mul (.c 4) (.pow .h 5)) .u)) (.mul (.mul (.c 80) (.pow .h 4)) (.pow .u 2))) (.mul (.mul (.c 60) (.pow .h 4)) .u)) (.mul (.mul (.c 36) (.pow .h 3)) (.pow .u 2))) (.mul (.mul (.c 76) (.pow .h 3)) .u)) (.mul (.mul (.c 28) (.pow .h 2)) .u)),
    (.add (.add (.sub (.add (.add (.add (.sub (.add (.sub (.add (.sub (.add (.mul (.mul (.c 8) (.pow .h 5)) (.pow .u 2)) (.mul (.mul (.c 8) (.pow .h 5)) .u)) (.mul (.mul (.c 44) (.pow .h 4)) (.pow .u 2))) (.mul (.mul (.c 16) (.pow .h 4)) .u)) (.mul (.c 4) (.pow .h 4))) (.mul (.mul (.c 32) (.pow .h 3)) (.pow .u 2))) (.mul (.mul (.c 52) (.pow .h 3)) .u)) (.mul (.c 12) (.pow .h 3))) (.mul (.mul (.c 4) (.pow .h 2)) (.pow .u 2))) (.mul (.mul (.c 24) (.pow .h 2)) .u)) (.mul (.c 12) (.pow .h 2))) (.mul (.mul (.c 4) .h) .u)) (.mul (.c 4) .h)),
    (.sub (.sub (.add (.add (.sub (.sub (.sub (.add (.add (.add (.sub (.sub (.sub (.mul (.mul (.c 28) (.pow .h 5)) (.pow .u 2)) (.mul (.mul (.c 24) (.pow .h 5)) .u)) (.mul (.c 4) (.pow .h 5))) (.mul (.mul (.c 60) (.pow .h 4)) (.pow .u 2))) (.mul (.mul (.c 76) (.pow .h 4)) .u)) (.mul (.c 16) (.pow .h 4))) (.mul (.mul (.c 36) (.pow .h 3)) (.pow .u 2))) (.mul (.mul (.c 84) (.pow .h 3)) .u)) (.mul (.c 24) (.pow .h 3))) (.mul (.mul (.c 4) (.pow .h 2)) (.pow .u 2))) (.mul (.mul (.c 36) (.pow .h 2)) .u)) (.mul (.c 16) (.pow .h 2))) (.mul (.mul (.c 4) .h) .u)) (.mul (.c 4) .h)),
    (.add (.sub (.add (.add (.mul (.mul (.opp (.c 4)) (.pow .h 4)) (.pow .u 2)) (.mul (.mul (.c 4) (.pow .h 4)) .u)) (.mul (.mul (.c 4) (.pow .h 3)) (.pow .u 2))) (.mul (.mul (.c 8) (.pow .h 3)) .u)) (.mul (.mul (.c 4) (.pow .h 2)) .u)),
    (.add (.sub (.add (.add (.sub (.sub (.sub (.add (.mul (.mul (.opp (.c 4)) (.pow .h 5)) (.pow .u 3)) (.mul (.mul (.c 32) (.pow .h 5)) (.pow .u 2))) (.mul (.mul (.c 28) (.pow .h 5)) .u)) (.mul (.mul (.c 8) (.pow .h 4)) (.pow .u 3))) (.mul (.mul (.c 44) (.pow .h 4)) (.pow .u 2))) (.mul (.mul (.c 76) (.pow .h 4)) .u)) (.mul (.mul (.c 12) (.pow .h 3)) (.pow .u 2))) (.mul (.mul (.c 68) (.pow .h 3)) .u)) (.mul (.mul (.c 20) (.pow .h 2)) .u)),
    (.sub (.add (.sub (.sub (.add (.add (.mul (.mul (.opp (.c 8)) (.pow .h 5)) (.pow .u 2)) (.mul (.mul (.c 8) (.pow .h 5)) .u)) (.mul (.mul (.c 16) (.pow .h 4)) (.pow .u 2))) (.mul (.mul (.c 24) (.pow .h 4)) .u)) (.mul (.mul (.c 8) (.pow .h 3)) (.pow .u 2))) (.mul (.mul (.c 24) (.pow .h 3)) .u)) (.mul (.mul (.c 8) (.pow .h 2)) .u)),
    (.sub (.sub (.add (.add (.sub (.sub (.sub (.sub (.add (.mul (.mul (.c 8) (.pow .h 5)) (.pow .u 2)) (.mul (.mul (.c 8) (.pow .h 5)) .u)) (.mul (.mul (.c 4) (.pow .h 4)) (.pow .u 3))) (.mul (.mul (.c 12) (.pow .h 4)) (.pow .u 2))) (.mul (.mul (.c 32) (.pow .h 4)) .u)) (.mul (.mul (.c 8) (.pow .h 3)) (.pow .u 3))) (.mul (.mul (.c 20) (.pow .h 3)) (.pow .u 2))) (.mul (.mul (.c 40) (.pow .h 3)) .u)) (.mul (.mul (.c 16) (.pow .h 2)) (.pow .u 2))) (.mul (.mul (.c 16) (.pow .h 2)) .u)),
    (.add (.add (.sub (.add (.add (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.mul (.mul (.c 12) (.pow .h 5)) (.pow .u 2)) (.mul (.mul (.c 16) (.pow .h 5)) .u)) (.mul (.c 4) (.pow .h 5))) (.mul (.mul (.c 20) (.pow .h 4)) (.pow .u 2))) (.mul (.mul (.c 44) (.pow .h 4)) .u)) (.mul (.c 16) (.pow .h 4))) (.mul (.mul (.c 4) (.pow .h 3)) (.pow .u 2))) (.mul (.mul (.c 36) (.pow .h 3)) .u)) (.mul (.c 24) (.pow .h 3))) (.mul (.mul (.c 4) (.pow .h 2)) (.pow .u 2))) (.mul (.mul (.c 4) (.pow .h 2)) .u)) (.mul (.c 16) (.pow .h 2))) (.mul (.mul (.c 4) .h) .u)) (.mul (.c 4) .h)),
    (.add (.sub (.add (.add (.mul (.mul (.opp (.c 16)) (.pow .h 4)) (.pow .u 2)) (.mul (.mul (.c 16) (.pow .h 4)) .u)) (.mul (.mul (.c 16) (.pow .h 3)) (.pow .u 2))) (.mul (.mul (.c 32) (.pow .h 3)) .u)) (.mul (.mul (.c 16) (.pow .h 2)) .u)),
    (.sub (.add (.sub (.sub (.mul (.mul (.c 2) (.pow .h 4)) (.pow .u 2)) (.mul (.mul (.c 2) (.pow .h 4)) .u)) (.mul (.mul (.c 2) (.pow .h 3)) (.pow .u 2))) (.mul (.mul (.c 4) (.pow .h 3)) .u)) (.mul (.mul (.c 2) (.pow .h 2)) .u)),
    (.add (.sub (.add (.add (.sub (.sub (.add (.sub (.mul (.mul (.opp (.c 8)) (.pow .h 6)) (.pow .u 2)) (.mul (.mul (.c 8) (.pow .h 6)) .u)) (.mul (.mul (.c 52) (.pow .h 5)) (.pow .u 2))) (.mul (.mul (.c 4) (.pow .h 5)) .u)) (.mul (.mul (.c 80) (.pow .h 4)) (.pow .u 2))) (.mul (.mul (.c 60) (.pow .h 4)) .u)) (.mul (.mul (.c 36) (.pow .h 3)) (.pow .u 2))) (.mul (.mul (.c 76) (.pow .h 3)) .u)) (.mul (.mul (.c 28) (.pow .h 2)) .u)),
    (.add (.sub (.add (.add (.mul (.mul (.opp (.c 4)) (.pow .h 3)) (.pow .u 2)) (.mul (.mul (.c 4) (.pow .h 3)) .u)) (.mul (.mul (.c 4) (.pow .h 2)) (.pow .u 2))) (.mul (.mul (.c 8) (.pow .h 2)) .u)) (.mul (.mul (.c 4) .h) .u)),
    (.add (.sub (.add (.add (.sub (.sub (.mul (.mul (.c 8) (.pow .h 5)) (.pow .u 2)) (.mul (.mul (.c 8) (.pow .h 5)) .u)) (.mul (.mul (.c 16) (.pow .h 4)) (.pow .u 2))) (.mul (.mul (.c 24) (.pow .h 4)) .u)) (.mul (.mul (.c 8) (.pow .h 3)) (.pow .u 2))) (.mul (.mul (.c 24) (.pow .h 3)) .u)) (.mul (.mul (.c 8) (.pow .h 2)) .u)),
    (.add (.sub (.add (.add (.sub (.sub (.sub (.add (.mul (.mul (.opp (.c 4)) (.pow .h 5)) (.pow .u 3)) (.mul (.mul (.c 56) (.pow .h 5)) (.pow .u 2))) (.mul (.mul (.c 52) (.pow .h 5)) .u)) (.mul (.mul (.c 8) (.pow .h 4)) (.pow .u 3))) (.mul (.mul (.c 92) (.pow .h 4)) (.pow .u 2))) (.mul (.mul (.c 148) (.pow .h 4)) .u)) (.mul (.mul (.c 36) (.pow .h 3)) (.pow .u 2))) (.mul (.mul (.c 140) (.pow .h 3)) .u)) (.mul (.mul (.c 44) (.pow .h 2)) .u))]

def row1 : Fin 14 → Form :=
  ![(.c 0),
    (.add (.sub (.add (.mul (.mul (.opp (.c 8)) (.pow .h 2)) .u) (.mul (.mul (.c 2) .h) .u)) (.mul (.c 2) .h)) (.c 2)),
    (.add (.mul (.mul (.opp (.c 16)) (.pow .h 3)) .u) (.mul (.mul (.c 16) (.pow .h 2)) .u)),
    (.add (.sub (.add (.mul (.mul (.opp (.c 8)) (.pow .h 2)) .u) (.mul (.mul (.c 2) .h) .u)) (.mul (.c 2) .h)) (.c 2)),
    (.c 0),
    (.sub (.add (.sub (.sub (.add (.mul (.mul (.opp (.c 8)) (.pow .h 3)) .u) (.mul (.mul (.c 10) (.pow .h 2)) .u)) (.mul (.c 2) (.pow .h 2))) (.mul (.mul (.c 2) .h) .u)) (.mul (.c 4) .h)) (.c 2)),
    (.c 0),
    (.sub (.add (.sub (.sub (.add (.mul (.mul (.opp (.c 8)) (.pow .h 3)) .u) (.mul (.mul (.c 10) (.pow .h 2)) .u)) (.mul (.c 2) (.pow .h 2))) (.mul (.mul (.c 2) .h) .u)) (.mul (.c 4) .h)) (.c 2)),
    (.add (.sub (.mul (.mul (.c 4) .h) .u) (.mul (.c 4) .h)) (.c 4)),
    (.c 0),
    (.add (.sub (.add (.add (.sub (.mul (.mul (.c 24) (.pow .h 3)) .u) (.mul (.mul (.c 30) (.pow .h 2)) .u)) (.mul (.c 6) (.pow .h 2))) (.mul (.mul (.c 6) .h) .u)) (.mul (.c 12) .h)) (.c 6)),
    (.c 0),
    (.sub (.mul (.mul (.c 16) (.pow .h 3)) .u) (.mul (.mul (.c 16) (.pow .h 2)) .u)),
    (.add (.sub (.add (.add (.sub (.mul (.mul (.c 24) (.pow .h 3)) .u) (.mul (.mul (.c 30) (.pow .h 2)) .u)) (.mul (.c 6) (.pow .h 2))) (.mul (.mul (.c 6) .h) .u)) (.mul (.c 12) .h)) (.c 6))]

def row2 : Fin 14 → Form :=
  ![(.c 0),
    (.opp (.c 4)),
    (.sub (.c 8) (.mul (.c 8) .h)),
    (.opp (.c 4)),
    (.c 0),
    (.sub (.c 4) (.mul (.c 4) .h)),
    (.c 0),
    (.sub (.c 4) (.mul (.c 4) .h)),
    (.c 0),
    (.c 0),
    (.sub (.mul (.c 12) .h) (.c 12)),
    (.c 0),
    (.sub (.mul (.c 8) .h) (.c 8)),
    (.sub (.mul (.c 12) .h) (.c 12))]

def row3 : Fin 14 → Form :=
  ![(.add (.sub (.add (.add (.sub (.mul (.mul (.opp (.c 16)) (.pow .h 4)) .u) (.mul (.mul (.c 12) (.pow .h 3)) (.pow .u 2))) (.mul (.mul (.c 60) (.pow .h 3)) .u)) (.mul (.mul (.c 12) (.pow .h 2)) (.pow .u 2))) (.mul (.mul (.c 72) (.pow .h 2)) .u)) (.mul (.mul (.c 28) .h) .u)),
    (.add (.add (.sub (.sub (.add (.add (.add (.mul (.mul (.opp (.c 8)) (.pow .h 2)) (.pow .u 2)) (.mul (.mul (.c 4) (.pow .h 2)) .u)) (.mul (.c 4) (.pow .h 2))) (.mul (.mul (.c 4) .h) (.pow .u 2))) (.mul (.mul (.c 8) .h) .u)) (.mul (.c 8) .h)) (.mul (.c 4) .u)) (.c 4)),
    (.sub (.sub (.add (.add (.sub (.sub (.sub (.add (.add (.add (.sub (.mul (.mul (.opp (.c 32)) (.pow .h 4)) .u) (.mul (.mul (.c 16) (.pow .h 3)) (.pow .u 2))) (.mul (.mul (.c 108) (.pow .h 3)) .u)) (.mul (.c 4) (.pow .h 3))) (.mul (.mul (.c 20) (.pow .h 2)) (.pow .u 2))) (.mul (.mul (.c 124) (.pow .h 2)) .u)) (.mul (.c 12) (.pow .h 2))) (.mul (.mul (.c 4) .h) (.pow .u 2))) (.mul (.mul (.c 52) .h) .u)) (.mul (.c 12) .h)) (.mul (.c 4) .u)) (.c 4)),
    (.sub (.add (.sub (.mul (.mul (.opp (.c 8)) (.pow .h 3)) .u) (.mul (.mul (.c 4) (.pow .h 2)) (.pow .u 2))) (.mul (.mul (.c 20) (.pow .h 2)) .u)) (.mul (.mul (.c 12) .h) .u)),
    (.sub (.add (.sub (.sub (.mul (.mul (.c 20) (.pow .h 3)) (.pow .u 2)) (.mul (.mul (.c 20) (.pow .h 3)) .u)) (.mul (.mul (.c 20) (.pow .h 2)) (.pow .u 2))) (.mul (.mul (.c 40) (.pow .h 2)) .u)) (.mul (.mul (.c 20) .h) .u)),
    (.add (.sub (.add (.add (.mul (.mul (.opp (.c 24)) (.pow .h 3)) (.pow .u 2)) (.mul (.mul (.c 24) (.pow .h 3)) .u)) (.mul (.mul (.c 24) (.pow .h 2)) (.pow .u 2))) (.mul (.mul (.c 48) (.pow .h 2)) .u)) (.mul (.mul (.c 24) .h) .u)),
    (.sub (.sub (.add (.add (.mul (.mul (.opp (.c 16)) (.pow .h 3)) .u) (.mul (.mul (.c 16) (.pow .h 2)) (.pow .u 2))) (.mul (.mul (.c 32) (.pow .h 2)) .u)) (.mul (.mul (.c 16) .h) (.pow .u 2))) (.mul (.mul (.c 16) .h) .u)),
    (.add (.add (.sub (.add (.add (.add (.sub (.sub (.sub (.add (.add (.mul (.mul (.opp (.c 32)) (.pow .h 4)) .u) (.mul (.mul (.c 8) (.pow .h 3)) (.pow .u 2))) (.mul (.mul (.c 92) (.pow .h 3)) .u)) (.mul (.c 4) (.pow .h 3))) (.mul (.mul (.c 12) (.pow .h 2)) (.pow .u 2))) (.mul (.mul (.c 84) (.pow .h 2)) .u)) (.mul (.c 12) (.pow .h 2))) (.mul (.mul (.c 4) .h) (.pow .u 2))) (.mul (.mul (.c 20) .h) .u)) (.mul (.c 12) .h)) (.mul (.c 4) .u)) (.c 4)),
    (.add (.sub (.mul (.mul (.c 8) (.pow .h 3)) .u) (.mul (.mul (.c 16) (.pow .h 2)) .u)) (.mul (.mul (.c 8) .h) .u)),
    (.c 0),
    (.sub (.add (.add (.sub (.sub (.mul (.mul (.c 16) (.pow .h 4)) .u) (.mul (.mul (.c 12) (.pow .h 3)) (.pow .u 2))) (.mul (.mul (.c 36) (.pow .h 3)) .u)) (.mul (.mul (.c 12) (.pow .h 2)) (.pow .u 2))) (.mul (.mul (.c 24) (.pow .h 2)) .u)) (.mul (.mul (.c 4) .h) .u)),
    (.sub (.add (.mul (.mul (.opp (.c 4)) .h) (.pow .u 2)) (.mul (.mul (.c 4) .h) .u)) (.mul (.c 4) .u)),
    (.add (.sub (.add (.add (.mul (.mul (.opp (.c 8)) (.pow .h 3)) (.pow .u 2)) (.mul (.mul (.c 8) (.pow .h 3)) .u)) (.mul (.mul (.c 8) (.pow .h 2)) (.pow .u 2))) (.mul (.mul (.c 16) (.pow .h 2)) .u)) (.mul (.mul (.c 8) .h) .u)),
    (.sub (.add (.sub (.sub (.mul (.mul (.c 20) (.pow .h 3)) (.pow .u 2)) (.mul (.mul (.c 20) (.pow .h 3)) .u)) (.mul (.mul (.c 20) (.pow .h 2)) (.pow .u 2))) (.mul (.mul (.c 40) (.pow .h 2)) .u)) (.mul (.mul (.c 20) .h) .u))]

end
end Ericksen.AppendixJ.Radix
