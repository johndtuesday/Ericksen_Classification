import AppendixJ.RadixForm

namespace Ericksen.AppendixJ.Radix
noncomputable section
set_option maxHeartbeats 6400000
set_option maxRecDepth 14000

def row8 : Fin 14 → Form :=
  ![(.add (.mul (.opp (.c 40)) (.pow .h 2)) (.mul (.c 40) .h)),
    (.mul (.opp (.c 12)) .h),
    (.c 0),
    (.mul (.opp (.c 12)) .h),
    (.sub (.mul (.c 20) (.pow .h 2)) (.mul (.c 20) .h)),
    (.add (.mul (.opp (.c 12)) (.pow .h 2)) (.mul (.c 12) .h)),
    (.c 0),
    (.sub (.mul (.c 8) (.pow .h 2)) (.mul (.c 8) .h)),
    (.mul (.opp (.c 4)) .h),
    (.c 0),
    (.add (.mul (.opp (.c 4)) (.pow .h 2)) (.mul (.c 4) .h)),
    (.c 0),
    (.c 0),
    (.sub (.mul (.c 36) (.pow .h 2)) (.mul (.c 36) .h))]

def row9 : Fin 14 → Form :=
  ![(.sub (.add (.sub (.sub (.add (.add (.sub (.add (.mul (.mul (.c 6) (.pow .h 5)) (.pow .u 2)) (.mul (.mul (.c 2) (.pow .h 5)) .u)) (.mul (.mul (.c 30) (.pow .h 4)) (.pow .u 2))) (.mul (.mul (.c 10) (.pow .h 4)) .u)) (.mul (.mul (.c 42) (.pow .h 3)) (.pow .u 2))) (.mul (.mul (.c 42) (.pow .h 3)) .u)) (.mul (.mul (.c 18) (.pow .h 2)) (.pow .u 2))) (.mul (.mul (.c 46) (.pow .h 2)) .u)) (.mul (.mul (.c 16) .h) .u)),
    (.add (.add (.sub (.add (.add (.sub (.add (.sub (.sub (.add (.mul (.mul (.c 6) (.pow .h 4)) (.pow .u 2)) (.mul (.mul (.c 2) (.pow .h 4)) .u)) (.mul (.mul (.c 10) (.pow .h 3)) (.pow .u 2))) (.mul (.c 2) (.pow .h 3))) (.mul (.mul (.c 2) (.pow .h 2)) (.pow .u 2))) (.mul (.mul (.c 4) (.pow .h 2)) .u)) (.mul (.c 6) (.pow .h 2))) (.mul (.mul (.c 2) .h) (.pow .u 2))) (.mul (.c 6) .h)) (.mul (.c 2) .u)) (.c 2)),
    (.sub (.sub (.add (.add (.sub (.sub (.sub (.add (.add (.add (.sub (.sub (.sub (.mul (.mul (.c 30) (.pow .h 4)) (.pow .u 2)) (.mul (.mul (.c 28) (.pow .h 4)) .u)) (.mul (.c 2) (.pow .h 4))) (.mul (.mul (.c 62) (.pow .h 3)) (.pow .u 2))) (.mul (.mul (.c 86) (.pow .h 3)) .u)) (.mul (.c 8) (.pow .h 3))) (.mul (.mul (.c 34) (.pow .h 2)) (.pow .u 2))) (.mul (.mul (.c 90) (.pow .h 2)) .u)) (.mul (.c 12) (.pow .h 2))) (.mul (.mul (.c 2) .h) (.pow .u 2))) (.mul (.mul (.c 34) .h) .u)) (.mul (.c 8) .h)) (.mul (.c 2) .u)) (.c 2)),
    (.c 0),
    (.add (.sub (.add (.add (.sub (.sub (.sub (.add (.mul (.mul (.c 2) (.pow .h 4)) (.pow .u 3)) (.mul (.mul (.c 16) (.pow .h 4)) (.pow .u 2))) (.mul (.mul (.c 18) (.pow .h 4)) .u)) (.mul (.mul (.c 2) (.pow .h 3)) (.pow .u 3))) (.mul (.mul (.c 30) (.pow .h 3)) (.pow .u 2))) (.mul (.mul (.c 52) (.pow .h 3)) .u)) (.mul (.mul (.c 14) (.pow .h 2)) (.pow .u 2))) (.mul (.mul (.c 50) (.pow .h 2)) .u)) (.mul (.mul (.c 16) .h) .u)),
    (.sub (.add (.sub (.sub (.add (.add (.mul (.mul (.opp (.c 4)) (.pow .h 4)) (.pow .u 2)) (.mul (.mul (.c 4) (.pow .h 4)) .u)) (.mul (.mul (.c 8) (.pow .h 3)) (.pow .u 2))) (.mul (.mul (.c 12) (.pow .h 3)) .u)) (.mul (.mul (.c 4) (.pow .h 2)) (.pow .u 2))) (.mul (.mul (.c 12) (.pow .h 2)) .u)) (.mul (.mul (.c 4) .h) .u)),
    (.sub (.sub (.add (.add (.sub (.sub (.sub (.add (.add (.mul (.mul (.c 6) (.pow .h 4)) (.pow .u 2)) (.mul (.mul (.c 2) (.pow .h 4)) .u)) (.mul (.mul (.c 2) (.pow .h 3)) (.pow .u 3))) (.mul (.mul (.c 14) (.pow .h 3)) (.pow .u 2))) (.mul (.mul (.c 8) (.pow .h 3)) .u)) (.mul (.mul (.c 2) (.pow .h 2)) (.pow .u 3))) (.mul (.mul (.c 12) (.pow .h 2)) (.pow .u 2))) (.mul (.mul (.c 10) (.pow .h 2)) .u)) (.mul (.mul (.c 4) .h) (.pow .u 2))) (.mul (.mul (.c 4) .h) .u)),
    (.add (.add (.sub (.sub (.add (.add (.sub (.sub (.sub (.add (.sub (.add (.sub (.mul (.mul (.c 2) (.pow .h 4)) (.pow .u 2)) (.mul (.mul (.c 4) (.pow .h 4)) .u)) (.mul (.c 2) (.pow .h 4))) (.mul (.mul (.c 2) (.pow .h 3)) (.pow .u 2))) (.mul (.mul (.c 10) (.pow .h 3)) .u)) (.mul (.c 8) (.pow .h 3))) (.mul (.mul (.c 2) (.pow .h 2)) (.pow .u 2))) (.mul (.mul (.c 6) (.pow .h 2)) .u)) (.mul (.c 12) (.pow .h 2))) (.mul (.mul (.c 2) .h) (.pow .u 2))) (.mul (.mul (.c 2) .h) .u)) (.mul (.c 8) .h)) (.mul (.c 2) .u)) (.c 2)),
    (.add (.sub (.add (.add (.mul (.mul (.opp (.c 8)) (.pow .h 3)) (.pow .u 2)) (.mul (.mul (.c 8) (.pow .h 3)) .u)) (.mul (.mul (.c 8) (.pow .h 2)) (.pow .u 2))) (.mul (.mul (.c 16) (.pow .h 2)) .u)) (.mul (.mul (.c 8) .h) .u)),
    (.c 0),
    (.add (.sub (.add (.add (.sub (.sub (.add (.sub (.mul (.mul (.opp (.c 6)) (.pow .h 5)) (.pow .u 2)) (.mul (.mul (.c 2) (.pow .h 5)) .u)) (.mul (.mul (.c 22) (.pow .h 4)) (.pow .u 2))) (.mul (.mul (.c 2) (.pow .h 4)) .u)) (.mul (.mul (.c 26) (.pow .h 3)) (.pow .u 2))) (.mul (.mul (.c 18) (.pow .h 3)) .u)) (.mul (.mul (.c 10) (.pow .h 2)) (.pow .u 2))) (.mul (.mul (.c 22) (.pow .h 2)) .u)) (.mul (.mul (.c 8) .h) .u)),
    (.add (.sub (.add (.add (.mul (.mul (.opp (.c 4)) (.pow .h 2)) (.pow .u 2)) (.mul (.mul (.c 4) (.pow .h 2)) .u)) (.mul (.mul (.c 4) .h) (.pow .u 2))) (.mul (.mul (.c 8) .h) .u)) (.mul (.c 4) .u)),
    (.c 0),
    (.add (.sub (.add (.add (.sub (.sub (.sub (.add (.mul (.mul (.c 2) (.pow .h 4)) (.pow .u 3)) (.mul (.mul (.c 8) (.pow .h 4)) (.pow .u 2))) (.mul (.mul (.c 10) (.pow .h 4)) .u)) (.mul (.mul (.c 2) (.pow .h 3)) (.pow .u 3))) (.mul (.mul (.c 14) (.pow .h 3)) (.pow .u 2))) (.mul (.mul (.c 28) (.pow .h 3)) .u)) (.mul (.mul (.c 6) (.pow .h 2)) (.pow .u 2))) (.mul (.mul (.c 26) (.pow .h 2)) .u)) (.mul (.mul (.c 8) .h) .u))]

def row10 : Fin 14 → Form :=
  ![(.sub (.add (.mul (.mul (.opp (.c 2)) (.pow .h 3)) .u) (.mul (.mul (.c 4) (.pow .h 2)) .u)) (.mul (.mul (.c 2) .h) .u)),
    (.add (.add (.sub (.add (.add (.mul (.mul (.opp (.c 22)) (.pow .h 2)) .u) (.mul (.c 2) (.pow .h 2))) (.mul (.mul (.c 20) .h) .u)) (.mul (.c 4) .h)) (.mul (.c 2) .u)) (.c 2)),
    (.sub (.sub (.add (.add (.sub (.sub (.add (.add (.mul (.mul (.c 22) (.pow .h 3)) .u) (.mul (.c 2) (.pow .h 3))) (.mul (.mul (.c 8) (.pow .h 2)) (.pow .u 2))) (.mul (.mul (.c 54) (.pow .h 2)) .u)) (.mul (.c 6) (.pow .h 2))) (.mul (.mul (.c 34) .h) .u)) (.mul (.c 6) .h)) (.mul (.c 2) .u)) (.c 2)),
    (.sub (.mul (.mul (.c 10) (.pow .h 2)) .u) (.mul (.mul (.c 10) .h) .u)),
    (.sub (.sub (.sub (.add (.mul (.mul (.c 2) (.pow .h 3)) (.pow .u 2)) (.mul (.mul (.c 6) (.pow .h 3)) .u)) (.mul (.mul (.c 8) (.pow .h 2)) (.pow .u 2))) (.mul (.mul (.c 4) (.pow .h 2)) .u)) (.mul (.mul (.c 2) .h) .u)),
    (.add (.sub (.mul (.mul (.c 4) (.pow .h 2)) (.pow .u 2)) (.mul (.mul (.c 4) (.pow .h 2)) .u)) (.mul (.mul (.c 4) .h) .u)),
    (.sub (.sub (.add (.mul (.mul (.c 2) (.pow .h 2)) (.pow .u 2)) (.mul (.mul (.c 8) (.pow .h 2)) .u)) (.mul (.mul (.c 8) .h) (.pow .u 2))) (.mul (.mul (.c 8) .h) .u)),
    (.add (.add (.sub (.add (.add (.sub (.add (.sub (.mul (.mul (.c 30) (.pow .h 3)) .u) (.mul (.c 2) (.pow .h 3))) (.mul (.mul (.c 8) (.pow .h 2)) (.pow .u 2))) (.mul (.mul (.c 66) (.pow .h 2)) .u)) (.mul (.c 6) (.pow .h 2))) (.mul (.mul (.c 34) .h) .u)) (.mul (.c 6) .h)) (.mul (.c 2) .u)) (.c 2)),
    (.c 0),
    (.add (.mul (.opp (.pow .h 2)) .u) (.mul .h .u)),
    (.sub (.add (.mul (.mul (.opp (.c 6)) (.pow .h 3)) .u) (.mul (.mul (.c 12) (.pow .h 2)) .u)) (.mul (.mul (.c 6) .h) .u)),
    (.add (.mul (.mul (.opp (.c 2)) .h) .u) (.mul (.c 2) .u)),
    (.add (.add (.mul (.mul (.opp (.c 4)) (.pow .h 3)) .u) (.mul (.mul (.c 4) (.pow .h 2)) (.pow .u 2))) (.mul (.mul (.c 4) (.pow .h 2)) .u)),
    (.add (.sub (.sub (.add (.mul (.mul (.c 2) (.pow .h 3)) (.pow .u 2)) (.mul (.mul (.c 10) (.pow .h 3)) .u)) (.mul (.mul (.c 8) (.pow .h 2)) (.pow .u 2))) (.mul (.mul (.c 12) (.pow .h 2)) .u)) (.mul (.mul (.c 2) .h) .u))]

end
end Ericksen.AppendixJ.Radix
