import AppendixJ.AxialTable

namespace Ericksen.AppendixJ.Axial
open Radix
set_option maxHeartbeats 48000000
set_option maxRecDepth 30000
noncomputable section

def mixedWeights : Recipe :=
  [
    ((.opp (.c 1)), 13, some 3),
    ((.add (.mul (.c 8) (.pow .h 2)) (.opp (.c 8))), 0, some 3),
    ((.add (.opp (.mul (.c 4) (.pow .h 7))) (.mul (.c 4) (.pow .h 5))), 17, some 2),
    ((.add (.mul (.c 12) (.pow .h 6)) (.opp (.mul (.c 12) (.pow .h 4)))), 17, some 1),
    ((.add (.mul (.c 40) (.pow .h 7)) (.opp (.mul (.c 40) (.pow .h 5)))), 9, some 2),
    ((.add (.opp (.mul (.c 128) (.pow .h 6))) (.mul (.c 128) (.pow .h 4))), 9, some 1)]

def mixed : Packet := packet mixedWeights
def mixedFactor : Form := (.add (.mul (.c 768) (.pow .h 8)) (.opp (.mul (.c 768) (.pow .h 6))))

def mixedGoal : Terms := [(2, mixedFactor)]

theorem mixed_allowed : (mixedWeights.all fun z => allowed true z.2) = true := by
  decide +kernel

end
end Ericksen.AppendixJ.Axial
