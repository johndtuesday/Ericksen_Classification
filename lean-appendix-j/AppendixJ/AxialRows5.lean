import AppendixJ.AxialSource

namespace Ericksen.AppendixJ.Axial
open Radix
set_option maxHeartbeats 48000000
set_option maxRecDepth 30000
noncomputable section

def source681 : Source :=
  ⟨681, (.add (.mul (.c 4) (.pow .h 8)) (.opp (.mul (.c 4) (.pow .h 6)))), true,
   [
    (128, (.add (.add (.mul (.c 32) (.pow .h 9)) (.opp (.mul (.c 96) (.pow .h 7)))) (.add (.mul (.c 96) (.pow .h 5)) (.opp (.mul (.c 32) (.pow .h 3))))))],
   [
    (69793218624, (.add (.opp (.mul (.c 40) (.pow .h 8))) (.add (.mul (.c 80) (.pow .h 6)) (.opp (.mul (.c 40) (.pow .h 4)))))),
    (68736254016, (.add (.add (.opp (.mul (.c 12) (.pow .h 11))) (.mul (.c 12) (.pow .h 9))) (.add (.mul (.c 144) (.pow .h 7)) (.add (.mul (.c 12) (.pow .h 5)) (.opp (.mul (.c 12) (.pow .h 3))))))),
    (68719742976, (.add (.mul (.c 256) (.pow .h 9)) (.opp (.mul (.c 256) (.pow .h 7))))),
    (68719738881, (.add (.mul (.c 128) (.pow .h 8)) (.opp (.mul (.c 128) (.pow .h 6))))),
    (68719480896, (.add (.add (.opp (.mul (.c 12) (.pow .h 11))) (.opp (.mul (.c 36) (.pow .h 9)))) (.add (.mul (.c 80) (.pow .h 7)) (.add (.opp (.mul (.c 36) (.pow .h 5))) (.opp (.mul (.c 12) (.pow .h 3))))))),
    (68719476801, (.add (.opp (.mul (.c 24) (.pow .h 8))) (.add (.opp (.mul (.c 32) (.pow .h 6))) (.opp (.mul (.c 24) (.pow .h 4)))))),
    (2147745792, (.add (.mul (.c 96) (.pow .h 8)) (.add (.opp (.mul (.c 192) (.pow .h 6))) (.mul (.c 96) (.pow .h 4))))),
    (2147483712, (.add (.add (.mul (.c 8) (.pow .h 10)) (.add (.mul (.c 20) (.pow .h 8)) (.mul (.c 860) (.pow .h 6)))) (.add (.opp (.mul (.c 860) (.pow .h 4))) (.add (.opp (.mul (.c 20) (.pow .h 2))) (.opp (.c 8)))))),
    (1090781184, (.add (.mul (.c 160) (.pow .h 9)) (.add (.opp (.mul (.c 320) (.pow .h 7))) (.mul (.c 160) (.pow .h 5))))),
    (1090519104, (.add (.add (.mul (.c 6) (.pow .h 11)) (.add (.mul (.c 34) (.pow .h 9)) (.mul (.c 2624) (.pow .h 7)))) (.add (.opp (.mul (.c 2624) (.pow .h 5))) (.add (.opp (.mul (.c 34) (.pow .h 3))) (.opp (.mul (.c 6) .h)))))),
    (1074008064, (.add (.mul (.c 96) (.pow .h 9)) (.add (.opp (.mul (.c 192) (.pow .h 7))) (.mul (.c 96) (.pow .h 5))))),
    (1074003969, (.add (.opp (.mul (.c 32) (.pow .h 8))) (.add (.mul (.c 64) (.pow .h 6)) (.opp (.mul (.c 32) (.pow .h 4)))))),
    (1073745984, (.add (.add (.mul (.c 6) (.pow .h 11)) (.add (.mul (.c 250) (.pow .h 9)) (.mul (.c 3032) (.pow .h 7)))) (.add (.opp (.mul (.c 3032) (.pow .h 5))) (.add (.opp (.mul (.c 250) (.pow .h 3))) (.opp (.mul (.c 6) .h)))))),
    (1073741889, (.add (.add (.mul (.c 52) (.pow .h 8)) (.mul (.c 372) (.pow .h 6))) (.add (.opp (.mul (.c 372) (.pow .h 4))) (.opp (.mul (.c 52) (.pow .h 2)))))),
    (33816576, (.add (.opp (.mul (.c 384) (.pow .h 10))) (.add (.mul (.c 768) (.pow .h 8)) (.opp (.mul (.c 384) (.pow .h 6)))))),
    (33554496, (.add (.add (.opp (.mul (.c 6) (.pow .h 12))) (.add (.opp (.mul (.c 10) (.pow .h 10))) (.opp (.mul (.c 920) (.pow .h 8))))) (.add (.mul (.c 920) (.pow .h 6)) (.add (.mul (.c 10) (.pow .h 4)) (.mul (.c 6) (.pow .h 2)))))),
    (17043456, (.add (.opp (.mul (.c 576) (.pow .h 10))) (.add (.mul (.c 4736) (.pow .h 8)) (.opp (.mul (.c 576) (.pow .h 6)))))),
    (17039361, (.add (.mul (.c 96) (.pow .h 9)) (.add (.mul (.c 1600) (.pow .h 7)) (.mul (.c 96) (.pow .h 5))))),
    (16781376, (.add (.add (.opp (.mul (.c 12) (.pow .h 12))) (.add (.opp (.mul (.c 444) (.pow .h 10))) (.mul (.c 1032) (.pow .h 8)))) (.add (.opp (.mul (.c 1032) (.pow .h 6))) (.add (.mul (.c 444) (.pow .h 4)) (.mul (.c 12) (.pow .h 2)))))),
    (16777281, (.add (.add (.opp (.mul (.c 176) (.pow .h 9))) (.mul (.c 756) (.pow .h 7))) (.add (.opp (.mul (.c 756) (.pow .h 5))) (.mul (.c 176) (.pow .h 3))))),
    (524352, (.add (.opp (.mul (.c 240) (.pow .h 8))) (.add (.mul (.c 480) (.pow .h 6)) (.opp (.mul (.c 240) (.pow .h 4)))))),
    (270336, (.add (.opp (.mul (.c 192) (.pow .h 10))) (.add (.mul (.c 384) (.pow .h 8)) (.opp (.mul (.c 192) (.pow .h 6)))))),
    (266241, (.add (.mul (.c 96) (.pow .h 9)) (.add (.opp (.mul (.c 1984) (.pow .h 7))) (.mul (.c 96) (.pow .h 5))))),
    (262272, (.add (.add (.opp (.mul (.c 110) (.pow .h 8))) (.mul (.c 298) (.pow .h 6))) (.add (.opp (.mul (.c 298) (.pow .h 4))) (.mul (.c 110) (.pow .h 2))))),
    (262146, (.opp (.mul (.c 896) (.pow .h 6)))),
    (8256, (.add (.add (.opp (.mul (.c 6) (.pow .h 12))) (.add (.opp (.mul (.c 434) (.pow .h 10))) (.mul (.c 3168) (.pow .h 8)))) (.add (.opp (.mul (.c 3168) (.pow .h 6))) (.add (.mul (.c 434) (.pow .h 4)) (.mul (.c 6) (.pow .h 2)))))),
    (4161, (.add (.add (.opp (.mul (.c 176) (.pow .h 9))) (.mul (.c 2452) (.pow .h 7))) (.add (.opp (.mul (.c 2452) (.pow .h 5))) (.mul (.c 176) (.pow .h 3))))),
    (192, (.add (.add (.opp (.mul (.c 9) (.pow .h 8))) (.opp (.mul (.c 139) (.pow .h 6)))) (.add (.mul (.c 296) (.pow .h 4)) (.add (.opp (.mul (.c 139) (.pow .h 2))) (.opp (.c 9)))))),
    (66, (.add (.mul (.c 544) (.pow .h 6)) (.opp (.mul (.c 544) (.pow .h 4)))))],
   (.c 0), []⟩

end
end Ericksen.AppendixJ.Axial
