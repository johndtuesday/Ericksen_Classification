import AppendixJ.AxialSource

namespace Ericksen.AppendixJ.Axial
open Radix
set_option maxHeartbeats 48000000
set_option maxRecDepth 30000
noncomputable section

def source3 : Source :=
  ⟨3, (.mul (.c 8) (.pow .h 7)), true,
   [
    (2147483648, (.add (.mul (.c 32) (.pow .h 7)) (.opp (.mul (.c 32) (.pow .h 5))))),
    (33554432, (.add (.mul (.c 32) (.pow .h 9)) (.opp (.mul (.c 32) (.pow .h 7))))),
    (16781312, (.add (.mul (.c 32) (.pow .h 9)) (.opp (.mul (.c 32) (.pow .h 7))))),
    (128, (.add (.opp (.mul (.c 4) (.pow .h 7))) (.add (.mul (.c 8) (.pow .h 5)) (.opp (.mul (.c 4) (.pow .h 3))))))],
   [
    (137438953536, (.add (.opp (.mul (.c 4) (.pow .h 8))) (.add (.opp (.mul (.c 8) (.pow .h 6))) (.opp (.mul (.c 4) (.pow .h 4)))))),
    (69793480704, (.opp (.mul (.c 64) (.pow .h 6)))),
    (69793218624, (.add (.opp (.mul (.c 4) (.pow .h 6))) (.mul (.c 4) (.pow .h 4)))),
    (68736516096, (.opp (.mul (.c 192) (.pow .h 7)))),
    (68736254016, (.add (.add (.opp (.mul (.c 4) (.pow .h 9))) (.opp (.mul (.c 4) (.pow .h 7)))) (.add (.mul (.c 4) (.pow .h 5)) (.mul (.c 4) (.pow .h 3))))),
    (68719738881, (.mul (.c 96) (.pow .h 6))),
    (68719480896, (.add (.add (.opp (.mul (.c 4) (.pow .h 9))) (.opp (.mul (.c 60) (.pow .h 7)))) (.add (.mul (.c 60) (.pow .h 5)) (.mul (.c 4) (.pow .h 3))))),
    (68719476801, (.add (.opp (.mul (.c 16) (.pow .h 6))) (.mul (.c 16) (.pow .h 4)))),
    (2147483712, (.add (.mul (.c 26) (.pow .h 6)) (.add (.opp (.mul (.c 164) (.pow .h 4))) (.mul (.c 26) (.pow .h 2))))),
    (1090519104, (.add (.opp (.mul (.c 48) (.pow .h 7))) (.add (.opp (.mul (.c 180) (.pow .h 5))) (.opp (.mul (.c 48) (.pow .h 3)))))),
    (1073745984, (.opp (.mul (.c 500) (.pow .h 5)))),
    (1073741889, (.add (.mul (.c 16) (.pow .h 6)) (.add (.opp (.mul (.c 144) (.pow .h 4))) (.mul (.c 16) (.pow .h 2))))),
    (33554496, (.add (.mul (.c 24) (.pow .h 8)) (.add (.opp (.mul (.c 36) (.pow .h 6))) (.mul (.c 24) (.pow .h 4))))),
    (16781376, (.add (.mul (.c 16) (.pow .h 8)) (.add (.mul (.c 88) (.pow .h 6)) (.mul (.c 16) (.pow .h 4))))),
    (16777281, (.mul (.c 60) (.pow .h 5))),
    (524352, (.add (.mul (.c 32) (.pow .h 6)) (.opp (.mul (.c 32) (.pow .h 4))))),
    (262272, (.add (.mul (.c 14) (.pow .h 6)) (.add (.opp (.mul (.c 28) (.pow .h 4))) (.mul (.c 14) (.pow .h 2))))),
    (8256, (.opp (.mul (.c 276) (.pow .h 6)))),
    (4161, (.opp (.mul (.c 324) (.pow .h 5)))),
    (192, (.add (.add (.pow .h 6) (.mul (.c 12) (.pow .h 4))) (.add (.opp (.mul (.c 12) (.pow .h 2))) (.opp (.c 1))))),
    (66, (.opp (.mul (.c 96) (.pow .h 4))))],
   (.c 0), [
    (4, (.mul (.c 4) (.pow .h 7)))]⟩

def source13 : Source :=
  ⟨13, (.mul (.c 8) (.pow .h 7)), true,
   [
    (2147483648, (.add (.mul (.c 160) (.pow .h 7)) (.opp (.mul (.c 160) (.pow .h 5))))),
    (1090519040, (.add (.mul (.c 32) (.pow .h 8)) (.opp (.mul (.c 32) (.pow .h 6))))),
    (1073745920, (.add (.mul (.c 32) (.pow .h 8)) (.opp (.mul (.c 32) (.pow .h 6))))),
    (16781312, (.add (.opp (.mul (.c 160) (.pow .h 9))) (.mul (.c 160) (.pow .h 7)))),
    (16777217, (.add (.opp (.mul (.c 32) (.pow .h 8))) (.mul (.c 32) (.pow .h 6)))),
    (8192, (.add (.opp (.mul (.c 160) (.pow .h 9))) (.mul (.c 160) (.pow .h 7)))),
    (4097, (.add (.opp (.mul (.c 32) (.pow .h 8))) (.mul (.c 32) (.pow .h 6)))),
    (128, (.add (.opp (.mul (.c 12) (.pow .h 7))) (.add (.mul (.c 24) (.pow .h 5)) (.opp (.mul (.c 12) (.pow .h 3))))))],
   [
    (137438953536, (.add (.opp (.mul (.c 4) (.pow .h 8))) (.add (.opp (.mul (.c 8) (.pow .h 6))) (.opp (.mul (.c 4) (.pow .h 4)))))),
    (69793480704, (.opp (.mul (.c 64) (.pow .h 6)))),
    (69793218624, (.add (.opp (.mul (.c 20) (.pow .h 6))) (.mul (.c 20) (.pow .h 4)))),
    (68736516096, (.opp (.mul (.c 192) (.pow .h 7)))),
    (68736254016, (.add (.mul (.c 16) (.pow .h 7)) (.opp (.mul (.c 16) (.pow .h 5))))),
    (68719742976, (.opp (.mul (.c 512) (.pow .h 7)))),
    (68719738881, (.opp (.mul (.c 160) (.pow .h 6)))),
    (68719480896, (.add (.opp (.mul (.c 8) (.pow .h 7))) (.mul (.c 8) (.pow .h 5)))),
    (68719476801, (.add (.opp (.mul (.c 8) (.pow .h 6))) (.mul (.c 8) (.pow .h 4)))),
    (2147483712, (.add (.mul (.c 26) (.pow .h 6)) (.add (.opp (.mul (.c 388) (.pow .h 4))) (.mul (.c 26) (.pow .h 2))))),
    (1090781184, (.add (.opp (.mul (.c 96) (.pow .h 7))) (.mul (.c 96) (.pow .h 5)))),
    (1090519104, (.add (.opp (.mul (.c 104) (.pow .h 7))) (.add (.opp (.mul (.c 636) (.pow .h 5))) (.opp (.mul (.c 104) (.pow .h 3)))))),
    (1074008064, (.add (.mul (.c 96) (.pow .h 7)) (.opp (.mul (.c 96) (.pow .h 5))))),
    (1074003969, (.add (.mul (.c 64) (.pow .h 6)) (.opp (.mul (.c 64) (.pow .h 4))))),
    (1073745984, (.add (.mul (.c 32) (.pow .h 7)) (.add (.opp (.mul (.c 1580) (.pow .h 5))) (.mul (.c 32) (.pow .h 3))))),
    (1073741889, (.add (.mul (.c 48) (.pow .h 6)) (.add (.opp (.mul (.c 432) (.pow .h 4))) (.mul (.c 48) (.pow .h 2))))),
    (33816576, (.add (.opp (.mul (.c 352) (.pow .h 8))) (.mul (.c 352) (.pow .h 6)))),
    (33554496, (.add (.opp (.mul (.c 4) (.pow .h 10))) (.add (.mul (.c 44) (.pow .h 6)) (.opp (.mul (.c 4) (.pow .h 2)))))),
    (17043456, (.add (.opp (.mul (.c 448) (.pow .h 8))) (.mul (.c 448) (.pow .h 6)))),
    (17039361, (.add (.mul (.c 96) (.pow .h 7)) (.opp (.mul (.c 96) (.pow .h 5))))),
    (16781376, (.add (.add (.opp (.mul (.c 8) (.pow .h 10))) (.opp (.mul (.c 48) (.pow .h 8)))) (.add (.mul (.c 440) (.pow .h 6)) (.add (.opp (.mul (.c 48) (.pow .h 4))) (.opp (.mul (.c 8) (.pow .h 2))))))),
    (16777281, (.add (.opp (.mul (.c 8) (.pow .h 7))) (.add (.mul (.c 180) (.pow .h 5)) (.opp (.mul (.c 8) (.pow .h 3)))))),
    (524352, (.add (.mul (.c 64) (.pow .h 6)) (.opp (.mul (.c 64) (.pow .h 4))))),
    (270336, (.add (.opp (.mul (.c 96) (.pow .h 8))) (.mul (.c 96) (.pow .h 6)))),
    (266241, (.add (.mul (.c 96) (.pow .h 7)) (.opp (.mul (.c 96) (.pow .h 5))))),
    (262272, (.add (.mul (.c 46) (.pow .h 6)) (.add (.opp (.mul (.c 92) (.pow .h 4))) (.mul (.c 46) (.pow .h 2))))),
    (8256, (.add (.add (.opp (.mul (.c 4) (.pow .h 10))) (.opp (.mul (.c 8) (.pow .h 8)))) (.add (.opp (.mul (.c 836) (.pow .h 6))) (.add (.opp (.mul (.c 8) (.pow .h 4))) (.opp (.mul (.c 4) (.pow .h 2))))))),
    (4161, (.opp (.mul (.c 988) (.pow .h 5)))),
    (192, (.add (.add (.mul (.c 5) (.pow .h 6)) (.mul (.c 30) (.pow .h 4))) (.add (.opp (.mul (.c 30) (.pow .h 2))) (.opp (.c 5))))),
    (66, (.opp (.mul (.c 288) (.pow .h 4))))],
   (.c 0), [
    (4, (.opp (.mul (.c 4) (.pow .h 7))))]⟩

def source24 : Source :=
  ⟨24, (.mul (.c 8) (.pow .h 6)), true,
   [
    (2147483648, (.add (.opp (.mul (.c 160) (.pow .h 7))) (.mul (.c 160) (.pow .h 5)))),
    (1090519040, (.add (.opp (.mul (.c 160) (.pow .h 8))) (.mul (.c 160) (.pow .h 6)))),
    (1073745920, (.add (.opp (.mul (.c 160) (.pow .h 8))) (.mul (.c 160) (.pow .h 6)))),
    (33554432, (.add (.opp (.mul (.c 128) (.pow .h 9))) (.mul (.c 128) (.pow .h 7)))),
    (16781312, (.add (.opp (.mul (.c 224) (.pow .h 9))) (.mul (.c 224) (.pow .h 7)))),
    (16777217, (.add (.opp (.mul (.c 32) (.pow .h 8))) (.mul (.c 32) (.pow .h 6)))),
    (8192, (.add (.opp (.mul (.c 96) (.pow .h 9))) (.mul (.c 96) (.pow .h 7)))),
    (4097, (.add (.opp (.mul (.c 32) (.pow .h 8))) (.mul (.c 32) (.pow .h 6)))),
    (128, (.add (.mul (.c 12) (.pow .h 7)) (.add (.opp (.mul (.c 24) (.pow .h 5))) (.mul (.c 12) (.pow .h 3)))))],
   [
    (137438953536, (.add (.mul (.c 4) (.pow .h 8)) (.add (.mul (.c 8) (.pow .h 6)) (.mul (.c 4) (.pow .h 4))))),
    (69793480704, (.opp (.mul (.c 64) (.pow .h 6)))),
    (69793218624, (.add (.opp (.mul (.c 12) (.pow .h 6))) (.mul (.c 12) (.pow .h 4)))),
    (68736516096, (.opp (.mul (.c 192) (.pow .h 7)))),
    (68736254016, (.add (.add (.opp (.mul (.c 4) (.pow .h 9))) (.opp (.mul (.c 4) (.pow .h 7)))) (.add (.mul (.c 4) (.pow .h 5)) (.mul (.c 4) (.pow .h 3))))),
    (68719742976, (.mul (.c 384) (.pow .h 7))),
    (68719738881, (.mul (.c 288) (.pow .h 6))),
    (68719480896, (.add (.add (.opp (.mul (.c 4) (.pow .h 9))) (.mul (.c 52) (.pow .h 7))) (.add (.opp (.mul (.c 52) (.pow .h 5))) (.mul (.c 4) (.pow .h 3))))),
    (68719476801, (.add (.mul (.c 24) (.pow .h 6)) (.opp (.mul (.c 24) (.pow .h 4))))),
    (2147745792, (.add (.mul (.c 32) (.pow .h 6)) (.opp (.mul (.c 32) (.pow .h 4))))),
    (2147483712, (.add (.opp (.mul (.c 58) (.pow .h 6))) (.add (.mul (.c 228) (.pow .h 4)) (.opp (.mul (.c 58) (.pow .h 2)))))),
    (1090519104, (.add (.mul (.c 72) (.pow .h 7)) (.add (.mul (.c 116) (.pow .h 5)) (.mul (.c 72) (.pow .h 3))))),
    (1074008064, (.add (.mul (.c 64) (.pow .h 7)) (.opp (.mul (.c 64) (.pow .h 5))))),
    (1073745984, (.add (.opp (.mul (.c 32) (.pow .h 7))) (.add (.mul (.c 548) (.pow .h 5)) (.opp (.mul (.c 32) (.pow .h 3)))))),
    (1073741889, (.add (.opp (.mul (.c 48) (.pow .h 6))) (.add (.mul (.c 208) (.pow .h 4)) (.opp (.mul (.c 48) (.pow .h 2)))))),
    (33816576, (.add (.mul (.c 128) (.pow .h 8)) (.opp (.mul (.c 128) (.pow .h 6))))),
    (33554496, (.add (.mul (.c 8) (.pow .h 10)) (.add (.opp (.mul (.c 28) (.pow .h 6))) (.mul (.c 8) (.pow .h 2))))),
    (17043456, (.add (.mul (.c 32) (.pow .h 8)) (.opp (.mul (.c 32) (.pow .h 6))))),
    (17039361, (.add (.opp (.mul (.c 192) (.pow .h 7))) (.mul (.c 192) (.pow .h 5)))),
    (16781376, (.add (.add (.mul (.c 16) (.pow .h 10)) (.mul (.c 128) (.pow .h 8))) (.add (.opp (.mul (.c 440) (.pow .h 6))) (.add (.mul (.c 128) (.pow .h 4)) (.mul (.c 16) (.pow .h 2)))))),
    (16777281, (.add (.mul (.c 8) (.pow .h 7)) (.add (.opp (.mul (.c 92) (.pow .h 5))) (.mul (.c 8) (.pow .h 3))))),
    (524352, (.add (.opp (.mul (.c 64) (.pow .h 6))) (.mul (.c 64) (.pow .h 4)))),
    (270336, (.add (.opp (.mul (.c 96) (.pow .h 8))) (.mul (.c 96) (.pow .h 6)))),
    (266241, (.add (.opp (.mul (.c 192) (.pow .h 7))) (.mul (.c 192) (.pow .h 5)))),
    (262272, (.add (.opp (.mul (.c 10) (.pow .h 6))) (.add (.mul (.c 20) (.pow .h 4)) (.opp (.mul (.c 10) (.pow .h 2)))))),
    (8256, (.add (.add (.mul (.c 8) (.pow .h 10)) (.mul (.c 120) (.pow .h 8))) (.add (.opp (.mul (.c 12) (.pow .h 6))) (.add (.mul (.c 120) (.pow .h 4)) (.mul (.c 8) (.pow .h 2)))))),
    (4161, (.add (.mul (.c 16) (.pow .h 7)) (.add (.mul (.c 276) (.pow .h 5)) (.mul (.c 16) (.pow .h 3))))),
    (192, (.add (.add (.opp (.mul (.c 3) (.pow .h 6))) (.opp (.mul (.c 6) (.pow .h 4)))) (.add (.mul (.c 6) (.pow .h 2)) (.c 3)))),
    (66, (.mul (.c 96) (.pow .h 4)))],
   (.c 0), [
    (4, (.mul (.c 4) (.pow .h 7)))]⟩

def source32 : Source :=
  ⟨32, (.pow .h 3), false,
   [
    (1073741888, (.add (.opp (.mul (.c 2) (.pow .h 4))) (.add (.mul (.c 4) (.pow .h 2)) (.opp (.c 2))))),
    (16777280, (.add (.pow .h 5) (.add (.opp (.mul (.c 6) (.pow .h 3))) .h))),
    (4160, (.add (.pow .h 5) (.add (.mul (.c 2) (.pow .h 3)) .h))),
    (65, (.mul (.c 4) (.pow .h 2)))],
   [],
   (.c 0), []⟩

end
end Ericksen.AppendixJ.Axial
