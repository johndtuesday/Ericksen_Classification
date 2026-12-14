import AppendixJ.AxialSource

namespace Ericksen.AppendixJ.Axial
open Radix
set_option maxHeartbeats 48000000
set_option maxRecDepth 30000
noncomputable section

def source57 : Source :=
  ⟨57, (.add (.mul (.c 8) (.pow .h 9)) (.add (.opp (.mul (.c 16) (.pow .h 7))) (.mul (.c 8) (.pow .h 5)))), true,
   [
    (2147483648, (.add (.add (.opp (.mul (.c 64) (.pow .h 11))) (.mul (.c 192) (.pow .h 9))) (.add (.opp (.mul (.c 192) (.pow .h 7))) (.mul (.c 64) (.pow .h 5))))),
    (1090519040, (.add (.add (.mul (.c 128) (.pow .h 12)) (.opp (.mul (.c 1408) (.pow .h 10)))) (.add (.mul (.c 1408) (.pow .h 8)) (.opp (.mul (.c 128) (.pow .h 6)))))),
    (1073745920, (.add (.add (.mul (.c 128) (.pow .h 12)) (.opp (.mul (.c 1408) (.pow .h 10)))) (.add (.mul (.c 1408) (.pow .h 8)) (.opp (.mul (.c 128) (.pow .h 6)))))),
    (33554432, (.add (.add (.mul (.c 64) (.pow .h 13)) (.opp (.mul (.c 1088) (.pow .h 11)))) (.add (.mul (.c 1088) (.pow .h 9)) (.opp (.mul (.c 64) (.pow .h 7)))))),
    (16781312, (.add (.opp (.mul (.c 4480) (.pow .h 11))) (.mul (.c 4480) (.pow .h 9)))),
    (16777217, (.add (.add (.opp (.mul (.c 64) (.pow .h 12))) (.opp (.mul (.c 1152) (.pow .h 10)))) (.add (.mul (.c 1152) (.pow .h 8)) (.mul (.c 64) (.pow .h 6))))),
    (524288, (.add (.opp (.mul (.c 256) (.pow .h 11))) (.add (.mul (.c 512) (.pow .h 9)) (.opp (.mul (.c 256) (.pow .h 7)))))),
    (262208, (.add (.add (.mul (.c 32) (.pow .h 11)) (.opp (.mul (.c 96) (.pow .h 9)))) (.add (.mul (.c 96) (.pow .h 7)) (.opp (.mul (.c 32) (.pow .h 5)))))),
    (8192, (.add (.add (.opp (.mul (.c 64) (.pow .h 13))) (.opp (.mul (.c 3392) (.pow .h 11)))) (.add (.mul (.c 3392) (.pow .h 9)) (.mul (.c 64) (.pow .h 7))))),
    (4097, (.add (.add (.opp (.mul (.c 64) (.pow .h 12))) (.opp (.mul (.c 1152) (.pow .h 10)))) (.add (.mul (.c 1152) (.pow .h 8)) (.mul (.c 64) (.pow .h 6))))),
    (128, (.add (.add (.opp (.mul (.c 16) (.pow .h 11))) (.opp (.mul (.c 128) (.pow .h 9)))) (.add (.mul (.c 288) (.pow .h 7)) (.add (.opp (.mul (.c 128) (.pow .h 5))) (.opp (.mul (.c 16) (.pow .h 3)))))))],
   [
    (137438953536, (.add (.add (.opp (.mul (.c 8) (.pow .h 12))) (.opp (.mul (.c 16) (.pow .h 10)))) (.add (.mul (.c 48) (.pow .h 8)) (.add (.opp (.mul (.c 16) (.pow .h 6))) (.opp (.mul (.c 8) (.pow .h 4))))))),
    (69793480704, (.add (.opp (.mul (.c 64) (.pow .h 10))) (.add (.mul (.c 256) (.pow .h 8)) (.opp (.mul (.c 64) (.pow .h 6)))))),
    (69793218624, (.add (.add (.opp (.mul (.c 32) (.pow .h 10))) (.mul (.c 256) (.pow .h 8))) (.add (.opp (.mul (.c 256) (.pow .h 6))) (.mul (.c 32) (.pow .h 4))))),
    (68736516096, (.add (.opp (.mul (.c 800) (.pow .h 11))) (.add (.mul (.c 1984) (.pow .h 9)) (.opp (.mul (.c 800) (.pow .h 7)))))),
    (68736254016, (.add (.add (.opp (.mul (.c 96) (.pow .h 13))) (.add (.opp (.mul (.c 172) (.pow .h 11))) (.mul (.c 1284) (.pow .h 9)))) (.add (.opp (.mul (.c 1284) (.pow .h 7))) (.add (.mul (.c 172) (.pow .h 5)) (.mul (.c 96) (.pow .h 3)))))),
    (68719742976, (.add (.mul (.c 4256) (.pow .h 11)) (.add (.opp (.mul (.c 8384) (.pow .h 9))) (.mul (.c 4256) (.pow .h 7))))),
    (68719738881, (.add (.mul (.c 2656) (.pow .h 10)) (.add (.opp (.mul (.c 5440) (.pow .h 8))) (.mul (.c 2656) (.pow .h 6))))),
    (68719480896, (.add (.add (.opp (.mul (.c 96) (.pow .h 13))) (.add (.opp (.mul (.c 428) (.pow .h 11))) (.mul (.c 3044) (.pow .h 9)))) (.add (.opp (.mul (.c 3044) (.pow .h 7))) (.add (.mul (.c 428) (.pow .h 5)) (.mul (.c 96) (.pow .h 3)))))),
    (68719476801, (.add (.add (.opp (.mul (.c 104) (.pow .h 10))) (.mul (.c 808) (.pow .h 8))) (.add (.opp (.mul (.c 808) (.pow .h 6))) (.mul (.c 104) (.pow .h 4))))),
    (2147745792, (.add (.add (.opp (.mul (.c 192) (.pow .h 10))) (.opp (.mul (.c 7040) (.pow .h 8)))) (.add (.mul (.c 7040) (.pow .h 6)) (.mul (.c 192) (.pow .h 4))))),
    (2147483712, (.add (.add (.mul (.c 212) (.pow .h 10)) (.opp (.mul (.c 640) (.pow .h 8)))) (.add (.mul (.c 184) (.pow .h 6)) (.add (.opp (.mul (.c 640) (.pow .h 4))) (.mul (.c 212) (.pow .h 2)))))),
    (1090781184, (.add (.add (.opp (.mul (.c 736) (.pow .h 11))) (.opp (.mul (.c 14496) (.pow .h 9)))) (.add (.mul (.c 14496) (.pow .h 7)) (.mul (.c 736) (.pow .h 5))))),
    (1090519104, (.add (.add (.opp (.mul (.c 160) (.pow .h 11))) (.opp (.mul (.c 864) (.pow .h 9)))) (.add (.mul (.c 360) (.pow .h 7)) (.add (.opp (.mul (.c 864) (.pow .h 5))) (.opp (.mul (.c 160) (.pow .h 3))))))),
    (1074008064, (.add (.add (.opp (.mul (.c 1312) (.pow .h 11))) (.opp (.mul (.c 23136) (.pow .h 9)))) (.add (.mul (.c 23136) (.pow .h 7)) (.mul (.c 1312) (.pow .h 5))))),
    (1074003969, (.add (.add (.opp (.mul (.c 128) (.pow .h 10))) (.opp (.mul (.c 3968) (.pow .h 8)))) (.add (.mul (.c 3968) (.pow .h 6)) (.mul (.c 128) (.pow .h 4))))),
    (1073745984, (.add (.add (.opp (.mul (.c 32) (.pow .h 11))) (.mul (.c 768) (.pow .h 9))) (.add (.opp (.mul (.c 4504) (.pow .h 7))) (.add (.mul (.c 768) (.pow .h 5)) (.opp (.mul (.c 32) (.pow .h 3))))))),
    (1073741889, (.add (.add (.mul (.c 48) (.pow .h 10)) (.mul (.c 336) (.pow .h 8))) (.add (.opp (.mul (.c 1440) (.pow .h 6))) (.add (.mul (.c 336) (.pow .h 4)) (.mul (.c 48) (.pow .h 2)))))),
    (33816576, (.add (.add (.mul (.c 608) (.pow .h 12)) (.opp (.mul (.c 4736) (.pow .h 10)))) (.add (.mul (.c 4736) (.pow .h 8)) (.opp (.mul (.c 608) (.pow .h 6)))))),
    (33554496, (.add (.add (.opp (.mul (.c 8) (.pow .h 14))) (.add (.mul (.c 220) (.pow .h 12)) (.opp (.mul (.c 56) (.pow .h 10))))) (.add (.add (.opp (.mul (.c 240) (.pow .h 8))) (.opp (.mul (.c 56) (.pow .h 6)))) (.add (.mul (.c 220) (.pow .h 4)) (.opp (.mul (.c 8) (.pow .h 2))))))),
    (17043456, (.add (.add (.mul (.c 512) (.pow .h 12)) (.opp (.mul (.c 21312) (.pow .h 10)))) (.add (.mul (.c 21312) (.pow .h 8)) (.opp (.mul (.c 512) (.pow .h 6)))))),
    (17039361, (.add (.add (.opp (.mul (.c 96) (.pow .h 11))) (.opp (.mul (.c 5600) (.pow .h 9)))) (.add (.mul (.c 5600) (.pow .h 7)) (.mul (.c 96) (.pow .h 5))))),
    (16781376, (.add (.add (.opp (.mul (.c 16) (.pow .h 14))) (.add (.mul (.c 232) (.pow .h 12)) (.mul (.c 784) (.pow .h 10)))) (.add (.add (.opp (.mul (.c 1344) (.pow .h 8))) (.mul (.c 784) (.pow .h 6))) (.add (.mul (.c 232) (.pow .h 4)) (.opp (.mul (.c 16) (.pow .h 2))))))),
    (16777281, (.add (.add (.opp (.mul (.c 56) (.pow .h 11))) (.mul (.c 352) (.pow .h 9))) (.add (.opp (.mul (.c 264) (.pow .h 7))) (.add (.mul (.c 352) (.pow .h 5)) (.opp (.mul (.c 56) (.pow .h 3))))))),
    (786432, (.add (.mul (.c 128) (.pow .h 10)) (.add (.opp (.mul (.c 256) (.pow .h 8))) (.mul (.c 128) (.pow .h 6))))),
    (524352, (.add (.add (.mul (.c 832) (.pow .h 10)) (.opp (.mul (.c 2368) (.pow .h 8)))) (.add (.mul (.c 2368) (.pow .h 6)) (.opp (.mul (.c 832) (.pow .h 4)))))),
    (270336, (.add (.add (.opp (.mul (.c 96) (.pow .h 12))) (.opp (.mul (.c 10944) (.pow .h 10)))) (.add (.mul (.c 10944) (.pow .h 8)) (.mul (.c 96) (.pow .h 6))))),
    (266241, (.add (.add (.opp (.mul (.c 96) (.pow .h 11))) (.opp (.mul (.c 3040) (.pow .h 9)))) (.add (.mul (.c 3040) (.pow .h 7)) (.mul (.c 96) (.pow .h 5))))),
    (262272, (.add (.add (.mul (.c 36) (.pow .h 10)) (.mul (.c 536) (.pow .h 8))) (.add (.opp (.mul (.c 1144) (.pow .h 6))) (.add (.mul (.c 536) (.pow .h 4)) (.mul (.c 36) (.pow .h 2)))))),
    (262146, (.add (.opp (.mul (.c 128) (.pow .h 8))) (.mul (.c 128) (.pow .h 6)))),
    (8256, (.add (.add (.opp (.mul (.c 8) (.pow .h 14))) (.add (.mul (.c 44) (.pow .h 12)) (.mul (.c 488) (.pow .h 10)))) (.add (.add (.opp (.mul (.c 2768) (.pow .h 8))) (.mul (.c 488) (.pow .h 6))) (.add (.mul (.c 44) (.pow .h 4)) (.opp (.mul (.c 8) (.pow .h 2))))))),
    (4161, (.add (.add (.opp (.mul (.c 40) (.pow .h 11))) (.opp (.mul (.c 240) (.pow .h 9)))) (.add (.opp (.mul (.c 1416) (.pow .h 7))) (.add (.opp (.mul (.c 240) (.pow .h 5))) (.opp (.mul (.c 40) (.pow .h 3))))))),
    (192, (.add (.add (.opp (.mul (.c 7) (.pow .h 10))) (.add (.mul (.c 55) (.pow .h 8)) (.opp (.mul (.c 40) (.pow .h 6))))) (.add (.mul (.c 40) (.pow .h 4)) (.add (.opp (.mul (.c 55) (.pow .h 2))) (.c 7))))),
    (66, (.add (.opp (.mul (.c 208) (.pow .h 8))) (.add (.opp (.mul (.c 160) (.pow .h 6))) (.opp (.mul (.c 208) (.pow .h 4))))))],
   (.c 0), [
    (0, (.opp (.mul (.c 8) (.pow .h 5)))),
    (4, (.add (.mul (.c 48) (.pow .h 11)) (.add (.opp (.mul (.c 168) (.pow .h 9))) (.mul (.c 48) (.pow .h 7)))))]⟩

def source80 : Source :=
  ⟨80, (.add (.pow .h 2) (.opp (.c 1))), false,
   [
    (1074003968, (.add (.mul (.c 32) (.pow .h 3)) (.opp (.mul (.c 32) .h)))),
    (17039360, (.add (.mul (.c 96) (.pow .h 4)) (.opp (.mul (.c 96) (.pow .h 2))))),
    (266240, (.add (.mul (.c 96) (.pow .h 4)) (.opp (.mul (.c 96) (.pow .h 2)))))],
   [],
   (.mul (.c 32) .h), []⟩

def source97 : Source :=
  ⟨97, (.mul (.c 4) (.pow .h 7)), true,
   [
    (2147483648, (.add (.mul (.c 480) (.pow .h 7)) (.opp (.mul (.c 480) (.pow .h 5))))),
    (1090519040, (.add (.mul (.c 144) (.pow .h 8)) (.opp (.mul (.c 144) (.pow .h 6))))),
    (1073745920, (.add (.mul (.c 144) (.pow .h 8)) (.opp (.mul (.c 144) (.pow .h 6))))),
    (33554432, (.add (.opp (.mul (.c 208) (.pow .h 9))) (.mul (.c 208) (.pow .h 7)))),
    (16781312, (.add (.opp (.mul (.c 1024) (.pow .h 9))) (.mul (.c 1024) (.pow .h 7)))),
    (16777217, (.add (.opp (.mul (.c 208) (.pow .h 8))) (.mul (.c 208) (.pow .h 6)))),
    (8192, (.add (.opp (.mul (.c 816) (.pow .h 9))) (.mul (.c 816) (.pow .h 7)))),
    (4097, (.add (.opp (.mul (.c 208) (.pow .h 8))) (.mul (.c 208) (.pow .h 6)))),
    (128, (.add (.opp (.mul (.c 24) (.pow .h 7))) (.add (.mul (.c 48) (.pow .h 5)) (.opp (.mul (.c 24) (.pow .h 3))))))],
   [
    (137438953536, (.add (.opp (.mul (.c 4) (.pow .h 8))) (.add (.opp (.mul (.c 8) (.pow .h 6))) (.opp (.mul (.c 4) (.pow .h 4)))))),
    (69793218624, (.add (.opp (.mul (.c 44) (.pow .h 6))) (.mul (.c 44) (.pow .h 4)))),
    (68736254016, (.add (.add (.opp (.mul (.c 12) (.pow .h 9))) (.mul (.c 180) (.pow .h 7))) (.add (.opp (.mul (.c 180) (.pow .h 5))) (.mul (.c 12) (.pow .h 3))))),
    (68719742976, (.opp (.mul (.c 704) (.pow .h 7)))),
    (68719738881, (.opp (.mul (.c 352) (.pow .h 6)))),
    (68719480896, (.add (.add (.opp (.mul (.c 12) (.pow .h 9))) (.mul (.c 188) (.pow .h 7))) (.add (.opp (.mul (.c 188) (.pow .h 5))) (.mul (.c 12) (.pow .h 3))))),
    (68719476801, (.add (.opp (.mul (.c 4) (.pow .h 6))) (.mul (.c 4) (.pow .h 4)))),
    (2147745792, (.add (.opp (.mul (.c 64) (.pow .h 6))) (.mul (.c 64) (.pow .h 4)))),
    (2147483712, (.add (.opp (.mul (.c 118) (.pow .h 6))) (.add (.opp (.mul (.c 324) (.pow .h 4))) (.opp (.mul (.c 118) (.pow .h 2)))))),
    (1090781184, (.add (.opp (.mul (.c 112) (.pow .h 7))) (.mul (.c 112) (.pow .h 5)))),
    (1090519104, (.add (.opp (.mul (.c 108) (.pow .h 7))) (.add (.opp (.mul (.c 1204) (.pow .h 5))) (.opp (.mul (.c 108) (.pow .h 3)))))),
    (1074008064, (.add (.mul (.c 1008) (.pow .h 7)) (.opp (.mul (.c 1008) (.pow .h 5))))),
    (1074003969, (.add (.mul (.c 416) (.pow .h 6)) (.opp (.mul (.c 416) (.pow .h 4))))),
    (1073745984, (.add (.mul (.c 144) (.pow .h 7)) (.add (.opp (.mul (.c 2828) (.pow .h 5))) (.mul (.c 144) (.pow .h 3))))),
    (1073741889, (.add (.mul (.c 96) (.pow .h 6)) (.add (.opp (.mul (.c 752) (.pow .h 4))) (.mul (.c 96) (.pow .h 2))))),
    (33816576, (.add (.opp (.mul (.c 1328) (.pow .h 8))) (.mul (.c 1328) (.pow .h 6)))),
    (33554496, (.add (.opp (.mul (.c 132) (.pow .h 8))) (.add (.mul (.c 324) (.pow .h 6)) (.opp (.mul (.c 132) (.pow .h 4)))))),
    (17043456, (.add (.opp (.mul (.c 2176) (.pow .h 8))) (.mul (.c 2176) (.pow .h 6)))),
    (17039361, (.add (.mul (.c 32) (.pow .h 7)) (.opp (.mul (.c 32) (.pow .h 5))))),
    (16781376, (.add (.opp (.mul (.c 48) (.pow .h 8))) (.add (.mul (.c 616) (.pow .h 6)) (.opp (.mul (.c 48) (.pow .h 4)))))),
    (16777281, (.add (.mul (.c 28) (.pow .h 7)) (.add (.mul (.c 204) (.pow .h 5)) (.mul (.c 28) (.pow .h 3))))),
    (524352, (.add (.mul (.c 80) (.pow .h 6)) (.opp (.mul (.c 80) (.pow .h 4))))),
    (270336, (.add (.opp (.mul (.c 848) (.pow .h 8))) (.mul (.c 848) (.pow .h 6)))),
    (266241, (.add (.mul (.c 32) (.pow .h 7)) (.opp (.mul (.c 32) (.pow .h 5))))),
    (262272, (.add (.mul (.c 82) (.pow .h 6)) (.add (.opp (.mul (.c 164) (.pow .h 4))) (.mul (.c 82) (.pow .h 2))))),
    (8256, (.add (.mul (.c 236) (.pow .h 8)) (.add (.opp (.mul (.c 1932) (.pow .h 6))) (.mul (.c 236) (.pow .h 4))))),
    (4161, (.add (.mul (.c 80) (.pow .h 7)) (.add (.opp (.mul (.c 1820) (.pow .h 5))) (.mul (.c 80) (.pow .h 3))))),
    (192, (.add (.add (.mul (.c 12) (.pow .h 6)) (.mul (.c 39) (.pow .h 4))) (.add (.opp (.mul (.c 39) (.pow .h 2))) (.opp (.c 12))))),
    (66, (.opp (.mul (.c 480) (.pow .h 4))))],
   (.c 0), []⟩

def source113 : Source :=
  ⟨113, .h, false,
   [
    (1073741888, (.add (.opp (.mul (.c 16) (.pow .h 3))) (.mul (.c 16) .h))),
    (16777280, (.add (.add (.mul (.c 8) (.pow .h 6)) (.mul (.c 24) (.pow .h 4))) (.add (.opp (.mul (.c 24) (.pow .h 2))) (.opp (.c 8))))),
    (266240, (.opp (.mul (.c 384) (.pow .h 4)))),
    (262145, (.opp (.mul (.c 192) (.pow .h 3)))),
    (4160, (.add (.add (.mul (.c 8) (.pow .h 6)) (.mul (.c 40) (.pow .h 4))) (.add (.opp (.mul (.c 40) (.pow .h 2))) (.opp (.c 8))))),
    (65, (.add (.mul (.c 8) (.pow .h 3)) (.opp (.mul (.c 8) .h))))],
   [],
   (.c 0), []⟩

end
end Ericksen.AppendixJ.Axial
