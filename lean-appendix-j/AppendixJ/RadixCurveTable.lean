import AppendixJ.RadixForm

namespace Ericksen.AppendixJ.Radix
noncomputable section
set_option maxHeartbeats 6400000
set_option maxRecDepth 14000

def curve0 : Fin 14 → Form :=
  ![(.add (.mul (.c 8) .u) (.c 8)),
    (.sub (.mul (.opp (.c 16)) .u) (.c 16)),
    (.c 0),
    (.add (.mul (.c 4) .u) (.c 4)),
    (.mul (.c 4) .u),
    (.sub (.mul (.opp (.c 4)) .u) (.c 4)),
    (.sub (.mul (.opp (.c 8)) .u) (.c 8)),
    (.c 0),
    (.sub (.mul (.opp (.c 4)) .u) (.c 4)),
    (.mul (.c 4) .u),
    (.c 0),
    (.add (.mul (.c 2) .u) (.c 2)),
    (.c 0),
    (.c 0)]

def curve1 : Fin 14 → Form :=
  ![(.c 0),
    (.c 0),
    (.c 0),
    (.add (.mul (.c 4) .u) (.c 4)),
    (.mul (.opp (.c 4)) .u),
    (.sub (.mul (.opp (.c 12)) .u) (.c 12)),
    (.add (.mul (.c 8) .u) (.c 8)),
    (.c 0),
    (.add (.mul (.c 4) .u) (.c 4)),
    (.mul (.opp (.c 4)) .u),
    (.mul (.opp (.c 8)) .u),
    (.sub (.mul (.opp (.c 2)) .u) (.c 2)),
    (.c 0),
    (.c 0)]

def curve2 : Fin 14 → Form :=
  ![(.c 0),
    (.c 0),
    (.c 0),
    (.add (.mul (.c 4) .u) (.c 4)),
    (.mul (.opp (.c 4)) .u),
    (.sub (.mul (.opp (.c 12)) .u) (.c 12)),
    (.c 0),
    (.add (.mul (.c 8) .u) (.c 8)),
    (.add (.mul (.c 4) .u) (.c 4)),
    (.mul (.opp (.c 4)) .u),
    (.c 0),
    (.add (.mul (.c 2) .u) (.c 2)),
    (.c 0),
    (.c 0)]

def curve3 : Fin 14 → Form :=
  ![(.add (.add (.mul (.c 12) (.pow .u 3)) (.mul (.c 36) (.pow .u 2))) (.mul (.c 12) .u)),
    (.add (.add (.mul (.c 36) (.pow .u 3)) (.mul (.c 72) (.pow .u 2))) (.mul (.c 36) .u)),
    (.sub (.sub (.mul (.opp (.c 88)) (.pow .u 4)) (.mul (.c 188) (.pow .u 3))) (.mul (.c 88) (.pow .u 2))),
    (.sub (.sub (.sub (.sub (.mul (.opp (.c 4)) (.pow .u 4)) (.mul (.c 16) (.pow .u 3))) (.mul (.c 24) (.pow .u 2))) (.mul (.c 16) .u)) (.c 4)),
    (.sub (.sub (.sub (.mul (.opp (.c 4)) (.pow .u 4)) (.mul (.c 76) (.pow .u 3))) (.mul (.c 76) (.pow .u 2))) (.mul (.c 4) .u)),
    (.sub (.sub (.mul (.opp (.c 76)) (.pow .u 3)) (.mul (.c 152) (.pow .u 2))) (.mul (.c 76) .u)),
    (.sub (.sub (.sub (.sub (.mul (.opp (.c 4)) (.pow .u 4)) (.mul (.c 48) (.pow .u 3))) (.mul (.c 100) (.pow .u 2))) (.mul (.c 48) .u)) (.c 4)),
    (.add (.add (.add (.add (.mul (.c 4) (.pow .u 4)) (.mul (.c 80) (.pow .u 3))) (.mul (.c 152) (.pow .u 2))) (.mul (.c 80) .u)) (.c 4)),
    (.sub (.sub (.mul (.opp (.c 16)) (.pow .u 3)) (.mul (.c 32) (.pow .u 2))) (.mul (.c 16) .u)),
    (.sub (.mul (.opp (.c 36)) (.pow .u 3)) (.mul (.c 36) (.pow .u 2))),
    (.sub (.mul (.opp (.c 16)) (.pow .u 3)) (.mul (.c 16) (.pow .u 2))),
    (.add (.add (.mul (.c 14) (.pow .u 3)) (.mul (.c 28) (.pow .u 2))) (.mul (.c 14) .u)),
    (.sub (.mul (.opp (.c 4)) (.pow .u 4)) (.mul (.c 4) (.pow .u 3))),
    (.add (.mul (.c 2) (.pow .u 3)) (.mul (.c 2) (.pow .u 2)))]

def curve4 : Fin 14 → Form :=
  ![(.add (.add (.mul (.c 12) (.pow .u 3)) (.mul (.c 12) (.pow .u 2))) (.mul (.c 12) .u)),
    (.sub (.sub (.mul (.opp (.c 4)) (.pow .u 3)) (.mul (.c 8) (.pow .u 2))) (.mul (.c 4) .u)),
    (.sub (.sub (.mul (.opp (.c 16)) (.pow .u 4)) (.mul (.c 20) (.pow .u 3))) (.mul (.c 16) (.pow .u 2))),
    (.sub (.add (.add (.add (.mul (.opp (.c 4)) (.pow .u 4)) (.mul (.c 48) (.pow .u 3))) (.mul (.c 120) (.pow .u 2))) (.mul (.c 48) .u)) (.c 4)),
    (.sub (.add (.add (.mul (.opp (.c 4)) (.pow .u 4)) (.mul (.c 36) (.pow .u 3))) (.mul (.c 36) (.pow .u 2))) (.mul (.c 4) .u)),
    (.sub (.sub (.mul (.opp (.c 12)) (.pow .u 3)) (.mul (.c 24) (.pow .u 2))) (.mul (.c 12) .u)),
    (.sub (.sub (.sub (.sub (.mul (.opp (.c 4)) (.pow .u 4)) (.mul (.c 64) (.pow .u 3))) (.mul (.c 108) (.pow .u 2))) (.mul (.c 64) .u)) (.c 4)),
    (.add (.add (.add (.add (.mul (.c 4) (.pow .u 4)) (.mul (.c 56) (.pow .u 3))) (.mul (.c 120) (.pow .u 2))) (.mul (.c 56) .u)) (.c 4)),
    (.mul (.c 8) (.pow .u 2)),
    (.sub (.mul (.opp (.c 20)) (.pow .u 3)) (.mul (.c 20) (.pow .u 2))),
    (.c 0),
    (.add (.add (.mul (.c 30) (.pow .u 3)) (.mul (.c 52) (.pow .u 2))) (.mul (.c 30) .u)),
    (.sub (.mul (.opp (.c 4)) (.pow .u 4)) (.mul (.c 4) (.pow .u 3))),
    (.add (.mul (.c 2) (.pow .u 3)) (.mul (.c 2) (.pow .u 2)))]

def curve5 : Fin 14 → Form :=
  ![(.sub (.sub (.mul (.opp (.c 28)) (.pow .u 3)) (.mul (.c 44) (.pow .u 2))) (.mul (.c 28) .u)),
    (.sub (.sub (.add (.sub (.mul (.opp (.c 8)) (.pow .u 4)) (.mul (.c 4) (.pow .u 3))) (.mul (.c 8) (.pow .u 2))) (.mul (.c 4) .u)) (.c 8)),
    (.add (.add (.add (.add (.mul (.c 8) (.pow .u 5)) (.mul (.c 40) (.pow .u 4))) (.mul (.c 52) (.pow .u 3))) (.mul (.c 40) (.pow .u 2))) (.mul (.c 8) .u)),
    (.add (.sub (.mul (.c 4) (.pow .u 4)) (.mul (.c 8) (.pow .u 2))) (.c 4)),
    (.add (.add (.add (.mul (.c 12) (.pow .u 4)) (.mul (.c 4) (.pow .u 3))) (.mul (.c 4) (.pow .u 2))) (.mul (.c 12) .u)),
    (.add (.add (.sub (.add (.mul (.c 8) (.pow .u 4)) (.mul (.c 4) (.pow .u 3))) (.mul (.c 8) (.pow .u 2))) (.mul (.c 4) .u)) (.c 8)),
    (.add (.add (.add (.add (.mul (.c 4) (.pow .u 4)) (.mul (.c 72) (.pow .u 3))) (.mul (.c 124) (.pow .u 2))) (.mul (.c 72) .u)) (.c 4)),
    (.sub (.sub (.sub (.sub (.mul (.opp (.c 4)) (.pow .u 4)) (.mul (.c 40) (.pow .u 3))) (.mul (.c 72) (.pow .u 2))) (.mul (.c 40) .u)) (.c 4)),
    (.add (.add (.mul (.c 8) (.pow .u 3)) (.mul (.c 16) (.pow .u 2))) (.mul (.c 8) .u)),
    (.sub (.mul (.opp (.c 4)) (.pow .u 3)) (.mul (.c 4) (.pow .u 2))),
    (.sub (.mul (.opp (.c 16)) (.pow .u 3)) (.mul (.c 16) (.pow .u 2))),
    (.sub (.sub (.mul (.opp (.c 2)) (.pow .u 3)) (.mul (.c 4) (.pow .u 2))) (.mul (.c 2) .u)),
    (.add (.mul (.c 4) (.pow .u 4)) (.mul (.c 4) (.pow .u 3))),
    (.add (.mul (.c 2) (.pow .u 3)) (.mul (.c 2) (.pow .u 2)))]

def curve6 : Fin 14 → Form :=
  ![(.add (.add (.add (.mul (.c 32) (.pow .u 3)) (.mul (.c 20) (.pow .u 2))) (.mul (.c 20) .u)) (.c 32)),
    (.sub (.sub (.sub (.mul (.opp (.c 40)) (.pow .u 3)) (.mul (.c 60) (.pow .u 2))) (.mul (.c 60) .u)) (.c 40)),
    (.add (.add (.add (.mul (.c 8) (.pow .u 4)) (.mul (.c 112) (.pow .u 3))) (.mul (.c 112) (.pow .u 2))) (.mul (.c 8) .u)),
    (.sub (.add (.add (.mul (.opp (.c 12)) (.pow .u 3)) (.mul (.c 8) (.pow .u 2))) (.mul (.c 8) .u)) (.c 12)),
    (.add (.add (.mul (.c 20) (.pow .u 3)) (.mul (.c 36) (.pow .u 2))) (.mul (.c 20) .u)),
    (.add (.add (.add (.mul (.c 16) (.pow .u 3)) (.mul (.c 60) (.pow .u 2))) (.mul (.c 60) .u)) (.c 16)),
    (.add (.add (.add (.mul (.c 4) (.pow .u 3)) (.mul (.c 112) (.pow .u 2))) (.mul (.c 112) .u)) (.c 4)),
    (.sub (.sub (.sub (.mul (.opp (.c 28)) (.pow .u 3)) (.mul (.c 72) (.pow .u 2))) (.mul (.c 72) .u)) (.c 28)),
    (.sub (.add (.add (.mul (.opp (.c 16)) (.pow .u 3)) (.mul (.c 8) (.pow .u 2))) (.mul (.c 8) .u)) (.c 16)),
    (.add (.add (.mul (.c 16) (.pow .u 3)) (.mul (.c 28) (.pow .u 2))) (.mul (.c 16) .u)),
    (.add (.add (.mul (.c 8) (.pow .u 3)) (.mul (.c 16) (.pow .u 2))) (.mul (.c 8) .u)),
    (.sub (.mul (.opp (.c 18)) (.pow .u 2)) (.mul (.c 18) .u)),
    (.mul (.c 4) (.pow .u 3)),
    (.c 0)]

def curve7 : Fin 14 → Form :=
  ![(.sub (.mul (.opp (.c 12)) (.pow .u 3)) (.mul (.c 12) .u)),
    (.sub (.sub (.sub (.sub (.mul (.opp (.c 8)) (.pow .u 4)) (.mul (.c 28) (.pow .u 3))) (.mul (.c 40) (.pow .u 2))) (.mul (.c 28) .u)) (.c 8)),
    (.add (.add (.add (.add (.mul (.c 8) (.pow .u 5)) (.mul (.c 32) (.pow .u 4))) (.mul (.c 24) (.pow .u 3))) (.mul (.c 32) (.pow .u 2))) (.mul (.c 8) .u)),
    (.add (.sub (.sub (.sub (.mul (.c 4) (.pow .u 4)) (.mul (.c 20) (.pow .u 3))) (.mul (.c 48) (.pow .u 2))) (.mul (.c 20) .u)) (.c 4)),
    (.add (.sub (.sub (.mul (.c 12) (.pow .u 4)) (.mul (.c 24) (.pow .u 3))) (.mul (.c 24) (.pow .u 2))) (.mul (.c 12) .u)),
    (.add (.sub (.sub (.sub (.mul (.c 8) (.pow .u 4)) (.mul (.c 12) (.pow .u 3))) (.mul (.c 40) (.pow .u 2))) (.mul (.c 12) .u)) (.c 8)),
    (.add (.add (.add (.add (.mul (.c 4) (.pow .u 4)) (.mul (.c 20) (.pow .u 3))) (.mul (.c 8) (.pow .u 2))) (.mul (.c 20) .u)) (.c 4)),
    (.sub (.sub (.sub (.mul (.opp (.c 4)) (.pow .u 4)) (.mul (.c 4) (.pow .u 3))) (.mul (.c 4) .u)) (.c 4)),
    (.c 0),
    (.sub (.mul (.opp (.c 4)) (.pow .u 3)) (.mul (.c 4) (.pow .u 2))),
    (.sub (.mul (.opp (.c 16)) (.pow .u 3)) (.mul (.c 16) (.pow .u 2))),
    (.add (.add (.mul (.c 14) (.pow .u 3)) (.mul (.c 28) (.pow .u 2))) (.mul (.c 14) .u)),
    (.sub (.mul (.opp (.c 4)) (.pow .u 4)) (.mul (.c 4) (.pow .u 3))),
    (.add (.mul (.c 4) (.pow .u 3)) (.mul (.c 4) (.pow .u 2)))]

def curve8 : Fin 14 → Form :=
  ![(.add (.mul (.c 20) (.pow .u 2)) (.mul (.c 20) .u)),
    (.sub (.sub (.sub (.mul (.opp (.c 16)) (.pow .u 3)) (.mul (.c 60) (.pow .u 2))) (.mul (.c 60) .u)) (.c 16)),
    (.add (.add (.add (.mul (.c 16) (.pow .u 4)) (.mul (.c 32) (.pow .u 3))) (.mul (.c 32) (.pow .u 2))) (.mul (.c 16) .u)),
    (.sub (.sub (.sub (.mul (.opp (.c 28)) (.pow .u 3)) (.mul (.c 80) (.pow .u 2))) (.mul (.c 80) .u)) (.c 28)),
    (.add (.add (.mul (.c 4) (.pow .u 3)) (.mul (.c 12) (.pow .u 2))) (.mul (.c 4) .u)),
    (.add (.add (.add (.mul (.c 16) (.pow .u 3)) (.mul (.c 36) (.pow .u 2))) (.mul (.c 36) .u)) (.c 16)),
    (.add (.add (.add (.mul (.c 20) (.pow .u 3)) (.mul (.c 48) (.pow .u 2))) (.mul (.c 48) .u)) (.c 20)),
    (.sub (.sub (.sub (.mul (.opp (.c 36)) (.pow .u 3)) (.mul (.c 120) (.pow .u 2))) (.mul (.c 120) .u)) (.c 36)),
    (.sub (.mul (.opp (.c 24)) (.pow .u 2)) (.mul (.c 24) .u)),
    (.add (.add (.mul (.c 8) (.pow .u 3)) (.mul (.c 20) (.pow .u 2))) (.mul (.c 8) .u)),
    (.sub (.sub (.mul (.opp (.c 8)) (.pow .u 3)) (.mul (.c 16) (.pow .u 2))) (.mul (.c 8) .u)),
    (.sub (.add (.add (.mul (.opp (.c 8)) (.pow .u 3)) (.mul (.c 2) (.pow .u 2))) (.mul (.c 2) .u)) (.c 8)),
    (.mul (.opp (.c 4)) (.pow .u 3)),
    (.c 0)]

def curve9 : Fin 14 → Form :=
  ![(.sub (.sub (.mul (.opp (.c 64)) (.pow .u 2)) (.mul (.c 124) .u)) (.c 64)),
    (.add (.add (.mul (.c 56) (.pow .u 2)) (.mul (.c 104) .u)) (.c 56)),
    (.add (.add (.mul (.c 8) (.pow .u 3)) (.mul (.c 4) (.pow .u 2))) (.mul (.c 8) .u)),
    (.add (.add (.mul (.c 92) (.pow .u 2)) (.mul (.c 168) .u)) (.c 92)),
    (.add (.mul (.c 36) (.pow .u 2)) (.mul (.c 36) .u)),
    (.sub (.sub (.mul (.opp (.c 32)) (.pow .u 2)) (.mul (.c 64) .u)) (.c 32)),
    (.add (.add (.mul (.c 60) (.pow .u 2)) (.mul (.c 100) .u)) (.c 60)),
    (.add (.mul (.c 4) (.pow .u 2)) (.c 4)),
    (.add (.add (.mul (.c 48) (.pow .u 2)) (.mul (.c 80) .u)) (.c 48)),
    (.sub (.mul (.opp (.c 32)) (.pow .u 2)) (.mul (.c 32) .u)),
    (.sub (.mul (.opp (.c 32)) (.pow .u 2)) (.mul (.c 32) .u)),
    (.mul (.c 8) .u),
    (.c 0),
    (.add (.mul (.c 2) (.pow .u 2)) (.mul (.c 2) .u))]

def curve10 : Fin 14 → Form :=
  ![(.sub (.sub (.mul (.opp (.c 64)) (.pow .u 2)) (.mul (.c 116) .u)) (.c 64)),
    (.add (.add (.mul (.c 56) (.pow .u 2)) (.mul (.c 112) .u)) (.c 56)),
    (.add (.add (.mul (.c 8) (.pow .u 3)) (.mul (.c 4) (.pow .u 2))) (.mul (.c 8) .u)),
    (.sub (.sub (.mul (.opp (.c 12)) (.pow .u 2)) (.mul (.c 24) .u)) (.c 12)),
    (.sub (.mul (.opp (.c 60)) (.pow .u 2)) (.mul (.c 60) .u)),
    (.sub (.sub (.mul (.opp (.c 32)) (.pow .u 2)) (.mul (.c 64) .u)) (.c 32)),
    (.sub (.sub (.mul (.opp (.c 20)) (.pow .u 2)) (.mul (.c 52) .u)) (.c 20)),
    (.add (.add (.mul (.c 60) (.pow .u 2)) (.mul (.c 120) .u)) (.c 60)),
    (.add (.add (.mul (.c 32) (.pow .u 2)) (.mul (.c 64) .u)) (.c 32)),
    (.sub (.mul (.opp (.c 32)) (.pow .u 2)) (.mul (.c 32) .u)),
    (.sub (.mul (.opp (.c 16)) (.pow .u 2)) (.mul (.c 16) .u)),
    (.sub (.sub (.mul (.opp (.c 4)) (.pow .u 2)) (.mul (.c 8) .u)) (.c 4)),
    (.c 0),
    (.add (.mul (.c 2) (.pow .u 2)) (.mul (.c 2) .u))]

def curve11 : Fin 14 → Form :=
  ![(.add (.add (.add (.mul (.c 18) (.pow .u 5)) (.mul (.c 20) (.pow .u 4))) (.mul (.c 20) (.pow .u 2))) (.mul (.c 18) .u)),
    (.sub (.sub (.sub (.sub (.mul (.opp (.c 28)) (.pow .u 5)) (.mul (.c 126) (.pow .u 4))) (.mul (.c 196) (.pow .u 3))) (.mul (.c 126) (.pow .u 2))) (.mul (.c 28) .u)),
    (.sub (.add (.add (.add (.mul (.opp (.c 2)) (.pow .u 6)) (.mul (.c 146) (.pow .u 5))) (.mul (.c 300) (.pow .u 4))) (.mul (.c 146) (.pow .u 3))) (.mul (.c 2) (.pow .u 2))),
    (.sub (.sub (.add (.add (.add (.sub (.mul (.opp (.c 2)) (.pow .u 6)) (.mul (.c 12) (.pow .u 5))) (.mul (.c 6) (.pow .u 4))) (.mul (.c 32) (.pow .u 3))) (.mul (.c 6) (.pow .u 2))) (.mul (.c 12) .u)) (.c 2)),
    (.sub (.add (.add (.add (.add (.mul (.opp (.c 2)) (.pow .u 6)) (.mul (.c 4) (.pow .u 5))) (.mul (.c 76) (.pow .u 4))) (.mul (.c 76) (.pow .u 3))) (.mul (.c 4) (.pow .u 2))) (.mul (.c 2) .u)),
    (.add (.add (.mul (.c 66) (.pow .u 4)) (.mul (.c 132) (.pow .u 3))) (.mul (.c 66) (.pow .u 2))),
    (.sub (.sub (.add (.add (.add (.sub (.mul (.opp (.c 2)) (.pow .u 6)) (.mul (.c 20) (.pow .u 5))) (.mul (.c 54) (.pow .u 4))) (.mul (.c 148) (.pow .u 3))) (.mul (.c 54) (.pow .u 2))) (.mul (.c 20) .u)) (.c 2)),
    (.add (.sub (.sub (.sub (.mul (.c 2) (.pow .u 6)) (.mul (.c 70) (.pow .u 4))) (.mul (.c 136) (.pow .u 3))) (.mul (.c 70) (.pow .u 2))) (.c 2)),
    (.sub (.add (.add (.add (.mul (.opp (.c 10)) (.pow .u 5)) (.mul (.c 10) (.pow .u 4))) (.mul (.c 40) (.pow .u 3))) (.mul (.c 10) (.pow .u 2))) (.mul (.c 10) .u)),
    (.add (.add (.add (.mul (.c 6) (.pow .u 5)) (.mul (.c 60) (.pow .u 4))) (.mul (.c 60) (.pow .u 3))) (.mul (.c 6) (.pow .u 2))),
    (.add (.mul (.c 24) (.pow .u 4)) (.mul (.c 24) (.pow .u 3))),
    (.add (.add (.sub (.add (.mul (.c 7) (.pow .u 5)) (.mul (.c 2) (.pow .u 4))) (.mul (.c 10) (.pow .u 3))) (.mul (.c 2) (.pow .u 2))) (.mul (.c 7) .u)),
    (.sub (.add (.add (.mul (.opp (.c 2)) (.pow .u 6)) (.mul (.c 4) (.pow .u 5))) (.mul (.c 4) (.pow .u 4))) (.mul (.c 2) (.pow .u 3))),
    (.add (.add (.add (.pow .u 5) (.pow .u 4)) (.pow .u 3)) (.pow .u 2))]

def curve12 : Fin 14 → Form :=
  ![(.sub (.add (.mul (.opp (.c 4)) (.pow .u 3)) (.mul (.c 16) (.pow .u 2))) (.mul (.c 4) .u)),
    (.sub (.sub (.sub (.sub (.mul (.opp (.c 12)) (.pow .u 4)) (.mul (.c 48) (.pow .u 3))) (.mul (.c 72) (.pow .u 2))) (.mul (.c 48) .u)) (.c 12)),
    (.add (.add (.add (.add (.mul (.c 12) (.pow .u 5)) (.mul (.c 52) (.pow .u 4))) (.mul (.c 56) (.pow .u 3))) (.mul (.c 52) (.pow .u 2))) (.mul (.c 12) .u)),
    (.add (.sub (.mul (.c 4) (.pow .u 4)) (.mul (.c 8) (.pow .u 2))) (.c 4)),
    (.add (.sub (.sub (.mul (.c 16) (.pow .u 4)) (.mul (.c 8) (.pow .u 3))) (.mul (.c 8) (.pow .u 2))) (.mul (.c 16) .u)),
    (.add (.sub (.sub (.sub (.mul (.c 12) (.pow .u 4)) (.mul (.c 8) (.pow .u 3))) (.mul (.c 40) (.pow .u 2))) (.mul (.c 8) .u)) (.c 12)),
    (.add (.add (.add (.add (.mul (.c 4) (.pow .u 4)) (.mul (.c 52) (.pow .u 3))) (.mul (.c 72) (.pow .u 2))) (.mul (.c 52) .u)) (.c 4)),
    (.sub (.sub (.sub (.sub (.mul (.opp (.c 4)) (.pow .u 4)) (.mul (.c 8) (.pow .u 3))) (.mul (.c 8) (.pow .u 2))) (.mul (.c 8) .u)) (.c 4)),
    (.c 0),
    (.c 0),
    (.sub (.mul (.opp (.c 16)) (.pow .u 3)) (.mul (.c 16) (.pow .u 2))),
    (.add (.add (.mul (.c 8) (.pow .u 3)) (.mul (.c 16) (.pow .u 2))) (.mul (.c 8) .u)),
    (.c 0),
    (.add (.mul (.c 4) (.pow .u 3)) (.mul (.c 4) (.pow .u 2)))]

def curve13 : Fin 14 → Form :=
  ![(.add (.add (.add (.add (.mul (.c 64) (.pow .u 5)) (.mul (.c 234) (.pow .u 4))) (.mul (.c 344) (.pow .u 3))) (.mul (.c 234) (.pow .u 2))) (.mul (.c 64) .u)),
    (.add (.sub (.sub (.sub (.sub (.sub (.mul (.c 2) (.pow .u 6)) (.mul (.c 42) (.pow .u 5))) (.mul (.c 168) (.pow .u 4))) (.mul (.c 248) (.pow .u 3))) (.mul (.c 168) (.pow .u 2))) (.mul (.c 42) .u)) (.c 2)),
    (.sub (.add (.add (.add (.add (.add (.mul (.opp (.c 2)) (.pow .u 7)) (.mul (.c 2) (.pow .u 6))) (.mul (.c 30) (.pow .u 5))) (.mul (.c 48) (.pow .u 4))) (.mul (.c 30) (.pow .u 3))) (.mul (.c 2) (.pow .u 2))) (.mul (.c 2) .u)),
    (.add (.sub (.sub (.sub (.sub (.sub (.mul (.c 4) (.pow .u 6)) (.mul (.c 80) (.pow .u 5))) (.mul (.c 364) (.pow .u 4))) (.mul (.c 560) (.pow .u 3))) (.mul (.c 364) (.pow .u 2))) (.mul (.c 80) .u)) (.c 4)),
    (.add (.sub (.sub (.sub (.sub (.mul (.c 2) (.pow .u 6)) (.mul (.c 34) (.pow .u 5))) (.mul (.c 138) (.pow .u 4))) (.mul (.c 138) (.pow .u 3))) (.mul (.c 34) (.pow .u 2))) (.mul (.c 2) .u)),
    (.sub (.add (.add (.add (.add (.add (.mul (.opp (.c 2)) (.pow .u 6)) (.mul (.c 30) (.pow .u 5))) (.mul (.c 108) (.pow .u 4))) (.mul (.c 152) (.pow .u 3))) (.mul (.c 108) (.pow .u 2))) (.mul (.c 30) .u)) (.c 2)),
    (.add (.add (.add (.add (.add (.add (.mul (.c 4) (.pow .u 6)) (.mul (.c 18) (.pow .u 5))) (.mul (.c 58) (.pow .u 4))) (.mul (.c 84) (.pow .u 3))) (.mul (.c 58) (.pow .u 2))) (.mul (.c 18) .u)) (.c 4)),
    (.sub (.sub (.sub (.sub (.sub (.sub (.mul (.opp (.c 4)) (.pow .u 6)) (.mul (.c 56) (.pow .u 5))) (.mul (.c 180) (.pow .u 4))) (.mul (.c 256) (.pow .u 3))) (.mul (.c 180) (.pow .u 2))) (.mul (.c 56) .u)) (.c 4)),
    (.sub (.sub (.sub (.sub (.mul (.opp (.c 30)) (.pow .u 5)) (.mul (.c 110) (.pow .u 4))) (.mul (.c 160) (.pow .u 3))) (.mul (.c 110) (.pow .u 2))) (.mul (.c 30) .u)),
    (.add (.add (.add (.mul (.c 42) (.pow .u 5)) (.mul (.c 112) (.pow .u 4))) (.mul (.c 112) (.pow .u 3))) (.mul (.c 42) (.pow .u 2))),
    (.add (.add (.add (.mul (.c 32) (.pow .u 5)) (.mul (.c 80) (.pow .u 4))) (.mul (.c 80) (.pow .u 3))) (.mul (.c 32) (.pow .u 2))),
    (.sub (.sub (.sub (.sub (.mul (.opp (.c 33)) (.pow .u 5)) (.mul (.c 128) (.pow .u 4))) (.mul (.c 190) (.pow .u 3))) (.mul (.c 128) (.pow .u 2))) (.mul (.c 33) .u)),
    (.add (.add (.add (.mul (.c 4) (.pow .u 6)) (.mul (.c 10) (.pow .u 5))) (.mul (.c 10) (.pow .u 4))) (.mul (.c 4) (.pow .u 3))),
    (.sub (.sub (.sub (.mul (.opp (.c 6)) (.pow .u 5)) (.mul (.c 16) (.pow .u 4))) (.mul (.c 16) (.pow .u 3))) (.mul (.c 6) (.pow .u 2)))]

def curveEntry : Fin 14 → Fin 14 → Form :=
  ![curve0, curve1, curve2, curve3, curve4, curve5, curve6, curve7, curve8, curve9, curve10, curve11, curve12, curve13]

end
end Ericksen.AppendixJ.Radix
