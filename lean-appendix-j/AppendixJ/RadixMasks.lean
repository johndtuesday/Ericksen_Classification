import AppendixJ.RadixScalar

namespace Ericksen.AppendixJ.Radix
noncomputable section
set_option maxHeartbeats 6400000
set_option maxRecDepth 14000

def twist (c : Fin 4) (x : Four) : Four :=
  ![x,turnV x,turnW x,turnV (turnW x)] c

def rowOff : Fin 14 → Fin 4 := ![0,3,3,1,3,2,3,0,1,0,1,0,2,0]
def colOff : Fin 14 → Fin 4 := ![3,0,1,2,2,3,0,1,2,0,3,0,3,2]

def scaleOff : Fin 14 → Form :=
  ![(.mul (.mul .u (.sub .h (.c 1))) (.add (.c 1) (.mul .h (.sub .u (.c 1))))),
    (.mul .h .u),
    (.sub .h (.c 1)),
    (.mul (.mul .u (.sub .h (.c 1))) (.add (.c 1) (.mul .h (.sub .u (.c 1))))),
    (.mul (.mul (.mul .h .u) (.sub .h (.c 1))) (.add (.c 1) (.mul .h (.sub .u (.c 1))))),
    (.mul (.mul .h .u) (.sub .h (.c 1))),
    (.mul (.sub .h (.c 1)) (.add (.c 1) (.mul .h (.sub .u (.c 1))))),
    (.mul (.mul (.mul .h .u) (.sub .h (.c 1))) (.add (.c 1) (.mul .h (.sub .u (.c 1))))),
    (.c 1),
    (.mul .u (.add (.c 1) (.mul .h (.sub .u (.c 1))))),
    (.mul .u (.sub .h (.c 1))),
    (.mul (.mul (.mul (.pow .h 2) (.pow .u 2)) (.sub .h (.c 1))) (.add (.c 1) (.mul .h (.sub .u (.c 1))))),
    (.mul (.sub .h (.c 1)) (.add (.c 1) (.mul .h (.sub .u (.c 1))))),
    (.mul (.mul .u (.sub .h (.c 1))) (.add (.c 1) (.mul .h (.sub .u (.c 1)))))]

def rowOn : Fin 14 → Fin 4 := ![1,2,3,2,1,0,3,0,1,3,2,0,0,0]
def colOn : Fin 14 → Fin 4 := ![2,3,0,1,0,3,0,1,3,2,2,1,0,0]

def scaleOn : Fin 14 → Form :=
  ![(.mul .u (.add .u (.c 1))),
    .u,
    (.mul .u (.add .u (.c 1))),
    (.mul (.pow .u 3) (.add .u (.c 1))),
    (.mul (.pow .u 3) (.add .u (.c 1))),
    (.mul (.pow .u 4) (.add .u (.c 1))),
    (.mul (.pow .u 2) (.add .u (.c 1))),
    (.mul (.pow .u 3) (.add .u (.c 1))),
    (.mul (.pow .u 3) (.add .u (.c 1))),
    (.mul .u (.add .u (.c 1))),
    (.mul (.pow .u 2) (.add .u (.c 1))),
    (.mul (.pow .u 5) (.add .u (.c 1))),
    (.mul (.pow .u 3) (.add .u (.c 1))),
    (.mul (.pow .u 4) (.pow (.add .u (.c 1)) 2))]

end
end Ericksen.AppendixJ.Radix
