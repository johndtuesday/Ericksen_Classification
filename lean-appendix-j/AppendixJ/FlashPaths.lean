import AppendixJ.FlashLaunch

namespace Ericksen.AppendixJ.Collision
open MvPolynomial Jet Section Radix
noncomputable section
set_option maxHeartbeats 40000000
set_option maxRecDepth 32000
set_option synthInstance.maxHeartbeats 260000
variable {s u : ℝ} {a : ℂ}

def linear (i : Fin 17) : Bag :=
  match i.val with
  | 2 => ⟨true,[(68719476736,⟨(.c 1), 0⟩)]⟩
  | 3 => ⟨true,[(1073741824,⟨(.add (.opp (.mul (.c 4) (.pow .h 5))) (.mul (.c 4) (.pow .h 3))), 1⟩),
     (16777216,⟨(.c 1), 0⟩),
     (4096,⟨(.opp (.c 2)), 0⟩),
     (1,⟨(.add (.opp (.mul (.c 4) (.pow .h 5))) (.mul (.c 4) (.pow .h 3))), 1⟩)]⟩
  | 5 => ⟨true,[(64,⟨(.add (.opp (.pow .h 5)) (.add (.mul (.c 2) (.pow .h 3)) (.opp .h))), 1⟩)]⟩
  | 6 => ⟨true,[(1073741824,⟨(.c 1), 0⟩)]⟩
  | 7 => ⟨true,[(16777216,⟨(.c 1), 0⟩)]⟩
  | 8 => ⟨true,[(64,⟨(.add (.pow .h 6) (.add (.opp (.mul (.c 2) (.pow .h 4))) (.pow .h 2))), 1⟩)]⟩
  | 9 => ⟨true,[(262144,⟨(.c 1), 0⟩)]⟩
  | 10 => ⟨true,[(4096,⟨(.mul (.c 3) .h), 0⟩),
     (1,⟨(.c 1), 0⟩)]⟩
  | 11 => ⟨true,[(4096,⟨(.c 1), 0⟩)]⟩
  | 13 => ⟨true,[(64,⟨(.c 1), 0⟩)]⟩
  | 15 => ⟨true,[(1,⟨(.c 1), 0⟩)]⟩
  | _ => .empty

def plane (i : Fin 17) : Bag :=
  match i.val with
  | 2 => ⟨true,[(68719476736,⟨(.c 1), 0⟩)]⟩
  | 3 => ⟨true,[(1,⟨(.add (.mul (.c 2) (.pow .h 5)) (.opp (.mul (.c 2) (.pow .h 3)))), 1⟩)]⟩
  | 7 => ⟨true,[(1,⟨(.add (.mul (.c 2) (.pow .h 5)) (.opp (.mul (.c 2) (.pow .h 3)))), 1⟩)]⟩
  | 10 => ⟨true,[(1,⟨(.add (.opp (.mul (.c 2) (.pow .h 6))) (.mul (.c 2) (.pow .h 4))), 1⟩)]⟩
  | 11 => ⟨true,[(1,⟨(.add (.opp (.mul (.c 2) (.pow .h 5))) (.mul (.c 2) (.pow .h 3))), 1⟩)]⟩
  | 15 => ⟨true,[(1,⟨(.c 1), 0⟩)]⟩
  | _ => .empty

def bend (i : Fin 17) : Bag :=
  match i.val with
  | 5 => ⟨true,[(68719476737,⟨(.add (.opp (.pow .h 4)) (.pow .h 2)), 1⟩)]⟩
  | 8 => ⟨true,[(68719476737,⟨(.add (.opp (.pow .h 5)) (.pow .h 3)), 1⟩)]⟩
  | _ => .empty

def curve (i : Fin 17) : Bag :=
  match i.val with
  | 3 => ⟨true,[(68719476800,⟨(.add (.add (.opp (.mul (.c 2) (.pow .h 12))) (.mul (.c 8) (.pow .h 10))) (.add (.opp (.mul (.c 12) (.pow .h 8))) (.add (.mul (.c 8) (.pow .h 6)) (.opp (.mul (.c 2) (.pow .h 4)))))), 2⟩),
     (1074003968,⟨(.add (.opp (.mul (.c 20) (.pow .h 4))) (.mul (.c 20) (.pow .h 2))), 1⟩),
     (1073741888,⟨(.add (.mul (.c 2) (.pow .h 4)) (.add (.opp (.mul (.c 4) (.pow .h 2))) (.c 2))), 1⟩),
     (17039360,⟨(.add (.opp (.mul (.c 44) (.pow .h 5))) (.mul (.c 44) (.pow .h 3))), 1⟩),
     (16777280,⟨(.add (.add (.opp (.mul (.c 2) (.pow .h 13))) (.add (.opp (.mul (.c 6) (.pow .h 11))) (.mul (.c 28) (.pow .h 9)))) (.add (.opp (.mul (.c 28) (.pow .h 7))) (.add (.mul (.c 6) (.pow .h 5)) (.mul (.c 2) (.pow .h 3))))), 2⟩),
     (266240,⟨(.add (.opp (.mul (.c 12) (.pow .h 5))) (.mul (.c 12) (.pow .h 3))), 1⟩),
     (262145,⟨(.add (.mul (.c 12) (.pow .h 4)) (.opp (.mul (.c 12) (.pow .h 2)))), 1⟩),
     (4160,⟨(.add (.add (.opp (.mul (.c 2) (.pow .h 13))) (.add (.mul (.c 2) (.pow .h 11)) (.mul (.c 4) (.pow .h 9)))) (.add (.opp (.mul (.c 4) (.pow .h 7))) (.add (.opp (.mul (.c 2) (.pow .h 5))) (.mul (.c 2) (.pow .h 3))))), 2⟩),
     (65,⟨(.add (.pow .h 4) (.add (.opp (.mul (.c 2) (.pow .h 2))) (.c 1))), 1⟩)]⟩
  | 5 => ⟨true,[(69793218560,⟨(.add (.pow .h 4) (.opp (.pow .h 2))), 1⟩),
     (68736253952,⟨(.add (.opp (.mul (.c 4) (.pow .h 5))) (.mul (.c 4) (.pow .h 3))), 1⟩),
     (68719480832,⟨(.add (.opp (.mul (.c 2) (.pow .h 5))) (.mul (.c 2) (.pow .h 3))), 1⟩),
     (2147483648,⟨(.add (.add (.opp (.mul (.c 6) (.pow .h 10))) (.mul (.c 130) (.pow .h 8))) (.add (.opp (.mul (.c 130) (.pow .h 6))) (.mul (.c 6) (.pow .h 4)))), 2⟩),
     (1090519040,⟨(.add (.mul (.c 6) (.pow .h 5)) (.add (.mul (.c 61) (.pow .h 3)) (.mul (.c 6) .h))), 1⟩),
     (1073745920,⟨(.add (.mul (.c 12) (.pow .h 5)) (.add (.mul (.c 105) (.pow .h 3)) (.mul (.c 12) .h))), 1⟩),
     (1073741825,⟨(.add (.mul (.c 2) (.pow .h 4)) (.add (.mul (.c 24) (.pow .h 2)) (.c 2))), 1⟩),
     (33554432,⟨(.add (.opp (.mul (.c 6) (.pow .h 6))) (.add (.mul (.c 9) (.pow .h 4)) (.opp (.mul (.c 6) (.pow .h 2))))), 1⟩),
     (16781312,⟨(.add (.opp (.mul (.c 4) (.pow .h 6))) (.add (.opp (.mul (.c 14) (.pow .h 4))) (.opp (.mul (.c 4) (.pow .h 2))))), 1⟩),
     (16777217,⟨(.add (.mul (.c 2) (.pow .h 5)) (.add (.opp (.mul (.c 15) (.pow .h 3))) (.mul (.c 2) .h))), 1⟩),
     (262208,⟨(.add (.add (.opp (.mul (.c 18) (.pow .h 10))) (.mul (.c 54) (.pow .h 8))) (.add (.opp (.mul (.c 54) (.pow .h 6))) (.mul (.c 18) (.pow .h 4)))), 2⟩),
     (8192,⟨(.add (.mul (.c 2) (.pow .h 6)) (.add (.mul (.c 73) (.pow .h 4)) (.mul (.c 2) (.pow .h 2)))), 1⟩),
     (4097,⟨(.add (.mul (.c 2) (.pow .h 5)) (.add (.mul (.c 81) (.pow .h 3)) (.mul (.c 2) .h))), 1⟩),
     (128,⟨(.add (.add (.opp (.pow .h 10)) (.opp (.mul (.c 11) (.pow .h 8)))) (.add (.mul (.c 24) (.pow .h 6)) (.add (.opp (.mul (.c 11) (.pow .h 4))) (.opp (.pow .h 2))))), 2⟩),
     (2,⟨(.mul (.c 24) (.pow .h 2)), 1⟩)]⟩
  | 8 => ⟨true,[(69793218560,⟨(.add (.mul (.c 3) (.pow .h 5)) (.opp (.mul (.c 3) (.pow .h 3)))), 1⟩),
     (68736253952,⟨(.opp (.c 1)), 0⟩),
     (68719480832,⟨(.add (.mul (.c 2) (.pow .h 6)) (.opp (.mul (.c 2) (.pow .h 4)))), 1⟩),
     (68719476737,⟨(.add (.mul (.c 2) (.pow .h 5)) (.opp (.mul (.c 2) (.pow .h 3)))), 1⟩),
     (2147483648,⟨(.add (.add (.opp (.mul (.c 26) (.pow .h 11))) (.mul (.c 190) (.pow .h 9))) (.add (.opp (.mul (.c 190) (.pow .h 7))) (.mul (.c 26) (.pow .h 5)))), 2⟩),
     (1090519040,⟨(.add (.mul (.c 10) (.pow .h 6)) (.add (.mul (.c 49) (.pow .h 4)) (.mul (.c 10) (.pow .h 2)))), 1⟩),
     (1073745920,⟨(.add (.mul (.c 4) (.pow .h 6)) (.add (.mul (.c 117) (.pow .h 4)) (.mul (.c 4) (.pow .h 2)))), 1⟩),
     (1073741825,⟨(.add (.opp (.mul (.c 2) (.pow .h 5))) (.add (.mul (.c 32) (.pow .h 3)) (.opp (.mul (.c 2) .h)))), 1⟩),
     (33554432,⟨(.add (.opp (.mul (.c 4) (.pow .h 7))) (.add (.mul (.c 5) (.pow .h 5)) (.opp (.mul (.c 4) (.pow .h 3))))), 1⟩),
     (16781312,⟨(.add (.opp (.mul (.c 4) (.pow .h 7))) (.add (.opp (.mul (.c 22) (.pow .h 5))) (.opp (.mul (.c 4) (.pow .h 3))))), 1⟩),
     (16777217,⟨(.opp (.mul (.c 15) (.pow .h 4))), 1⟩),
     (524288,⟨(.add (.opp (.mul (.c 8) (.pow .h 5))) (.mul (.c 8) (.pow .h 3))), 1⟩),
     (262208,⟨(.add (.add (.opp (.mul (.c 14) (.pow .h 11))) (.mul (.c 42) (.pow .h 9))) (.add (.opp (.mul (.c 42) (.pow .h 7))) (.mul (.c 14) (.pow .h 5)))), 2⟩),
     (8192,⟨(.mul (.c 69) (.pow .h 5)), 1⟩),
     (4097,⟨(.mul (.c 81) (.pow .h 4)), 1⟩),
     (128,⟨(.add (.add (.opp (.pow .h 11)) (.opp (.mul (.c 11) (.pow .h 9)))) (.add (.mul (.c 24) (.pow .h 7)) (.add (.opp (.mul (.c 11) (.pow .h 5))) (.opp (.pow .h 3))))), 2⟩),
     (2,⟨(.mul (.c 24) (.pow .h 3)), 1⟩)]⟩
  | 10 => ⟨true,[(68719476800,⟨(.add (.add (.mul (.c 2) (.pow .h 13)) (.opp (.mul (.c 8) (.pow .h 11)))) (.add (.mul (.c 12) (.pow .h 9)) (.add (.opp (.mul (.c 8) (.pow .h 7))) (.mul (.c 2) (.pow .h 5))))), 2⟩),
     (1074003968,⟨(.add (.mul (.c 16) (.pow .h 5)) (.opp (.mul (.c 16) (.pow .h 3)))), 1⟩),
     (1073741888,⟨(.add (.opp (.pow .h 5)) (.add (.mul (.c 2) (.pow .h 3)) (.opp .h))), 1⟩),
     (17039360,⟨(.c 11), 0⟩),
     (16777280,⟨(.add (.add (.mul (.c 2) (.pow .h 14)) (.add (.mul (.c 6) (.pow .h 12)) (.opp (.mul (.c 28) (.pow .h 10))))) (.add (.mul (.c 28) (.pow .h 8)) (.add (.opp (.mul (.c 6) (.pow .h 6))) (.opp (.mul (.c 2) (.pow .h 4)))))), 2⟩),
     (266240,⟨(.c 3), 0⟩),
     (262145,⟨(.add (.opp (.mul (.c 12) (.pow .h 5))) (.mul (.c 12) (.pow .h 3))), 1⟩),
     (4160,⟨(.add (.add (.mul (.c 2) (.pow .h 14)) (.add (.mul (.c 6) (.pow .h 12)) (.opp (.mul (.c 28) (.pow .h 10))))) (.add (.mul (.c 28) (.pow .h 8)) (.add (.opp (.mul (.c 6) (.pow .h 6))) (.opp (.mul (.c 2) (.pow .h 4)))))), 2⟩)]⟩
  | 12 => ⟨true,[(68719476800,⟨(.add (.opp (.mul (.c 2) (.pow .h 12))) (.add (.mul (.c 4) (.pow .h 8)) (.opp (.mul (.c 2) (.pow .h 4))))), 2⟩),
     (1074003968,⟨(.add (.mul (.c 8) (.pow .h 4)) (.opp (.mul (.c 8) (.pow .h 2)))), 1⟩),
     (1073741888,⟨(.add (.opp (.mul (.c 4) (.pow .h 4))) (.add (.mul (.c 8) (.pow .h 2)) (.opp (.c 4)))), 1⟩),
     (17039360,⟨(.add (.mul (.c 24) (.pow .h 5)) (.opp (.mul (.c 24) (.pow .h 3)))), 1⟩),
     (16777280,⟨(.add (.add (.mul (.c 6) (.pow .h 13)) (.add (.mul (.c 6) (.pow .h 11)) (.opp (.mul (.c 48) (.pow .h 9))))) (.add (.mul (.c 48) (.pow .h 7)) (.add (.opp (.mul (.c 6) (.pow .h 5))) (.opp (.mul (.c 6) (.pow .h 3)))))), 2⟩),
     (266240,⟨(.add (.opp (.mul (.c 48) (.pow .h 5))) (.mul (.c 48) (.pow .h 3))), 1⟩),
     (262145,⟨(.add (.opp (.mul (.c 36) (.pow .h 4))) (.mul (.c 36) (.pow .h 2))), 1⟩),
     (4160,⟨(.add (.add (.mul (.c 6) (.pow .h 13)) (.add (.opp (.mul (.c 6) (.pow .h 11))) (.opp (.mul (.c 12) (.pow .h 9))))) (.add (.mul (.c 12) (.pow .h 7)) (.add (.mul (.c 6) (.pow .h 5)) (.opp (.mul (.c 6) (.pow .h 3)))))), 2⟩)]⟩
  | 14 => ⟨true,[(68719476800,⟨(.add (.mul (.c 2) (.pow .h 13)) (.add (.opp (.mul (.c 4) (.pow .h 9))) (.mul (.c 2) (.pow .h 5)))), 2⟩),
     (1074003968,⟨(.add (.mul (.c 8) (.pow .h 5)) (.opp (.mul (.c 8) (.pow .h 3)))), 1⟩),
     (17039360,⟨(.c 6), 0⟩),
     (16777280,⟨(.add (.add (.mul (.c 2) (.pow .h 14)) (.add (.mul (.c 2) (.pow .h 12)) (.opp (.mul (.c 16) (.pow .h 10))))) (.add (.mul (.c 16) (.pow .h 8)) (.add (.opp (.mul (.c 2) (.pow .h 6))) (.opp (.mul (.c 2) (.pow .h 4)))))), 2⟩),
     (262145,⟨(.add (.opp (.mul (.c 12) (.pow .h 5))) (.mul (.c 12) (.pow .h 3))), 1⟩),
     (4160,⟨(.add (.add (.mul (.c 2) (.pow .h 14)) (.add (.mul (.c 22) (.pow .h 12)) (.opp (.mul (.c 76) (.pow .h 10))))) (.add (.mul (.c 76) (.pow .h 8)) (.add (.opp (.mul (.c 22) (.pow .h 6))) (.opp (.mul (.c 2) (.pow .h 4)))))), 2⟩),
     (65,⟨(.add (.pow .h 5) (.add (.opp (.mul (.c 2) (.pow .h 3))) .h)), 1⟩)]⟩
  | 16 => ⟨true,[(68719476800,⟨(.add (.mul (.c 4) (.pow .h 7)) (.mul (.c 4) (.pow .h 3))), 1⟩),
     (1073741888,⟨(.add (.add (.opp (.mul (.c 2) (.pow .h 7))) (.mul (.c 26) (.pow .h 5))) (.add (.opp (.mul (.c 26) (.pow .h 3))) (.mul (.c 2) .h))), 1⟩),
     (16777280,⟨(.add (.add (.opp (.mul (.c 4) (.pow .h 8))) (.opp (.mul (.c 16) (.pow .h 6)))) (.add (.mul (.c 16) (.pow .h 4)) (.mul (.c 4) (.pow .h 2)))), 1⟩),
     (266240,⟨(.mul (.c 224) (.pow .h 6)), 1⟩),
     (262145,⟨(.mul (.c 112) (.pow .h 5)), 1⟩),
     (4160,⟨(.add (.add (.opp (.mul (.c 4) (.pow .h 8))) (.mul (.c 24) (.pow .h 6))) (.add (.opp (.mul (.c 24) (.pow .h 4))) (.mul (.c 4) (.pow .h 2)))), 1⟩),
     (65,⟨(.add (.mul (.c 8) (.pow .h 5)) (.opp (.mul (.c 8) (.pow .h 3)))), 1⟩)]⟩
  | _ => .empty

def onLine (i : Fin 17) : Coeffs
  | 0 => center i
  | 1 => linear i
  | _ => .empty

def onPlane (i : Fin 17) : Coeffs
  | 0 => center i
  | 1 => plane i
  | 2 => bend i
  | _ => .empty

def onCurve (i : Fin 17) : Coeffs
  | 0 => center i
  | 1 => linear i
  | 2 => curve i
  | _ => .empty

def target (t : Axial.Terms) : Bag :=
  ⟨true,t.map fun z => (z.1,⟨.opp z.2,0⟩)⟩
def quadratic (p : Expr) (r : Axial.Source) : Bool :=
  (((extract onLine p 2).scale ⟨r.scale,0⟩).add (target r.quadratic)).check
def restricted (p : Expr) (r : Axial.Source) : Bool :=
  (((extract onPlane p 3).scale ⟨r.scale,0⟩).add
    (target [(137438953473,.mul (.mul (.c 2) .h) r.planeCoeff)])).check

end
end Ericksen.AppendixJ.Collision
