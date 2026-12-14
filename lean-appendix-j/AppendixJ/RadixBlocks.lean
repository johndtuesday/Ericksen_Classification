import AppendixJ.RadixWeights0
import AppendixJ.RadixWeights9
import AppendixJ.RadixWeights18
import AppendixJ.RadixWeights27
import AppendixJ.RadixWeights36
import AppendixJ.RadixWeights45
import AppendixJ.RadixWeights54
import AppendixJ.RadixWeights63

namespace Ericksen.AppendixJ.Radix
noncomputable section
set_option maxHeartbeats 6400000
set_option maxRecDepth 14000

/-- Products by the nine coordinates of the normalized center.
The two elementary operations impose v² = h−1 and w² = −h. -/
def headMul (i : Fin 9) (x : Four) : Four :=
  ![turnW x,turnW (turnV x),turnW (turnW x),
    times (.opp (.c 1)) (turnV x),times (.opp (.c 1)) (turnV (turnV x)),
    times (.opp (.c 1)) (turnV (turnW x)),x,turnV x,turnW x] i

/-- Each displayed linear operation below contributes one copy
of the common denominator 4 s u h (h−1). -/
def normalBlock (x : Fin 9 → Four) (s : Fin 27) : Four :=
  match s.val with
  | 0 => plus (plus (plus (plus (times c0 (plus (headMul 0 (x 1)) (headMul 1 (x 0)))) (times c1 (plus (headMul 0 (x 5)) (headMul 5 (x 0))))) (times c2 (plus (headMul 1 (x 8)) (headMul 8 (x 1))))) (times c3 (plus (headMul 3 (x 6)) (headMul 6 (x 3))))) (times c1 (plus (headMul 5 (x 8)) (headMul 8 (x 5))))
  | 1 => plus (plus (plus (plus (plus (plus (times c1 (plus (headMul 1 (x 1)) (headMul 1 (x 1)))) (times c4 (plus (headMul 2 (x 2)) (headMul 2 (x 2))))) (times c5 (plus (headMul 2 (x 4)) (headMul 4 (x 2))))) (times c6 (plus (headMul 3 (x 7)) (headMul 7 (x 3))))) (times c7 (plus (headMul 4 (x 4)) (headMul 4 (x 4))))) (times c8 (plus (headMul 4 (x 6)) (headMul 6 (x 4))))) (times c9 (plus (headMul 6 (x 6)) (headMul 6 (x 6))))
  | 2 => plus (plus (plus (times c10 (plus (headMul 0 (x 3)) (headMul 3 (x 0)))) (times c10 (plus (headMul 1 (x 6)) (headMul 6 (x 1))))) (times c0 (plus (headMul 2 (x 5)) (headMul 5 (x 2))))) (times c10 (plus (headMul 3 (x 8)) (headMul 8 (x 3))))
  | 3 => plus (plus (times c1 (plus (headMul 0 (x 4)) (headMul 4 (x 0)))) (times c1 (plus (headMul 1 (x 3)) (headMul 3 (x 1))))) (times c0 (plus (headMul 3 (x 5)) (headMul 5 (x 3))))
  | 4 => plus (plus (plus (times c11 (plus (headMul 0 (x 3)) (headMul 3 (x 0)))) (times c0 (plus (headMul 1 (x 4)) (headMul 4 (x 1))))) (times c11 (plus (headMul 1 (x 6)) (headMul 6 (x 1))))) (times c11 (plus (headMul 3 (x 8)) (headMul 8 (x 3))))
  | 5 => plus (plus (plus (plus (plus (plus (times c12 (plus (headMul 0 (x 8)) (headMul 8 (x 0)))) (times c13 (plus (headMul 2 (x 2)) (headMul 2 (x 2))))) (times c5 (plus (headMul 2 (x 4)) (headMul 4 (x 2))))) (times c14 (plus (headMul 2 (x 6)) (headMul 6 (x 2))))) (times c15 (plus (headMul 4 (x 4)) (headMul 4 (x 4))))) (times c1 (plus (headMul 5 (x 5)) (headMul 5 (x 5))))) (times c16 (plus (headMul 6 (x 6)) (headMul 6 (x 6))))
  | 6 => plus (times c0 (plus (headMul 1 (x 6)) (headMul 6 (x 1)))) (times c0 (plus (headMul 5 (x 6)) (headMul 6 (x 5))))
  | 7 => plus (plus (plus (times c2 (plus (headMul 0 (x 4)) (headMul 4 (x 0)))) (times c2 (plus (headMul 1 (x 3)) (headMul 3 (x 1))))) (times c1 (plus (headMul 4 (x 8)) (headMul 8 (x 4))))) (times c1 (plus (headMul 5 (x 7)) (headMul 7 (x 5))))
  | 8 => plus (plus (plus (times c1 (plus (headMul 0 (x 5)) (headMul 5 (x 0)))) (times c1 (plus (headMul 2 (x 7)) (headMul 7 (x 2))))) (times c3 (plus (headMul 3 (x 6)) (headMul 6 (x 3))))) (times c1 (plus (headMul 5 (x 8)) (headMul 8 (x 5))))
  | 9 => plus (plus (plus (plus (plus (plus (times c2 (plus (headMul 0 (x 0)) (headMul 0 (x 0)))) (times c17 (plus (headMul 2 (x 2)) (headMul 2 (x 2))))) (times c5 (plus (headMul 2 (x 6)) (headMul 6 (x 2))))) (times c18 (plus (headMul 3 (x 7)) (headMul 7 (x 3))))) (times c19 (plus (headMul 4 (x 4)) (headMul 4 (x 4))))) (times c20 (plus (headMul 4 (x 6)) (headMul 6 (x 4))))) (times c21 (plus (headMul 6 (x 6)) (headMul 6 (x 6))))
  | 11 => plus (plus (plus (times c22 (plus (headMul 0 (x 4)) (headMul 4 (x 0)))) (times c22 (plus (headMul 1 (x 7)) (headMul 7 (x 1))))) (times c0 (plus (headMul 2 (x 8)) (headMul 8 (x 2))))) (times c23 (plus (headMul 5 (x 7)) (headMul 7 (x 5))))
  | 12 => plus (plus (plus (times c1 (plus (headMul 0 (x 7)) (headMul 7 (x 0)))) (times c1 (plus (headMul 1 (x 6)) (headMul 6 (x 1))))) (times c1 (plus (headMul 3 (x 8)) (headMul 8 (x 3))))) (times c1 (plus (headMul 5 (x 6)) (headMul 6 (x 5))))
  | 13 => plus (times c24 (plus (headMul 0 (x 4)) (headMul 4 (x 0)))) (times c0 (plus (headMul 4 (x 8)) (headMul 8 (x 4))))
  | 14 => plus (plus (plus (times c2 (plus (headMul 1 (x 8)) (headMul 8 (x 1)))) (times c2 (plus (headMul 2 (x 3)) (headMul 3 (x 2))))) (times c3 (plus (headMul 3 (x 6)) (headMul 6 (x 3))))) (times c1 (plus (headMul 5 (x 8)) (headMul 8 (x 5))))
  | 15 => plus (plus (plus (times c25 (plus (headMul 0 (x 4)) (headMul 4 (x 0)))) (times c24 (plus (headMul 0 (x 6)) (headMul 6 (x 0))))) (times c25 (plus (headMul 1 (x 7)) (headMul 7 (x 1))))) (times c26 (plus (headMul 5 (x 7)) (headMul 7 (x 5))))
  | 16 => plus (plus (times c2 (plus (headMul 0 (x 7)) (headMul 7 (x 0)))) (times c2 (plus (headMul 1 (x 6)) (headMul 6 (x 1))))) (times c0 (plus (headMul 7 (x 8)) (headMul 8 (x 7))))
  | 17 => plus (plus (plus (plus (plus (plus (times c27 (plus (headMul 1 (x 5)) (headMul 5 (x 1)))) (times c28 (plus (headMul 2 (x 2)) (headMul 2 (x 2))))) (times c29 (plus (headMul 2 (x 4)) (headMul 4 (x 2))))) (times c30 (plus (headMul 2 (x 6)) (headMul 6 (x 2))))) (times c31 (plus (headMul 4 (x 4)) (headMul 4 (x 4))))) (times c32 (plus (headMul 6 (x 6)) (headMul 6 (x 6))))) (times c1 (plus (headMul 8 (x 8)) (headMul 8 (x 8))))
  | 20 => plus (times c24 (plus (headMul 2 (x 3)) (headMul 3 (x 2)))) (times c24 (plus (headMul 2 (x 7)) (headMul 7 (x 2))))
  | 21 => plus (plus (plus (plus (plus (plus (times c33 (plus (headMul 0 (x 8)) (headMul 8 (x 0)))) (times c34 (plus (headMul 2 (x 2)) (headMul 2 (x 2))))) (times c35 (plus (headMul 2 (x 6)) (headMul 6 (x 2))))) (times c2 (plus (headMul 3 (x 3)) (headMul 3 (x 3))))) (times c36 (plus (headMul 4 (x 4)) (headMul 4 (x 4))))) (times c30 (plus (headMul 4 (x 6)) (headMul 6 (x 4))))) (times c37 (plus (headMul 6 (x 6)) (headMul 6 (x 6))))
  | 22 => plus (times c38 (plus (headMul 3 (x 6)) (headMul 6 (x 3)))) (times c24 (plus (headMul 4 (x 7)) (headMul 7 (x 4))))
  | 25 => plus (plus (plus (plus (plus (plus (times c39 (plus (headMul 1 (x 5)) (headMul 5 (x 1)))) (times c40 (plus (headMul 2 (x 2)) (headMul 2 (x 2))))) (times c41 (plus (headMul 2 (x 4)) (headMul 4 (x 2))))) (times c42 (plus (headMul 4 (x 4)) (headMul 4 (x 4))))) (times c30 (plus (headMul 4 (x 6)) (headMul 6 (x 4))))) (times c43 (plus (headMul 6 (x 6)) (headMul 6 (x 6))))) (times c2 (plus (headMul 7 (x 7)) (headMul 7 (x 7))))
  | _ => inject (.c 0)

def symbolBlock (k : Fin 27) (q : Fin 6 → Four) : Four :=
  match k.val with
  | 0 => plus (times c1 (q 0)) (times c44 (q 4))
  | 2 => times c45 (q 1)
  | 3 => plus (times c1 (q 2)) (times c1 (q 3))
  | 4 => times c46 (q 1)
  | 7 => times c47 (q 2)
  | 8 => times c44 (q 4)
  | 10 => times c1 (q 0)
  | 11 => times c48 (q 2)
  | 12 => times c1 (q 1)
  | 14 => times c44 (q 4)
  | 15 => times c49 (q 2)
  | 16 => plus (times c47 (q 1)) (times c1 (q 5))
  | 18 => times c1 (q 1)
  | 19 => times c1 (q 2)
  | 22 => times c50 (q 4)
  | 23 => times c1 (q 3)
  | 24 => times c1 (q 4)
  | 26 => times c1 (q 5)
  | _ => inject (.c 0)

def backBlock (R : Fin 27 → Four) (t : Fin 2 → Four) (i : Fin 3) (k : Fin 6) : Four :=
  match i.val,k.val with
  | 0,0 => times c47 (R 1)
  | 0,1 => plus (plus (times c47 (R 9)) (times c1 (t 0))) (times c44 (t 1))
  | 0,2 => plus (times c51 (R 2)) (times c52 (R 4))
  | 0,3 => times c47 (R 14)
  | 0,4 => times c53 (R 5)
  | 0,5 => plus (times c47 (R 17)) (times c44 (t 1))
  | 1,0 => plus (times c1 (R 0)) (times c47 (R 8))
  | 1,1 => times c54 (R 4)
  | 1,2 => plus (plus (plus (times c47 (R 7)) (times c47 (R 9))) (times c1 (R 17))) (times c1 (t 0))
  | 1,3 => plus (plus (plus (times c1 (R 3)) (times c1 (R 7))) (times c47 (R 17))) (times c44 (t 1))
  | 1,4 => times c55 (R 8)
  | 1,5 => times c47 (R 26)
  | 2,0 => times c1 (t 0)
  | 2,1 => times c56 (R 11)
  | 2,2 => times c47 (R 16)
  | 2,3 => plus (times c1 (R 12)) (times c1 (R 16))
  | 2,4 => times c1 (t 1)
  | 2,5 => plus (times c56 (R 11)) (times c1 (R 25))
  | _,_ => inject (.c 0)

def lastBlock (B : Fin 3 → Fin 27 → Four) (C : Fin 3 → Fin 6 → Four) (i : Fin 45) : Four :=
  match i.val with
  | 0 => plus (plus (times c1 (B 0 6)) (times c57 (B 0 2))) (times c58 (B 0 4))
  | 1 => plus (plus (times c1 (B 0 10)) (times c59 (B 0 2))) (times c52 (B 0 4))
  | 2 => plus (plus (times c1 (B 0 13)) (times c60 (B 0 11))) (times c61 (B 0 5))
  | 3 => plus (times c1 (B 0 15)) (times c62 (B 0 5))
  | 4 => plus (times c1 (B 0 18)) (times c63 (B 0 4))
  | 5 => plus (plus (plus (times c1 (B 0 19)) (times c47 (B 0 9))) (times c1 (B 0 17))) (times c47 (B 0 7))
  | 6 => plus (times c1 (B 0 20)) (times c64 (B 0 16))
  | 7 => plus (times c1 (B 0 21)) (times c65 (B 0 11))
  | 8 => plus (times c1 (B 0 22)) (times c66 (B 0 8))
  | 9 => plus (plus (plus (times c1 (B 0 23)) (times c47 (B 0 17))) (times c1 (B 0 3))) (times c1 (B 0 7))
  | 10 => plus (plus (times c1 (B 0 24)) (times c67 (B 0 8))) (times c68 (B 0 16))
  | 11 => plus (plus (times c1 (B 1 6)) (times c57 (B 1 2))) (times c58 (B 1 4))
  | 12 => plus (plus (times c1 (B 1 10)) (times c59 (B 1 2))) (times c52 (B 1 4))
  | 13 => plus (plus (times c1 (B 1 13)) (times c61 (B 1 5))) (times c60 (B 1 11))
  | 14 => plus (times c1 (B 1 15)) (times c62 (B 1 5))
  | 15 => plus (times c1 (B 1 18)) (times c63 (B 1 4))
  | 16 => plus (plus (plus (times c1 (B 1 19)) (times c47 (B 1 7))) (times c47 (B 1 9))) (times c1 (B 1 17))
  | 17 => plus (times c1 (B 1 20)) (times c64 (B 1 16))
  | 18 => plus (times c1 (B 1 21)) (times c65 (B 1 11))
  | 19 => plus (times c1 (B 1 22)) (times c66 (B 1 8))
  | 20 => plus (plus (plus (times c1 (B 1 23)) (times c1 (B 1 7))) (times c47 (B 1 17))) (times c1 (B 1 3))
  | 21 => plus (plus (times c1 (B 1 24)) (times c68 (B 1 16))) (times c67 (B 1 8))
  | 22 => plus (plus (times c1 (B 2 6)) (times c57 (B 2 2))) (times c58 (B 2 4))
  | 23 => plus (plus (times c1 (B 2 10)) (times c59 (B 2 2))) (times c52 (B 2 4))
  | 24 => plus (plus (times c1 (B 2 13)) (times c60 (B 2 11))) (times c61 (B 2 5))
  | 25 => plus (times c1 (B 2 15)) (times c62 (B 2 5))
  | 26 => plus (times c1 (B 2 18)) (times c63 (B 2 4))
  | 27 => plus (plus (plus (times c1 (B 2 19)) (times c47 (B 2 9))) (times c47 (B 2 7))) (times c1 (B 2 17))
  | 28 => plus (times c1 (B 2 20)) (times c64 (B 2 16))
  | 29 => plus (times c1 (B 2 21)) (times c65 (B 2 11))
  | 30 => plus (times c1 (B 2 22)) (times c66 (B 2 8))
  | 31 => plus (plus (plus (times c1 (B 2 23)) (times c1 (B 2 3))) (times c1 (B 2 7))) (times c47 (B 2 17))
  | 32 => plus (plus (times c1 (B 2 24)) (times c68 (B 2 16))) (times c67 (B 2 8))
  | 33 => plus (plus (plus (times c1 (C 0 0)) (times c47 (B 0 0))) (times c1 (B 0 8))) (times c47 (B 1 1))
  | 34 => plus (plus (times c1 (C 0 4)) (times c62 (B 0 8))) (times c62 (B 1 5))
  | 35 => plus (plus (plus (plus (plus (plus (plus (times c1 (C 1 0)) (times c47 (B 0 7))) (times c47 (B 0 9))) (times c1 (B 0 17))) (times c47 (C 0 2))) (times c47 (B 2 1))) (times c69 (B 1 2))) (times c5 (B 1 4))
  | 36 => plus (plus (plus (times c1 (C 1 2)) (times c59 (B 2 2))) (times c1 (B 0 16))) (times c52 (B 2 4))
  | 37 => plus (plus (plus (times c1 (C 1 3)) (times c47 (B 0 16))) (times c47 (B 0 12))) (times c47 (B 2 14))
  | 38 => plus (plus (plus (plus (plus (plus (times c1 (C 1 4)) (times c67 (B 0 3))) (times c67 (B 0 7))) (times c67 (B 1 14))) (times c62 (B 0 17))) (times c62 (C 0 3))) (times c62 (B 2 5))
  | 39 => plus (plus (plus (plus (plus (plus (plus (plus (times c1 (C 2 0)) (times c70 (B 0 4))) (times c47 (B 1 9))) (times c1 (B 1 17))) (times c1 (C 0 1))) (times c1 (B 2 0))) (times c47 (C 0 5))) (times c47 (B 0 26))) (times c47 (B 2 8))
  | 40 => plus (plus (times c1 (C 2 1)) (times c63 (B 2 4))) (times c65 (B 1 11))
  | 41 => plus (plus (plus (plus (plus (times c1 (C 2 2)) (times c1 (B 1 16))) (times c47 (C 1 1))) (times c47 (B 0 25))) (times c1 (C 1 5))) (times c47 (B 2 7))
  | 42 => plus (plus (plus (plus (plus (plus (plus (times c1 (C 2 3)) (times c47 (B 1 12))) (times c71 (B 0 11))) (times c47 (B 1 16))) (times c1 (B 0 25))) (times c47 (C 1 5))) (times c1 (B 2 7))) (times c1 (B 2 3))
  | 43 => plus (plus (plus (plus (times c1 (C 2 4)) (times c67 (C 0 5))) (times c67 (B 0 26))) (times c62 (B 1 17))) (times c67 (B 2 8))
  | 44 => plus (plus (plus (times c1 (C 2 5)) (times c47 (B 2 26))) (times c47 (B 1 25))) (times c65 (B 1 11))
  | _ => inject (.c 0)

end
end Ericksen.AppendixJ.Radix
