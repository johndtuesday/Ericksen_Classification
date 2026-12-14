import AppendixJ.FlashScalars

namespace Ericksen.AppendixJ.Collision
open MvPolynomial Jet Section Radix
noncomputable section
set_option maxHeartbeats 40000000
set_option maxRecDepth 32000
set_option synthInstance.maxHeartbeats 260000
variable {s u : ℝ} {a : ℂ}

def part (b : Fin 9 → Expr) (k : Fin 27) : Expr :=
  match k.val with
  | 0 => (.add (.add (.add (.add (.scale w0 (.mul (b 0) (b 1))) (.scale w1 (.mul (b 0) (b 5)))) (.scale w2 (.mul (b 1) (b 8)))) (.scale w3 (.mul (b 3) (b 6)))) (.scale w1 (.mul (b 5) (b 8))))
  | 1 => (.add (.add (.add (.add (.add (.add (.scale w1 (.mul (b 1) (b 1))) (.scale w4 (.mul (b 2) (b 2)))) (.scale w5 (.mul (b 2) (b 4)))) (.scale w6 (.mul (b 3) (b 7)))) (.scale w7 (.mul (b 4) (b 4)))) (.scale w8 (.mul (b 4) (b 6)))) (.scale w9 (.mul (b 6) (b 6))))
  | 2 => (.add (.add (.add (.scale w10 (.mul (b 0) (b 3))) (.scale w10 (.mul (b 1) (b 6)))) (.scale w0 (.mul (b 2) (b 5)))) (.scale w10 (.mul (b 3) (b 8))))
  | 3 => (.add (.add (.scale w1 (.mul (b 0) (b 4))) (.scale w1 (.mul (b 1) (b 3)))) (.scale w0 (.mul (b 3) (b 5))))
  | 4 => (.add (.add (.add (.scale w11 (.mul (b 0) (b 3))) (.scale w0 (.mul (b 1) (b 4)))) (.scale w11 (.mul (b 1) (b 6)))) (.scale w11 (.mul (b 3) (b 8))))
  | 5 => (.add (.add (.add (.add (.add (.add (.scale w12 (.mul (b 0) (b 8))) (.scale w13 (.mul (b 2) (b 2)))) (.scale w5 (.mul (b 2) (b 4)))) (.scale w14 (.mul (b 2) (b 6)))) (.scale w15 (.mul (b 4) (b 4)))) (.scale w1 (.mul (b 5) (b 5)))) (.scale w16 (.mul (b 6) (b 6))))
  | 6 => (.add (.scale w0 (.mul (b 1) (b 6))) (.scale w0 (.mul (b 5) (b 6))))
  | 7 => (.add (.add (.add (.scale w2 (.mul (b 0) (b 4))) (.scale w2 (.mul (b 1) (b 3)))) (.scale w1 (.mul (b 4) (b 8)))) (.scale w1 (.mul (b 5) (b 7))))
  | 8 => (.add (.add (.add (.scale w1 (.mul (b 0) (b 5))) (.scale w1 (.mul (b 2) (b 7)))) (.scale w3 (.mul (b 3) (b 6)))) (.scale w1 (.mul (b 5) (b 8))))
  | 9 => (.add (.add (.add (.add (.add (.add (.scale w2 (.mul (b 0) (b 0))) (.scale w17 (.mul (b 2) (b 2)))) (.scale w5 (.mul (b 2) (b 6)))) (.scale w18 (.mul (b 3) (b 7)))) (.scale w19 (.mul (b 4) (b 4)))) (.scale w20 (.mul (b 4) (b 6)))) (.scale w21 (.mul (b 6) (b 6))))
  | 11 => (.add (.add (.add (.scale w22 (.mul (b 0) (b 4))) (.scale w22 (.mul (b 1) (b 7)))) (.scale w0 (.mul (b 2) (b 8)))) (.scale w23 (.mul (b 5) (b 7))))
  | 12 => (.add (.add (.add (.scale w1 (.mul (b 0) (b 7))) (.scale w1 (.mul (b 1) (b 6)))) (.scale w1 (.mul (b 3) (b 8)))) (.scale w1 (.mul (b 5) (b 6))))
  | 13 => (.add (.scale w24 (.mul (b 0) (b 4))) (.scale w0 (.mul (b 4) (b 8))))
  | 14 => (.add (.add (.add (.scale w2 (.mul (b 1) (b 8))) (.scale w2 (.mul (b 2) (b 3)))) (.scale w3 (.mul (b 3) (b 6)))) (.scale w1 (.mul (b 5) (b 8))))
  | 15 => (.add (.add (.add (.scale w25 (.mul (b 0) (b 4))) (.scale w24 (.mul (b 0) (b 6)))) (.scale w25 (.mul (b 1) (b 7)))) (.scale w26 (.mul (b 5) (b 7))))
  | 16 => (.add (.add (.scale w2 (.mul (b 0) (b 7))) (.scale w2 (.mul (b 1) (b 6)))) (.scale w0 (.mul (b 7) (b 8))))
  | 17 => (.add (.add (.add (.add (.add (.add (.scale w27 (.mul (b 1) (b 5))) (.scale w28 (.mul (b 2) (b 2)))) (.scale w29 (.mul (b 2) (b 4)))) (.scale w30 (.mul (b 2) (b 6)))) (.scale w31 (.mul (b 4) (b 4)))) (.scale w32 (.mul (b 6) (b 6)))) (.scale w1 (.mul (b 8) (b 8))))
  | 20 => (.add (.scale w24 (.mul (b 2) (b 3))) (.scale w24 (.mul (b 2) (b 7))))
  | 21 => (.add (.add (.add (.add (.add (.add (.scale w33 (.mul (b 0) (b 8))) (.scale w34 (.mul (b 2) (b 2)))) (.scale w35 (.mul (b 2) (b 6)))) (.scale w2 (.mul (b 3) (b 3)))) (.scale w36 (.mul (b 4) (b 4)))) (.scale w30 (.mul (b 4) (b 6)))) (.scale w37 (.mul (b 6) (b 6))))
  | 22 => (.add (.scale w38 (.mul (b 3) (b 6))) (.scale w24 (.mul (b 4) (b 7))))
  | 25 => (.add (.add (.add (.add (.add (.add (.scale w39 (.mul (b 1) (b 5))) (.scale w40 (.mul (b 2) (b 2)))) (.scale w41 (.mul (b 2) (b 4)))) (.scale w42 (.mul (b 4) (b 4)))) (.scale w30 (.mul (b 4) (b 6)))) (.scale w43 (.mul (b 6) (b 6)))) (.scale w2 (.mul (b 7) (b 7))))
  | _ => .zero

def pair (b v : Fin 9 → Expr) (k : Fin 27) : Expr :=
  match k.val with
  | 0 => (.add (.add (.add (.add (.scale w0 (.add (.mul (b 0) (v 1)) (.mul (b 1) (v 0)))) (.scale w1 (.add (.mul (b 0) (v 5)) (.mul (b 5) (v 0))))) (.scale w2 (.add (.mul (b 1) (v 8)) (.mul (b 8) (v 1))))) (.scale w3 (.add (.mul (b 3) (v 6)) (.mul (b 6) (v 3))))) (.scale w1 (.add (.mul (b 5) (v 8)) (.mul (b 8) (v 5)))))
  | 1 => (.add (.add (.add (.add (.add (.add (.scale w1 (.add (.mul (b 1) (v 1)) (.mul (b 1) (v 1)))) (.scale w4 (.add (.mul (b 2) (v 2)) (.mul (b 2) (v 2))))) (.scale w5 (.add (.mul (b 2) (v 4)) (.mul (b 4) (v 2))))) (.scale w6 (.add (.mul (b 3) (v 7)) (.mul (b 7) (v 3))))) (.scale w7 (.add (.mul (b 4) (v 4)) (.mul (b 4) (v 4))))) (.scale w8 (.add (.mul (b 4) (v 6)) (.mul (b 6) (v 4))))) (.scale w9 (.add (.mul (b 6) (v 6)) (.mul (b 6) (v 6)))))
  | 2 => (.add (.add (.add (.scale w10 (.add (.mul (b 0) (v 3)) (.mul (b 3) (v 0)))) (.scale w10 (.add (.mul (b 1) (v 6)) (.mul (b 6) (v 1))))) (.scale w0 (.add (.mul (b 2) (v 5)) (.mul (b 5) (v 2))))) (.scale w10 (.add (.mul (b 3) (v 8)) (.mul (b 8) (v 3)))))
  | 3 => (.add (.add (.scale w1 (.add (.mul (b 0) (v 4)) (.mul (b 4) (v 0)))) (.scale w1 (.add (.mul (b 1) (v 3)) (.mul (b 3) (v 1))))) (.scale w0 (.add (.mul (b 3) (v 5)) (.mul (b 5) (v 3)))))
  | 4 => (.add (.add (.add (.scale w11 (.add (.mul (b 0) (v 3)) (.mul (b 3) (v 0)))) (.scale w0 (.add (.mul (b 1) (v 4)) (.mul (b 4) (v 1))))) (.scale w11 (.add (.mul (b 1) (v 6)) (.mul (b 6) (v 1))))) (.scale w11 (.add (.mul (b 3) (v 8)) (.mul (b 8) (v 3)))))
  | 5 => (.add (.add (.add (.add (.add (.add (.scale w12 (.add (.mul (b 0) (v 8)) (.mul (b 8) (v 0)))) (.scale w13 (.add (.mul (b 2) (v 2)) (.mul (b 2) (v 2))))) (.scale w5 (.add (.mul (b 2) (v 4)) (.mul (b 4) (v 2))))) (.scale w14 (.add (.mul (b 2) (v 6)) (.mul (b 6) (v 2))))) (.scale w15 (.add (.mul (b 4) (v 4)) (.mul (b 4) (v 4))))) (.scale w1 (.add (.mul (b 5) (v 5)) (.mul (b 5) (v 5))))) (.scale w16 (.add (.mul (b 6) (v 6)) (.mul (b 6) (v 6)))))
  | 6 => (.add (.scale w0 (.add (.mul (b 1) (v 6)) (.mul (b 6) (v 1)))) (.scale w0 (.add (.mul (b 5) (v 6)) (.mul (b 6) (v 5)))))
  | 7 => (.add (.add (.add (.scale w2 (.add (.mul (b 0) (v 4)) (.mul (b 4) (v 0)))) (.scale w2 (.add (.mul (b 1) (v 3)) (.mul (b 3) (v 1))))) (.scale w1 (.add (.mul (b 4) (v 8)) (.mul (b 8) (v 4))))) (.scale w1 (.add (.mul (b 5) (v 7)) (.mul (b 7) (v 5)))))
  | 8 => (.add (.add (.add (.scale w1 (.add (.mul (b 0) (v 5)) (.mul (b 5) (v 0)))) (.scale w1 (.add (.mul (b 2) (v 7)) (.mul (b 7) (v 2))))) (.scale w3 (.add (.mul (b 3) (v 6)) (.mul (b 6) (v 3))))) (.scale w1 (.add (.mul (b 5) (v 8)) (.mul (b 8) (v 5)))))
  | 9 => (.add (.add (.add (.add (.add (.add (.scale w2 (.add (.mul (b 0) (v 0)) (.mul (b 0) (v 0)))) (.scale w17 (.add (.mul (b 2) (v 2)) (.mul (b 2) (v 2))))) (.scale w5 (.add (.mul (b 2) (v 6)) (.mul (b 6) (v 2))))) (.scale w18 (.add (.mul (b 3) (v 7)) (.mul (b 7) (v 3))))) (.scale w19 (.add (.mul (b 4) (v 4)) (.mul (b 4) (v 4))))) (.scale w20 (.add (.mul (b 4) (v 6)) (.mul (b 6) (v 4))))) (.scale w21 (.add (.mul (b 6) (v 6)) (.mul (b 6) (v 6)))))
  | 11 => (.add (.add (.add (.scale w22 (.add (.mul (b 0) (v 4)) (.mul (b 4) (v 0)))) (.scale w22 (.add (.mul (b 1) (v 7)) (.mul (b 7) (v 1))))) (.scale w0 (.add (.mul (b 2) (v 8)) (.mul (b 8) (v 2))))) (.scale w23 (.add (.mul (b 5) (v 7)) (.mul (b 7) (v 5)))))
  | 12 => (.add (.add (.add (.scale w1 (.add (.mul (b 0) (v 7)) (.mul (b 7) (v 0)))) (.scale w1 (.add (.mul (b 1) (v 6)) (.mul (b 6) (v 1))))) (.scale w1 (.add (.mul (b 3) (v 8)) (.mul (b 8) (v 3))))) (.scale w1 (.add (.mul (b 5) (v 6)) (.mul (b 6) (v 5)))))
  | 13 => (.add (.scale w24 (.add (.mul (b 0) (v 4)) (.mul (b 4) (v 0)))) (.scale w0 (.add (.mul (b 4) (v 8)) (.mul (b 8) (v 4)))))
  | 14 => (.add (.add (.add (.scale w2 (.add (.mul (b 1) (v 8)) (.mul (b 8) (v 1)))) (.scale w2 (.add (.mul (b 2) (v 3)) (.mul (b 3) (v 2))))) (.scale w3 (.add (.mul (b 3) (v 6)) (.mul (b 6) (v 3))))) (.scale w1 (.add (.mul (b 5) (v 8)) (.mul (b 8) (v 5)))))
  | 15 => (.add (.add (.add (.scale w25 (.add (.mul (b 0) (v 4)) (.mul (b 4) (v 0)))) (.scale w24 (.add (.mul (b 0) (v 6)) (.mul (b 6) (v 0))))) (.scale w25 (.add (.mul (b 1) (v 7)) (.mul (b 7) (v 1))))) (.scale w26 (.add (.mul (b 5) (v 7)) (.mul (b 7) (v 5)))))
  | 16 => (.add (.add (.scale w2 (.add (.mul (b 0) (v 7)) (.mul (b 7) (v 0)))) (.scale w2 (.add (.mul (b 1) (v 6)) (.mul (b 6) (v 1))))) (.scale w0 (.add (.mul (b 7) (v 8)) (.mul (b 8) (v 7)))))
  | 17 => (.add (.add (.add (.add (.add (.add (.scale w27 (.add (.mul (b 1) (v 5)) (.mul (b 5) (v 1)))) (.scale w28 (.add (.mul (b 2) (v 2)) (.mul (b 2) (v 2))))) (.scale w29 (.add (.mul (b 2) (v 4)) (.mul (b 4) (v 2))))) (.scale w30 (.add (.mul (b 2) (v 6)) (.mul (b 6) (v 2))))) (.scale w31 (.add (.mul (b 4) (v 4)) (.mul (b 4) (v 4))))) (.scale w32 (.add (.mul (b 6) (v 6)) (.mul (b 6) (v 6))))) (.scale w1 (.add (.mul (b 8) (v 8)) (.mul (b 8) (v 8)))))
  | 20 => (.add (.scale w24 (.add (.mul (b 2) (v 3)) (.mul (b 3) (v 2)))) (.scale w24 (.add (.mul (b 2) (v 7)) (.mul (b 7) (v 2)))))
  | 21 => (.add (.add (.add (.add (.add (.add (.scale w33 (.add (.mul (b 0) (v 8)) (.mul (b 8) (v 0)))) (.scale w34 (.add (.mul (b 2) (v 2)) (.mul (b 2) (v 2))))) (.scale w35 (.add (.mul (b 2) (v 6)) (.mul (b 6) (v 2))))) (.scale w2 (.add (.mul (b 3) (v 3)) (.mul (b 3) (v 3))))) (.scale w36 (.add (.mul (b 4) (v 4)) (.mul (b 4) (v 4))))) (.scale w30 (.add (.mul (b 4) (v 6)) (.mul (b 6) (v 4))))) (.scale w37 (.add (.mul (b 6) (v 6)) (.mul (b 6) (v 6)))))
  | 22 => (.add (.scale w38 (.add (.mul (b 3) (v 6)) (.mul (b 6) (v 3)))) (.scale w24 (.add (.mul (b 4) (v 7)) (.mul (b 7) (v 4)))))
  | 25 => (.add (.add (.add (.add (.add (.add (.scale w39 (.add (.mul (b 1) (v 5)) (.mul (b 5) (v 1)))) (.scale w40 (.add (.mul (b 2) (v 2)) (.mul (b 2) (v 2))))) (.scale w41 (.add (.mul (b 2) (v 4)) (.mul (b 4) (v 2))))) (.scale w42 (.add (.mul (b 4) (v 4)) (.mul (b 4) (v 4))))) (.scale w30 (.add (.mul (b 4) (v 6)) (.mul (b 6) (v 4))))) (.scale w43 (.add (.mul (b 6) (v 6)) (.mul (b 6) (v 6))))) (.scale w2 (.add (.mul (b 7) (v 7)) (.mul (b 7) (v 7)))))
  | _ => .zero

def symb (k : Fin 27) (q : Fin 6 → Expr) : Expr :=
  match k.val with
  | 0 => (.add (.scale w1 (q 0)) (.scale w44 (q 4)))
  | 2 => (.scale w45 (q 1))
  | 3 => (.add (.scale w1 (q 2)) (.scale w1 (q 3)))
  | 4 => (.scale w46 (q 1))
  | 7 => (.scale w47 (q 2))
  | 8 => (.scale w44 (q 4))
  | 10 => (.scale w1 (q 0))
  | 11 => (.scale w48 (q 2))
  | 12 => (.scale w1 (q 1))
  | 14 => (.scale w44 (q 4))
  | 15 => (.scale w49 (q 2))
  | 16 => (.add (.scale w47 (q 1)) (.scale w1 (q 5)))
  | 18 => (.scale w1 (q 1))
  | 19 => (.scale w1 (q 2))
  | 22 => (.scale w50 (q 4))
  | 23 => (.scale w1 (q 3))
  | 24 => (.scale w1 (q 4))
  | 26 => (.scale w1 (q 5))
  | _ => .zero

def recover (R : Fin 27 → Expr) (t : Fin 2 → Expr) (j : Fin 3) (k : Fin 6) : Expr :=
  match j.val,k.val with
  | 0,0 => (.scale w47 (R 1))
  | 0,1 => (.add (.add (.scale w47 (R 9)) (.scale w1 (t 0))) (.scale w44 (t 1)))
  | 0,2 => (.add (.scale w51 (R 2)) (.scale w52 (R 4)))
  | 0,3 => (.scale w47 (R 14))
  | 0,4 => (.scale w53 (R 5))
  | 0,5 => (.add (.scale w47 (R 17)) (.scale w44 (t 1)))
  | 1,0 => (.add (.scale w1 (R 0)) (.scale w47 (R 8)))
  | 1,1 => (.scale w54 (R 4))
  | 1,2 => (.add (.add (.add (.scale w47 (R 7)) (.scale w47 (R 9))) (.scale w1 (R 17))) (.scale w1 (t 0)))
  | 1,3 => (.add (.add (.add (.scale w1 (R 3)) (.scale w1 (R 7))) (.scale w47 (R 17))) (.scale w44 (t 1)))
  | 1,4 => (.scale w55 (R 8))
  | 1,5 => (.scale w47 (R 26))
  | 2,0 => (t 0)
  | 2,1 => (.scale w56 (R 11))
  | 2,2 => (.scale w47 (R 16))
  | 2,3 => (.add (.scale w1 (R 12)) (.scale w1 (R 16)))
  | 2,4 => (t 1)
  | 2,5 => (.add (.scale w56 (R 11)) (.scale w1 (R 25)))
  | _,_ => .zero

def endField (B : Fin 3 → Fin 27 → Expr) (C : Fin 3 → Fin 6 → Expr) (j : Fin 3) (k : Fin 2) : Expr :=
  match j.val,k.val with
  | 0,0 => (.add (.add (.add (.add (.add (B 0 7) (B 0 9)) (.scale w47 (B 0 17))) (C 0 2)) (.scale w57 (B 1 2))) (.scale w52 (B 1 4)))
  | 0,1 => (.add (.add (.add (.add (.scale w58 (B 0 3)) (.scale w58 (B 0 7))) (.scale w58 (B 1 14))) (.scale w59 (B 0 17))) (.scale w59 (C 0 3)))
  | 1,0 => (.add (.add (.add (.add (.add (.scale w60 (B 0 4)) (B 1 9)) (.scale w47 (B 1 17))) (.scale w47 (C 0 1))) (C 0 5)) (B 0 26))
  | 1,1 => (.add (.add (.scale w58 (B 0 26)) (.scale w59 (B 1 17))) (.scale w58 (C 0 5)))
  | 2,0 => (.add (.add (.add (.add (.scale w47 (B 2 17)) (.scale w47 (C 1 1))) (.scale w47 (B 0 25))) (C 1 5)) (B 2 9))
  | 2,1 => (.add (.add (.add (.scale w59 (B 0 25)) (.scale w61 (B 0 11))) (.scale w58 (C 1 5))) (.scale w59 (B 2 17)))
  | _,_ => .zero

def compat (B : Fin 3 → Fin 27 → Expr) (C : Fin 3 → Fin 6 → Expr) (i : Fin 45) : Expr :=
  match i.val with
  | 0 => (.add (.add (B 0 6) (.scale w62 (B 0 2))) (.scale w63 (B 0 4)))
  | 1 => (.add (.add (B 0 10) (.scale w57 (B 0 2))) (.scale w52 (B 0 4)))
  | 2 => (.add (.add (B 0 13) (.scale w64 (B 0 11))) (.scale w65 (B 0 5)))
  | 3 => (.add (B 0 15) (.scale w58 (B 0 5)))
  | 4 => (.add (B 0 18) (.scale w60 (B 0 4)))
  | 5 => (.add (.add (.add (B 0 19) (.scale w47 (B 0 9))) (B 0 17)) (.scale w47 (B 0 7)))
  | 6 => (.add (B 0 20) (.scale w66 (B 0 16)))
  | 7 => (.add (B 0 21) (.scale w67 (B 0 11)))
  | 8 => (.add (B 0 22) (.scale w68 (B 0 8)))
  | 9 => (.add (.add (.add (B 0 23) (.scale w47 (B 0 17))) (B 0 3)) (B 0 7))
  | 10 => (.add (.add (B 0 24) (.scale w59 (B 0 8))) (.scale w69 (B 0 16)))
  | 11 => (.add (.add (B 1 6) (.scale w62 (B 1 2))) (.scale w63 (B 1 4)))
  | 12 => (.add (.add (B 1 10) (.scale w57 (B 1 2))) (.scale w52 (B 1 4)))
  | 13 => (.add (.add (B 1 13) (.scale w65 (B 1 5))) (.scale w64 (B 1 11)))
  | 14 => (.add (B 1 15) (.scale w58 (B 1 5)))
  | 15 => (.add (B 1 18) (.scale w60 (B 1 4)))
  | 16 => (.add (.add (.add (B 1 19) (.scale w47 (B 1 7))) (.scale w47 (B 1 9))) (B 1 17))
  | 17 => (.add (B 1 20) (.scale w66 (B 1 16)))
  | 18 => (.add (B 1 21) (.scale w67 (B 1 11)))
  | 19 => (.add (B 1 22) (.scale w68 (B 1 8)))
  | 20 => (.add (.add (.add (B 1 23) (B 1 7)) (.scale w47 (B 1 17))) (B 1 3))
  | 21 => (.add (.add (B 1 24) (.scale w69 (B 1 16))) (.scale w59 (B 1 8)))
  | 22 => (.add (.add (B 2 6) (.scale w62 (B 2 2))) (.scale w63 (B 2 4)))
  | 23 => (.add (.add (B 2 10) (.scale w57 (B 2 2))) (.scale w52 (B 2 4)))
  | 24 => (.add (.add (B 2 13) (.scale w64 (B 2 11))) (.scale w65 (B 2 5)))
  | 25 => (.add (B 2 15) (.scale w58 (B 2 5)))
  | 26 => (.add (B 2 18) (.scale w60 (B 2 4)))
  | 27 => (.add (.add (.add (B 2 19) (.scale w47 (B 2 9))) (.scale w47 (B 2 7))) (B 2 17))
  | 28 => (.add (B 2 20) (.scale w66 (B 2 16)))
  | 29 => (.add (B 2 21) (.scale w67 (B 2 11)))
  | 30 => (.add (B 2 22) (.scale w68 (B 2 8)))
  | 31 => (.add (.add (.add (B 2 23) (B 2 3)) (B 2 7)) (.scale w47 (B 2 17)))
  | 32 => (.add (.add (B 2 24) (.scale w69 (B 2 16))) (.scale w59 (B 2 8)))
  | 33 => (.add (.add (.add (C 0 0) (.scale w47 (B 0 0))) (B 0 8)) (.scale w47 (B 1 1)))
  | 34 => (.add (.add (C 0 4) (.scale w58 (B 0 8))) (.scale w58 (B 1 5)))
  | 35 => (.add (.add (.add (.add (.add (.add (.add (C 1 0) (.scale w47 (B 0 7))) (.scale w47 (B 0 9))) (B 0 17)) (.scale w47 (C 0 2))) (.scale w47 (B 2 1))) (.scale w70 (B 1 2))) (.scale w5 (B 1 4)))
  | 36 => (.add (.add (.add (C 1 2) (.scale w57 (B 2 2))) (B 0 16)) (.scale w52 (B 2 4)))
  | 37 => (.add (.add (.add (C 1 3) (.scale w47 (B 0 16))) (.scale w47 (B 0 12))) (.scale w47 (B 2 14)))
  | 38 => (.add (.add (.add (.add (.add (.add (C 1 4) (.scale w59 (B 0 3))) (.scale w59 (B 0 7))) (.scale w59 (B 1 14))) (.scale w58 (B 0 17))) (.scale w58 (C 0 3))) (.scale w58 (B 2 5)))
  | 39 => (.add (.add (.add (.add (.add (.add (.add (.add (C 2 0) (.scale w71 (B 0 4))) (.scale w47 (B 1 9))) (B 1 17)) (C 0 1)) (B 2 0)) (.scale w47 (C 0 5))) (.scale w47 (B 0 26))) (.scale w47 (B 2 8)))
  | 40 => (.add (.add (C 2 1) (.scale w60 (B 2 4))) (.scale w67 (B 1 11)))
  | 41 => (.add (.add (.add (.add (.add (C 2 2) (B 1 16)) (.scale w47 (C 1 1))) (.scale w47 (B 0 25))) (C 1 5)) (.scale w47 (B 2 7)))
  | 42 => (.add (.add (.add (.add (.add (.add (.add (C 2 3) (.scale w47 (B 1 12))) (.scale w72 (B 0 11))) (.scale w47 (B 1 16))) (B 0 25)) (.scale w47 (C 1 5))) (B 2 7)) (B 2 3))
  | 43 => (.add (.add (.add (.add (C 2 4) (.scale w59 (C 0 5))) (.scale w59 (B 0 26))) (.scale w58 (B 1 17))) (.scale w59 (B 2 8)))
  | 44 => (.add (.add (.add (C 2 5) (.scale w47 (B 2 26))) (.scale w47 (B 1 25))) (.scale w67 (B 1 11)))
  | _ => .zero

end
end Ericksen.AppendixJ.Collision
