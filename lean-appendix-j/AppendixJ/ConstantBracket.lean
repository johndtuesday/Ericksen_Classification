import AppendixJ.HeisenbergFlat

namespace Ericksen.AppendixJ

/-- Columns of the bracket matrix in cyclic pair order 12, 20, 01 are
(x,m,r), (l,y,q), (t,p,z). The three adjoint traces are p-q, r-t, l-m. -/
structure ConstantBracket where
  x : ℂ
  y : ℂ
  z : ℂ
  p : ℂ
  q : ℂ
  r : ℂ
  t : ℂ
  l : ℂ
  m : ℂ

/-- Repack the original ordered slots without changing their signs in the state. -/
def readConstant (v : Fin 17 → ℂ) : ConstantBracket :=
  ⟨v 6,-v 4,v 2,v 1,-v 5,v 8,v 0,-v 3,v 7⟩

def turnBracket (b : ConstantBracket) : ConstantBracket :=
  ⟨b.y,b.z,b.x,b.r,b.t,b.l,b.m,b.p,b.q⟩

/-- The three Jacobi entries and the two pressure characters on each of
the three commutators, in the pair order 01, 02, 12. -/
structure ConstantClosure (b : ConstantBracket) : Prop where
  j0 : -b.l*b.r + b.m*b.t - b.p*b.x + b.q*b.x = 0
  j1 : -b.l*b.p + b.m*b.q - b.r*b.y + b.t*b.y = 0
  j2 : -b.l*b.z + b.m*b.z - b.p*b.r + b.q*b.t = 0
  a0 : b.l*b.z - 2*b.p*b.t + b.q*b.t = 0
  a1 : -b.m*b.z - b.p*b.r + 2*b.p*b.t = 0
  b0 : b.l*b.p - 2*b.l*b.q + b.t*b.y = 0
  b1 : -b.l*b.p + b.m*b.q + b.r*b.y - b.t*b.y = 0
  c0 : b.l*b.r - b.m*b.t - b.p*b.x + b.q*b.x = 0
  c1 : -2*b.m*b.r + b.m*b.t + b.p*b.x = 0

/-- A cyclic presentation of the consequences of Jacobi and force closure. -/
structure CyclicClosure (b : ConstantBracket) : Prop where
  pr : b.p*b.r = b.q*b.t
  rl : b.r*b.l = b.t*b.m
  lp : b.l*b.p = b.m*b.q
  xp : b.x*b.p = 2*b.r*b.m-b.r*b.l
  xq : b.x*b.q = 2*b.r*b.m-b.r*b.l
  yr : b.y*b.r = 2*b.l*b.q-b.l*b.p
  yt : b.y*b.t = 2*b.l*b.q-b.l*b.p
  zl : b.z*b.l = 2*b.p*b.t-b.p*b.r
  zm : b.z*b.m = 2*b.p*b.t-b.p*b.r

theorem closure_cyclic {b : ConstantBracket} (h : ConstantClosure b) : CyclicClosure b := by
  have pr : b.p*b.r = b.q*b.t := by linear_combination -(h.j2+h.a0+h.a1)/2
  have rl : b.r*b.l = b.t*b.m := by linear_combination (h.c0-h.j0)/2
  have lp : b.l*b.p = b.m*b.q := by linear_combination -(h.j1+h.b1)/2
  refine ⟨pr,rl,lp,?_,?_,?_,?_,?_,?_⟩
  · linear_combination h.c1+rl
  · linear_combination h.c1+h.c0
  · linear_combination h.b0+(h.b1-h.j1)/2
  · linear_combination h.b0
  · linear_combination h.a0+pr
  · linear_combination -h.a1

theorem closure_turn {b : ConstantBracket} (h : CyclicClosure b) :
    CyclicClosure (turnBracket b) :=
  ⟨h.rl,h.lp,h.pr,h.yr,h.yt,h.zl,h.zm,h.xp,h.xq⟩

/-- Numerators of a sectional and a mixed Koszul curvature in diagonal
weights A,B,C. Cyclic rotation supplies the other two pairs. -/
def fixedSection (b : ConstantBracket) (A B C : ℂ) : ℂ :=
  4*B*C*b.p*b.q - 4*A*B*b.m^2 - 4*A*C*b.r^2 - 3*(A*b.x)^2 +
    2*A*b.x*(B*b.y+C*b.z) + (B*b.y-C*b.z)^2

def fixedMixed (b : ConstantBracket) (A B C : ℂ) : ℂ :=
  A*(b.t*(b.l+b.m)-b.p*b.x) + B*b.p*b.y + C*b.q*b.z

structure FixedFlat (b : ConstantBracket) (A B C : ℂ) : Prop where
  n0 : fixedSection b A B C = 0
  n1 : fixedSection (turnBracket b) B C A = 0
  n2 : fixedSection (turnBracket (turnBracket b)) C A B = 0
  f0 : fixedMixed b A B C = 0
  f1 : fixedMixed (turnBracket b) B C A = 0
  f2 : fixedMixed (turnBracket (turnBracket b)) C A B = 0

theorem flat_turn {b : ConstantBracket} {A B C : ℂ} (h : FixedFlat b A B C) :
    FixedFlat (turnBracket b) B C A :=
  ⟨h.n1,h.n2,h.n0,h.f1,h.f2,h.f0⟩

/-- The weights of the second ruler may occur in any labeling. -/
structure SimpleRuler (A B C : ℂ) : Prop where
  a : A ≠ 0
  b : B ≠ 0
  c : C ≠ 0
  ab : A ≠ B
  bc : B ≠ C
  ca : C ≠ A

theorem simple_turn {A B C : ℂ} (h : SimpleRuler A B C) : SimpleRuler B C A :=
  ⟨h.b,h.c,h.a,h.bc,h.ca,h.ab⟩

end Ericksen.AppendixJ
