import AppendixJ.StationaryCurvature

set_option maxHeartbeats 1800000

namespace Ericksen.AppendixJ

/-- The columns of the rescaled bracket C in the cyclic order 12,20,01.
A covector (d,e,f) is a character when it annihilates all three. -/
structure RayCharacter (b : ConstantBracket) (i j k d e f : ℂ) : Prop where
  fst : b.x*d + (b.m+k)*e + (b.r-j)*f = 0
  snd : (b.l-k)*d + b.y*e + (b.q+i)*f = 0
  thd : (b.t+j)*d + (b.p-i)*e + b.z*f = 0

/-- Curvature in the principal basis, including both scale derivatives.
The first numerator is the sectional row 1221. The second is twice
the mixed numerator in row 0120. -/
def raySection (b : ConstantBracket) (_i j k A B C : ℂ) : ℂ :=
  fixedSection b A B C + 4*A*C*j*b.r - 4*A*B*k*b.m

def rayMixed (b : ConstantBracket) (i j _k A B C : ℂ) : ℂ :=
  2*fixedMixed b A B C + i*(A*b.x-B*b.y+C*b.z) + 2*A*j*b.l

structure RayFlat (b : ConstantBracket) (i j k A B C : ℂ) : Prop where
  n0 : raySection b i j k A B C = 0
  n1 : raySection (turnBracket b) j k i B C A = 0
  n2 : raySection (turnBracket (turnBracket b)) k i j C A B = 0
  f0 : rayMixed b i j k A B C = 0
  f1 : rayMixed (turnBracket b) j k i B C A = 0
  f2 : rayMixed (turnBracket (turnBracket b)) k i j C A B = 0

structure RaySystem (b : ConstantBracket) (i j k A B C : ℂ) : Prop where
  nz : i ≠ 0 ∨ j ≠ 0 ∨ k ≠ 0
  rate : RayCharacter b i j k i j k
  trace : RayCharacter b i j k (b.p-b.q-2*i) (b.r-b.t-2*j) (b.l-b.m-2*k)
  p0 : RayCharacter b i j k (b.q-b.p) (-b.t) b.l
  p1 : RayCharacter b i j k b.p (b.t-b.r) (-b.m)
  p2 : RayCharacter b i j k (-b.q) b.r (b.m-b.l)
  fst : RayFlat b i j k 1 1 1
  snd : RayFlat b i j k A B C

variable {b : ConstantBracket} {i j k d e f A B C : ℂ}

theorem RayCharacter.turn (h : RayCharacter b i j k d e f) :
    RayCharacter (turnBracket b) j k i e f d := by
  constructor <;> simp only [turnBracket]
  · linear_combination h.snd
  · linear_combination h.thd
  · linear_combination h.fst

theorem RayFlat.turn (h : RayFlat b i j k A B C) :
    RayFlat (turnBracket b) j k i B C A :=
  ⟨h.n1,h.n2,h.n0,h.f1,h.f2,h.f0⟩

theorem RaySystem.turn (h : RaySystem b i j k A B C) :
    RaySystem (turnBracket b) j k i B C A := by
  refine ⟨?_,h.rate.turn,h.trace.turn,h.p1.turn,h.p2.turn,h.p0.turn,h.fst.turn,h.snd.turn⟩
  exact h.nz.elim (fun a => .inr (.inr a)) (fun p => p.elim .inl (fun a => .inr (.inl a)))

/-- The target includes a zero-bracket alternative. The selected
derivative readings will exclude it for a nonvertex jet. -/
def RayShape (b : ConstantBracket) (i j k : ℂ) : Prop :=
  (b = ⟨0,0,0,0,0,0,0,0,0⟩) ∨
  (i = 0 ∧ b = ⟨0,0,0,0,0,j,0,0,-k⟩) ∨
  (j = 0 ∧ b = ⟨0,0,0,0,-i,0,0,k,0⟩) ∨
  (k = 0 ∧ b = ⟨0,0,0,i,0,0,-j,0,0⟩)

theorem RayShape.back (h : RayShape (turnBracket b) j k i) : RayShape b i j k := by
  rcases h with h|⟨y,h⟩|⟨z,h⟩|⟨x,h⟩
  · exact .inl (congrArg (fun v => turnBracket (turnBracket v)) h)
  · exact .inr (.inr (.inl ⟨y,congrArg (fun v => turnBracket (turnBracket v)) h⟩))
  · exact .inr (.inr (.inr ⟨z,congrArg (fun v => turnBracket (turnBracket v)) h⟩))
  · exact .inr (.inl ⟨x,congrArg (fun v => turnBracket (turnBracket v)) h⟩)

end Ericksen.AppendixJ
