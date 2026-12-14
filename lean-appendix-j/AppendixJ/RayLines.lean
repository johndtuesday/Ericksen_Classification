import AppendixJ.RayEquations

set_option maxHeartbeats 1000000
namespace Ericksen.AppendixJ

/-- If the derived algebra lies in the line (a,b,c), its cyclic columns
are d, e, f times that vector. Restore the scale term to obtain B. -/
def lineRay (a b c d e f i j k : ℂ) : ConstantBracket :=
  ⟨a*d,b*e,c*f,b*f+i,c*e-i,c*d+j,a*f-j,a*e+k,b*d-k⟩

structure LineRows (a b c d e f i j k A B C : ℂ) : Prop where
  nz : i ≠ 0 ∨ j ≠ 0 ∨ k ≠ 0
  rate : i*a+j*b+k*c = 0
  r0 : a*(2*(b*f-c*e)+3*i) = 0
  r1 : b*(2*(c*d-a*f)+3*j) = 0
  r2 : c*(2*(a*e-b*d)+3*k) = 0
  fst : RayFlat (lineRay a b c d e f i j k) i j k 1 1 1
  snd : RayFlat (lineRay a b c d e f i j k) i j k A B C

variable {a b c d e f i j k A B C : ℂ}

theorem LineRows.turn (h : LineRows a b c d e f i j k A B C) :
    LineRows b c a e f d j k i B C A := by
  refine ⟨?_,?_,h.r1,h.r2,h.r0,h.fst.turn,h.snd.turn⟩
  · exact h.nz.elim (fun t => .inr (.inr t)) (fun p => p.elim .inl (fun u => .inr (.inl u)))
  · linear_combination h.rate

/-- D = 0 is impossible even if the rate is null. -/
theorem zero_commutator_rate (g : RayFlat (lineRay a b c 0 0 0 i j k) i j k 1 1 1) :
    i = 0 := by
  have n := g.n0
  simp only [raySection,fixedSection,lineRay] at n
  apply pow_eq_zero (n := 2)
  linear_combination -n/4

theorem line_form_nonzero (h : RaySystem (lineRay a b c d e f i j k) i j k A B C) :
    d ≠ 0 ∨ e ≠ 0 ∨ f ≠ 0 := by
  by_contra! z
  obtain ⟨rfl,rfl,rfl⟩ := z
  rcases h.nz with u|u|u
  · exact u (zero_commutator_rate h.fst)
  · exact u (zero_commutator_rate (a := b) (b := c) (c := a) h.fst.turn)
  · exact u (zero_commutator_rate (a := c) (b := a) (c := b) h.fst.turn.turn)

/-- Every character vanishes on the generator as soon as one column
coefficient is nonzero. This does not divide by any component of b. -/
theorem character_kills_generator {u v w : ℂ} (nz : d ≠ 0 ∨ e ≠ 0 ∨ f ≠ 0)
    (h : RayCharacter (lineRay a b c d e f i j k) i j k u v w) :
    u*a+v*b+w*c = 0 := by
  obtain ⟨p,q,r⟩ := h
  simp only [lineRay] at p q r
  rcases nz with hd|he|hf
  · exact (mul_eq_zero.mp (show d*(u*a+v*b+w*c) = 0 by linear_combination p)).resolve_left hd
  · exact (mul_eq_zero.mp (show e*(u*a+v*b+w*c) = 0 by linear_combination q)).resolve_left he
  · exact (mul_eq_zero.mp (show f*(u*a+v*b+w*c) = 0 by linear_combination r)).resolve_left hf

/-- The three pressure contractions give (R3), with no condition on
which components of the commutator generator vanish. -/
theorem line_pressure_rows (h : RaySystem (lineRay a b c d e f i j k) i j k A B C) :
    LineRows a b c d e f i j k A B C := by
  have nz := line_form_nonzero h
  have rate := character_kills_generator nz h.rate
  have u := character_kills_generator nz h.p0
  have v := character_kills_generator nz h.p1
  have w := character_kills_generator nz h.p2
  simp only [lineRay] at u v w
  refine ⟨h.nz,rate,?_,?_,?_,h.fst,h.snd⟩
  · linear_combination rate-u
  · linear_combination rate-v
  · linear_combination rate-w

/-- One nonzero two-row minor of the rate and a second character
recovers their common kernel line, with last entry one. -/
theorem character_line {u v w : ℂ} {t : ConstantBracket}
    (rate : RayCharacter t i j k i j k) (h : RayCharacter t i j k u v w)
    (ne : i*v ≠ j*u) :
    ∃ a b d e f, t = lineRay a b 1 d e f i j k := by
  have gap := sub_ne_zero.mpr ne
  let a := (j*w-k*v)/(i*v-j*u)
  let b := (k*u-i*w)/(i*v-j*u)
  have solve (x y z : ℂ) (r : x*i+y*j+z*k = 0) (s : x*u+y*v+z*w = 0) :
      x = a*z ∧ y = b*z := by
    dsimp [a,b]
    constructor <;> field_simp [gap]
    · linear_combination v*r-j*s
    · linear_combination i*s-u*r
  have H := solve _ _ _ rate.fst h.fst
  have G := solve _ _ _ rate.snd h.snd
  have P := solve _ _ _ rate.thd h.thd
  refine ⟨a,b,t.r-j,t.q+i,t.z,?_⟩
  cases t
  simp only [lineRay,ConstantBracket.mk.injEq] at *
  exact ⟨H.1,G.2,by ring,by linear_combination P.2,by ring,by ring,
    by linear_combination P.1,by linear_combination G.1,by linear_combination H.2⟩

end Ericksen.AppendixJ
