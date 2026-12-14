import AppendixJ.RayCharacters

namespace Ericksen.AppendixJ

def pairedRay (a i j z : ℂ) : ConstantBracket :=
  ⟨0,0,z,a*i,2*a*i,-2*a*j,-a*j,0,0⟩

variable {i j a z A B C : ℂ} {t : ConstantBracket}

/-- The mixed equations give two possible amplitudes. At the nonzero
one the sectional equations would make the same two-coordinate vector
null for both rulers, contrary to their simple relative spectrum. -/
theorem paired_flat_zero (spec : SimpleRuler A B C) (hi : i ≠ 0) (hj : j ≠ 0)
    (g : RayFlat (pairedRay a i j z) i j 0 1 1 1)
    (d : RayFlat (pairedRay a i j z) i j 0 A B C) : a = 0 ∧ z = 0 := by
  have m := g.f2
  have n := g.f0
  have r := g.n0
  have s := d.n0
  simp only [pairedRay,raySection,rayMixed,fixedSection,fixedMixed,turnBracket] at m n r s
  have split := (mul_eq_zero.mp (show i*j*(a*(3*a+1)) = 0 by
    linear_combination -m/4)).resolve_left (mul_ne_zero hi hj)
  rcases mul_eq_zero.mp split with h|h
  · subst a
    exact ⟨rfl,(mul_eq_zero.mp (show i*z = 0 by linear_combination n)).resolve_left hi⟩
  have aa : a = -1/3 := by linear_combination h/3
  subst a
  have zz := (mul_eq_zero.mp (show i*z = 0 by linear_combination -3*n)).resolve_left hi
  subst z
  exfalso
  apply (mul_ne_zero (mul_ne_zero spec.c (sub_ne_zero.mpr spec.ab)) (pow_ne_zero 2 hj))
  linear_combination 9*(s-B*C*r)/8

theorem rate_double_shape (spec : SimpleRuler A B C) (h : RaySystem t i j 0 A B C)
    (p : RateOnly t i j 0) (hi : i ≠ 0) (hj : j ≠ 0) : RayShape t i j 0 := by
  have l := p.snd _ _ _ h.p0.turn
  have m := p.snd _ _ _ h.p1.turn
  simp [hj] at l m
  have x := h.rate.fst
  have y := h.rate.snd
  simp [l,m,hi,hj] at x y
  obtain ⟨q,r,v⟩ := rate_pair_relations h p hi hj
  let a := t.p/i
  have pa : t.p = a*i := by dsimp [a]; field_simp
  have ta : t.t = -a*j := by
    apply mul_left_cancel₀ hi
    linear_combination v-j*pa
  have eq : t = pairedRay a i j t.z := by
    cases t
    simp only [pairedRay,ConstantBracket.mk.injEq]
    exact ⟨x,y,trivial,pa,by linear_combination q+2*pa,by linear_combination r+2*ta,ta,l,m⟩
  have g := h.fst
  have d := h.snd
  rw [eq] at g d ⊢
  obtain ⟨u,w⟩ := paired_flat_zero spec hi hj g d
  left
  simp [pairedRay,u,w]

end Ericksen.AppendixJ
