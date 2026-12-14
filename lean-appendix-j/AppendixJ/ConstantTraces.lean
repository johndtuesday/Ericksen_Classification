import AppendixJ.ConstantBracket

namespace Ericksen.AppendixJ
variable {b : ConstantBracket} {A B C : ℂ}

/-- A nonzero adjoint trace kills the opposite twist coefficient. -/
theorem trace_kills_twist (h : CyclicClosure b) (active : b.p ≠ b.q) : b.x = 0 := by
  exact (mul_eq_zero.mp (show b.x*(b.p-b.q) = 0 by
    linear_combination h.xp-h.xq)).resolve_right (sub_ne_zero.mpr active)

/-- Two active traces force the remaining pair of in-plane entries to
vanish, before any flatness equation is used. -/
theorem active_pair_slots (h : CyclicClosure b) (p : b.p ≠ b.q) (r : b.r ≠ b.t) :
    b.l = 0 ∧ b.m = 0 := by
  have x := trace_kills_twist h p
  have y := trace_kills_twist (closure_turn h) r
  change b.y = 0 at y
  have l : b.l = 0 := by
    by_contra ln
    have pq : b.p = 2*b.q := (mul_left_cancel₀ ln (by linear_combination h.yt-b.t*y))
    have qn : b.q ≠ 0 := fun zero => p (by rw [pq,zero]; ring)
    have ml : b.m = 2*b.l := mul_right_cancel₀ qn (by linear_combination b.l*pq-h.lp)
    have rn : b.r = 0 := by
      apply mul_right_cancel₀ ln
      linear_combination (b.p*x-h.xp-2*b.r*ml)/3
    have mn : b.m ≠ 0 := ml.symm ▸ mul_ne_zero (by norm_num) ln
    exact r (mul_right_cancel₀ mn (by linear_combination h.rl + (b.m-b.l)*rn))
  have m : b.m = 0 := by
    by_contra mn
    have q : b.q = 0 := mul_left_cancel₀ mn (by linear_combination b.p*l-h.lp)
    have t : b.t = 0 := mul_right_cancel₀ mn (by linear_combination b.r*l-h.rl)
    have pn : b.p ≠ 0 := p.trans_eq q
    exact r (mul_left_cancel₀ pn (by linear_combination h.pr+(b.q-b.p)*t))
  exact ⟨l,m⟩

/-- When two traces are active, the mixed equations remove the final
twist. The two sectional tests then separate the squares p² and t². -/
theorem active_pair_impossible (w : SimpleRuler A B C) (h : CyclicClosure b)
    (g : FixedFlat b 1 1 1) (d : FixedFlat b A B C)
    (p : b.p ≠ b.q) (r : b.r ≠ b.t) : False := by
  have x := trace_kills_twist h p
  have y : b.y = 0 := trace_kills_twist (closure_turn h) r
  obtain ⟨l,m⟩ := active_pair_slots h p r
  have z : b.z = 0 := by
    by_contra nz
    have q : b.q = 0 := by simpa [fixedMixed,x,y,l,m,nz] using g.f0
    have rr : b.r = 0 := by simpa [fixedMixed,turnBracket,x,y,l,m,nz] using g.f1
    have pt := h.zl
    rw [l,rr] at pt
    exact (mul_ne_zero (mul_ne_zero (by norm_num : (2:ℂ) ≠ 0) (p.trans_eq q))
      (r.symm.trans_eq rr)) (by linear_combination -pt)
  have g2 := g.n2
  have d2 := d.n2
  have g1 := g.n1
  simp only [fixedSection,turnBracket,x,y,z,l,m] at g2 d2 g1
  have pp : b.p = 0 := by
    apply pow_eq_zero (n := 2)
    apply mul_left_cancel₀ (mul_ne_zero w.c (sub_ne_zero.mpr w.ab))
    linear_combination (d2-A*C*g2)/4
  have tt : b.t = 0 := by
    apply pow_eq_zero (n := 2)
    rw [pp] at g2
    linear_combination -g2/4
  have qq : b.q = 0 := by
    apply pow_eq_zero (n := 2)
    rw [tt] at g1
    linear_combination -g1/4
  exact p (pp.trans qq.symm)

/-- The residual two-by-two calculation when a single trace remains.
The two metrics first give p y = q z = 0. -/
theorem isolated_trace_zero {p q y z : ℂ} (bc : B ≠ C)
    (mix : p*y+q*z = 0) (other : B*p*y + C*q*z = 0)
    (first : -4*q^2-3*y^2+2*y*z+z^2 = 0)
    (second : -4*p^2+y^2+2*y*z-3*z^2 = 0) : p = 0 ∧ q = 0 := by
  have py : p*y = 0 := mul_left_cancel₀ (sub_ne_zero.mpr bc)
    (by linear_combination other-C*mix)
  have qz : q*z = 0 := by linear_combination mix-py
  have pp : p = 0 := by
    by_contra pn
    have yy := (mul_eq_zero.mp py).resolve_left pn
    rw [yy] at first second
    have zz : z^2 = 0 := by
      rcases mul_eq_zero.mp qz with eq | eq
      · rw [eq] at first; linear_combination first
      · rw [eq]; ring
    exact (pow_ne_zero 2 pn) (by linear_combination -(second+3*zz)/4)
  have qq : q = 0 := by
    by_contra qn
    have zz := (mul_eq_zero.mp qz).resolve_left qn
    rw [zz] at first second
    rw [pp] at second
    exact (pow_ne_zero 2 qn) (by linear_combination -(first+3*second)/4)
  exact ⟨pp,qq⟩

theorem constant_trace_zero (w : SimpleRuler A B C) (h : CyclicClosure b)
    (g : FixedFlat b 1 1 1) (d : FixedFlat b A B C) : b.p = b.q := by
  by_contra p
  have x := trace_kills_twist h p
  have rt : b.r = b.t := by
    by_contra r; exact active_pair_impossible w h g d p r
  have lm : b.l = b.m := by
    by_contra l
    exact active_pair_impossible (simple_turn (simple_turn w)) (closure_turn (closure_turn h))
      (flat_turn (flat_turn g)) (flat_turn (flat_turn d)) l p
  have r : b.r = 0 := mul_left_cancel₀ (sub_ne_zero.mpr p)
    (by linear_combination h.pr-b.q*rt)
  have l : b.l = 0 := mul_left_cancel₀ (sub_ne_zero.mpr p)
    (by linear_combination h.lp-b.q*lm)
  have t := rt.symm.trans r
  have m := lm.symm.trans l
  have f := g.f0
  have k := d.f0
  have n := g.n1
  have o := g.n2
  simp only [fixedMixed,fixedSection,turnBracket,x,r,l,t,m] at f k n o
  obtain ⟨pp,qq⟩ := isolated_trace_zero (p := b.p) (q := b.q) (y := b.y) (z := b.z)
    w.bc (by linear_combination f) (by linear_combination k)
    (by linear_combination n) (by linear_combination o)
  exact p (pp.trans qq.symm)

/-- Every constant solution at a simple spectrum is unimodular. -/
theorem constant_unimodular (w : SimpleRuler A B C) (h : CyclicClosure b)
    (g : FixedFlat b 1 1 1) (d : FixedFlat b A B C) :
    b.p = b.q ∧ b.r = b.t ∧ b.l = b.m :=
  ⟨constant_trace_zero w h g d,
   constant_trace_zero (simple_turn w) (closure_turn h) (flat_turn g) (flat_turn d),
   constant_trace_zero (simple_turn (simple_turn w)) (closure_turn (closure_turn h))
     (flat_turn (flat_turn g)) (flat_turn (flat_turn d))⟩

end Ericksen.AppendixJ
