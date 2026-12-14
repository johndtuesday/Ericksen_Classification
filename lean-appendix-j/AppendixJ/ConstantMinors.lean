import AppendixJ.ConstantTraces

namespace Ericksen.AppendixJ
variable {b : ConstantBracket} {A B C : ℂ}

/-- A symmetric cyclic bracket matrix with the three off-diagonal
cofactors zero. The adjoint traces and pressure closures give precisely
these identities before using the remaining curvature equations. -/
structure BalancedBracket (b : ConstantBracket) : Prop where
  pq : b.p = b.q
  rt : b.r = b.t
  lm : b.l = b.m
  xp : b.x*b.p = b.r*b.l
  yr : b.y*b.r = b.l*b.p
  zl : b.z*b.l = b.p*b.r

theorem balanced_turn (h : BalancedBracket b) : BalancedBracket (turnBracket b) :=
  ⟨h.rt,h.lm,h.pq,h.yr,h.zl,h.xp⟩

theorem constant_balanced (w : SimpleRuler A B C) (h : CyclicClosure b)
    (g : FixedFlat b 1 1 1) (d : FixedFlat b A B C) : BalancedBracket b := by
  obtain ⟨pq,rt,lm⟩ := constant_unimodular w h g d
  refine ⟨pq,rt,lm,?_,?_,?_⟩
  · linear_combination h.xp-2*b.r*lm
  · linear_combination h.yr-2*b.l*pq
  · linear_combination h.zl-2*b.p*rt

/-- Adding the other two sectional curvatures recovers a difference
of squares in the three weighted twist entries. -/
theorem balanced_square (h : BalancedBracket b) (d : FixedFlat b A B C) :
    (A*b.x)^2 - (B*b.y-C*b.z)^2 = 4*B*C*b.p^2 := by
  have n := d.n1
  have m := d.n2
  simp only [fixedSection,turnBracket,← h.pq,← h.rt,← h.lm] at n m
  linear_combination (n+m)/2

theorem balanced_mixed (h : BalancedBracket b) (d : FixedFlat b A B C) :
    b.p*(A*b.x+B*b.y+C*b.z) = 0 := by
  have f := d.f0
  simp only [fixedMixed,← h.pq,← h.rt,← h.lm] at f
  linear_combination f+2*A*h.xp

/-- With no in-plane entries, flatness of the first metric forces at
least one diagonal entry to vanish. This argument works over ℂ. -/
theorem diagonal_twist_product {x y z : ℂ} (a : x^2 = (y-z)^2)
    (c : y^2 = (z-x)^2) (e : z^2 = (x-y)^2) :
    x = 0 ∨ y = 0 ∨ z = 0 := by
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ a with h | h
  · have pair : x*z = 0 := by linear_combination (c+(x+y+z)*h)/4
    exact (mul_eq_zero.mp pair).imp_right Or.inr
  · have pair : x*y = 0 := by linear_combination (e+(x+y+z)*h)/4
    exact (mul_eq_zero.mp pair).imp_right Or.inl

theorem diagonal_twist_gap {x y z : ℂ} (gap : B ≠ C) (zx : x = 0)
    (a : x^2 = (y-z)^2) (d : (A*x)^2 = (B*y-C*z)^2) : y = 0 ∧ z = 0 := by
  have yz : y-z = 0 := pow_eq_zero (n := 2) (by rw [← a,zx]; ring)
  have weighted : B*y-C*z = 0 := pow_eq_zero (n := 2) (by rw [← d,zx]; ring)
  have y0 : y = 0 := mul_left_cancel₀ (sub_ne_zero.mpr gap)
    (by linear_combination weighted-C*yz)
  exact ⟨y0,(sub_eq_zero.mp yz).symm.trans y0⟩

theorem balanced_diagonal_zero (w : SimpleRuler A B C) (h : BalancedBracket b)
    (g : FixedFlat b 1 1 1) (d : FixedFlat b A B C)
    (p : b.p = 0) (r : b.r = 0) (l : b.l = 0) : b.x = 0 ∧ b.y = 0 ∧ b.z = 0 := by
  have hx := balanced_square h g
  have hy := balanced_square (balanced_turn h) (flat_turn g)
  have hz := balanced_square (balanced_turn (balanced_turn h)) (flat_turn (flat_turn g))
  have dx := balanced_square h d
  have dy := balanced_square (balanced_turn h) (flat_turn d)
  have dz := balanced_square (balanced_turn (balanced_turn h)) (flat_turn (flat_turn d))
  simp [turnBracket,p,r,l,sub_eq_zero] at hx hy hz dx dy dz
  rcases diagonal_twist_product hx hy hz with x | y | z
  · exact ⟨x,diagonal_twist_gap w.bc x hx dx⟩
  · obtain ⟨zz,xx⟩ := diagonal_twist_gap w.ca y hy dy
    exact ⟨xx,y,zz⟩
  · obtain ⟨xx,yy⟩ := diagonal_twist_gap w.ab z hz dz
    exact ⟨xx,yy,z⟩

/-- Both traces of the symmetric bracket matrix vanish, including in
the diagonal case where no mixed curvature has a nonzero prefactor. -/
theorem balanced_null_traces (w : SimpleRuler A B C) (h : BalancedBracket b)
    (g : FixedFlat b 1 1 1) (d : FixedFlat b A B C) :
    b.x+b.y+b.z = 0 ∧ A*b.x+B*b.y+C*b.z = 0 := by
  by_cases p : b.p = 0
  · by_cases r : b.r = 0
    · by_cases l : b.l = 0
      · obtain ⟨x,y,z⟩ := balanced_diagonal_zero w h g d p r l
        simp [x,y,z]
      · have a := (mul_eq_zero.mp (balanced_mixed (balanced_turn (balanced_turn h))
          (flat_turn (flat_turn g)))).resolve_left l
        have c := (mul_eq_zero.mp (balanced_mixed (balanced_turn (balanced_turn h))
          (flat_turn (flat_turn d)))).resolve_left l
        simp only [turnBracket] at a c
        exact ⟨by linear_combination a,by linear_combination c⟩
    · have a := (mul_eq_zero.mp (balanced_mixed (balanced_turn h) (flat_turn g))).resolve_left r
      have c := (mul_eq_zero.mp (balanced_mixed (balanced_turn h) (flat_turn d))).resolve_left r
      simp only [turnBracket] at a c
      exact ⟨by linear_combination a,by linear_combination c⟩
  · exact ⟨by simpa using (mul_eq_zero.mp (balanced_mixed h g)).resolve_left p,
      (mul_eq_zero.mp (balanced_mixed h d)).resolve_left p⟩

theorem balanced_principal_minor (h : BalancedBracket b) (g : FixedFlat b 1 1 1)
    (tr : b.x+b.y+b.z = 0) : b.p^2 = b.y*b.z := by
  linear_combination ((b.x-b.y-b.z)*tr-balanced_square h g)/4

/-- Every two-by-two minor of the symmetric cyclic matrix vanishes.
In particular, its commutator image cannot be a plane or all of ℂ³. -/
theorem constant_principal_minors (h : BalancedBracket b) (g : FixedFlat b 1 1 1)
    (tr : b.x+b.y+b.z = 0) :
    b.p^2 = b.y*b.z ∧ b.r^2 = b.z*b.x ∧ b.l^2 = b.x*b.y := by
  refine ⟨balanced_principal_minor h g tr,?_,?_⟩
  · apply balanced_principal_minor (balanced_turn h) (flat_turn g)
    simp only [turnBracket]
    linear_combination tr
  · apply balanced_principal_minor (balanced_turn (balanced_turn h)) (flat_turn (flat_turn g))
    simp only [turnBracket]
    linear_combination tr

end Ericksen.AppendixJ
