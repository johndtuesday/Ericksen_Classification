import AppendixJ.ExactLines

open Ericksen.AppendixJ MvPolynomial
set_option maxHeartbeats 6200000
set_option maxRecDepth 16000

section
variable {s u a : ℂ}

example (c : Minus.Domain s u a) : Minus.Comparison s u a :=
  Exact.comparison c

example (c : Minus.Domain s u a) (z : Fin 17 → ℂ) :
    Minus.denominator a (Minus.radius s a) 15 *
      Minus.restricted a
        (Quadratic.quad a (Minus.plane a (Pivot.gap s u) (Pivot.ratio s u) z) ∘ Minus.source s u)
        179 = Minus.value a (Minus.radius s a) z Minus.q179 :=
  Exact.comparison179 c z

/-- On the free coordinate line indexed by 6, the six
numerator terms of row 179 combine to give a single coefficient. -/
example (c : Minus.Domain s u a) :
    Minus.restricted a
      (Quadratic.quad a (Minus.plane a (Pivot.gap s u) (Pivot.ratio s u)
        (fun i => if i = 6 then 1 else 0)) ∘ Minus.source s u)
      179 = -10 * (a^2 + Minus.radius s a) / a := by
  apply mul_left_cancel₀ (Minus.denominator_ne c.units 15)
  have h : ∀ z, Minus.denominator a (Minus.radius s a) 15 *
      Minus.restricted a
        (Quadratic.quad a (Minus.plane a (Pivot.gap s u) (Pivot.ratio s u) z) ∘ Minus.source s u)
        179 = Minus.value a (Minus.radius s a) z Minus.q179 := Exact.comparison179 c
  rw [h]
  simp [Minus.value,Minus.q179,Minus.denominator]
  field_simp [c.nz]
  ring

end

section
variable {s u : ℝ} {a : ℂ}

example (h : Angle.Simple s u) (hs : 0 < s) (off : s ≠ u^2)
    (e : a^2 = Third.rankValue s u) : Section.Relative s u a minusSection :=
  Exact.negative h hs off e

example (h : Angle.Simple s u) (on : s = u^2) (e : a^2 = Third.rankValue s u)
    (good : a^2 ≠ 11) : Section.Relative s u a minusCollisionSection :=
  Exact.negative_progression h on e good

example (hs : 1 < s) (hu : 0 < u) (lo : u < 1) (off : u*s ≠ 1) :
    (Exact.samples ![(s:ℂ),1,(u:ℂ)]).card = 6 := by
  rw [Exact.exact_count hs hu lo,if_neg off]

example (hs : 1 < s) (hu : 0 < u) (lo : u < 1) (on : u*s = 1) :
    (Exact.samples ![(s:ℂ),1,(u:ℂ)]).card = 8 := by
  rw [Exact.exact_count hs hu lo,if_pos on]

example (p : Exact.Tasks) : Jet.finiteTests := Exact.finite p

end

#print axioms Exact.sound
#print axioms Exact.residual
#print axioms Exact.comparison
#print axioms Exact.negative
#print axioms Exact.negative_progression
#print axioms Exact.finite
#print axioms Exact.fixed_bound
#print axioms Exact.last_contact
#print axioms Exact.reciprocal
#print axioms Exact.exact_count
#print axioms Exact.reduce_hit
