import AppendixJ.MinusTasks

open Ericksen.AppendixJ MvPolynomial
set_option maxHeartbeats 2700000

section
variable {s u : ℝ} {a r : ℂ}

example (h : Minus.Away a r) :
    PowerWitness (Minus.forms false a r) minusSection.readings minusSection.powers :=
  Minus.ordinaryPowers h

example (h : Minus.Units a 1) (e : a^2 ≠ 11) :
    PowerWitness (Minus.forms true a 1) minusCollisionSection.readings
      minusCollisionSection.powers :=
  Minus.collisionPowers h e

example (h : Angle.Simple s u) (b : ℂ) (j : Fin 22) :
    Minus.Flat b (Minus.corrected s u b (Minus.index j)) :=
  Minus.begins h (Minus.first h) b j

example (h : Angle.Simple s u) (pos : 0 < s) (off : s ≠ u^2)
    (rank : a^2 = Third.rankValue s u) (check : Minus.Residual s u a) :
    Section.Relative s u a minusSection :=
  Minus.open_section h pos off rank (Minus.sufficient (Minus.domain h rank) check)

example (h : Angle.Simple s u) (on : s = u^2) (good : a^2 ≠ 11)
    (rank : a^2 = Third.rankValue s u) (check : Minus.Residual s u a) :
    Section.Relative s u a minusCollisionSection :=
  Minus.progression_section h on rank good (Minus.sufficient (Minus.domain h rank) check)

example (h : 1 < s) (p : 0 < u) (l : u < 1) (off : u*s ≠ 1)
    (q : Sweep.sixOrders Minus.Outer s u) : Minus.AtSpectrum s u :=
  Minus.away_orders h p l off q

example (h : 1 < s) (p : 0 < u) (l : u < 1)
    (outer : Minus.Outer s u ∧ Minus.Outer (1/s) (u/s) ∧ Minus.Outer u s ∧
      Minus.Outer (1/u) (s/u))
    (middle : Minus.Middle (u/s) (1/s) ∧ Minus.Middle (s/u) (1/u)) :
    Minus.AtSpectrum s u := Minus.middle_orders h p l outer middle

example (data : Minus.Tasks) : Jet.finiteTests := Minus.finite data

end

#print axioms Minus.Sparse.identity
#print axioms Minus.ordinaryPowers
#print axioms Minus.collisionPowers
#print axioms Minus.first
#print axioms Minus.corrected_lift
#print axioms Minus.moving_graph
#print axioms Minus.relative
#print axioms Minus.sufficient
#print axioms Minus.open_section
#print axioms Minus.progression_section
#print axioms Minus.finite
#print axioms Minus.fixed_bound
