import AppendixJ.TransBound

open Ericksen.AppendixJ
open Ericksen.AppendixJ.Pivot Ericksen.AppendixJ.Transverse

variable {s u : ℝ} {a : ℂ}

example (c : Chart s u a) (y : Fin 7 → ℂ) :
    (Polar.readings c).square y = Balance.predicted (gap s u) (ratio s u) a y := table c y

example (c : Chart s u a) (b : Fin 6 → ℂ) :
    Polar.sectionRow c b ∈ Section.vars 7 ^ 3 ↔
    ∀ i, Polar.pairing b (Balance.chartTable (gap s u) (ratio s u) a i) = 0 := graph_iff c b

example (c : Chart s u a) (d : (Angle.D s u).eval (a^2) ≠ 0) :
    Polar.sectionRow c (Polar.proposed s u a) ∈ Section.vars 7 ^ 3 := third_order c d

example (d : (Angle.D s u).eval (a^2) ≠ 0) :
    Comparison s u a ↔ Polar.Pairings s u a := comparison_iff d

example (d : (Angle.D s u).eval (a^2) ≠ 0) :
    Balance.Profiles s u a → Comparison s u a := from_profiles d

example (f g : Polar.Binary) (r : ℂ) (h : SameRemainder (-(r+r)) (r*r) f g) :
    3*f.xxx*r^2+2*f.xxt*r+f.xtt = 3*g.xxx*r^2+2*g.xxt*r+g.xtt :=
  ((repeated f g r).mp h).2

example (d : (Angle.D s u).eval (a^2) ≠ 0) {r t : ℂ} (ne : r ≠ t)
    (sum : Angle.conicB s u (a^2) = -(r+t)) (prod : Angle.conicC s u (a^2) = r*t)
    (h : Comparison s u a) (c : Chart s u a) :
    Polar.pairing (Polar.proposed s u a) ((Polar.readings c).cube t 1) =
      (reference s u a).value t 1 :=
  (two_values d ne sum prod).mp h c t (Or.inr rfl)

example (reg : Angle.regular s u (a^2)) (alt : (Angle.alt s u).eval (a^2) ≠ 0)
    (h : Comparison s u a) : Pencil.Cubic s u a := cubic reg alt h

example (h : AllChecksF) : Jet.finiteTests := finite h

#print axioms square53
#print axioms square80
#print axioms square113
#print axioms square192
#print axioms graph_iff
#print axioms third_order
#print axioms comparison_iff
#print axioms comparison_on_plane
#print axioms repeated
#print axioms two_values
#print axioms Ericksen.AppendixJ.Transverse.finite

example (c : Chart s u a) (x t : ℂ) :
    Polar.bend (Normal.graph c) (collisionPlane a x t) =
      Normal.insertSolved ℂ (forcingPair s u a x t) := graph_bend c x t

example (c : Chart s u a) (d : (Angle.D s u).eval (a^2) ≠ 0) :
    PlaneTest s u a ↔ Polar.Pairings s u a :=
  (plane_iff c d).trans (comparison_iff d)

#print axioms graph_bend
#print axioms computed_cube
#print axioms plane_iff
