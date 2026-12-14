import AppendixJ.BalanceBound
import AppendixJ.BalanceMinors

open Ericksen.AppendixJ
open Ericksen.AppendixJ.Pivot Ericksen.AppendixJ.Balance

variable {s u : ℝ} {a : ℂ}

example (c : Chart s u a) (y : Fin 7 → ℂ) :
    (Polar.readings c).square y 0 = predicted (gap s u) (ratio s u) a y 0 := square32 c y

example (c : Chart s u a) (y : Fin 7 → ℂ) :
    (Polar.readings c).square y 1 = predicted (gap s u) (ratio s u) a y 1 := square35 c y

example (c : Chart s u a) (d : (Angle.D s u).eval (a^2) ≠ 0) (y : Fin 7 → ℂ) :
    Polar.pairing (Polar.proposed s u a) (predicted (gap s u) (ratio s u) a y) = 0 :=
  all_directions (chart_spectrum c) (domain c d) y

example (c : Chart s u a) (reg : Angle.regular s u (a^2))
    (alt : (Angle.alt s u).eval (a^2) ≠ 0) :
    (model (gap s u) (ratio s u) a).succeeds (Angle.conicB s u (a^2))
      (Angle.conicC s u (a^2)) (Angle.slope s u (a^2)) := model_succeeds c reg alt

example (d : (Angle.D s u).eval (a^2) ≠ 0) : Profiles s u a → Polar.Pairings s u a :=
  pairings d

example (reg : Angle.regular s u (a^2)) (alt : (Angle.alt s u).eval (a^2) ≠ 0)
    (data : Profiles s u a) : Pencil.Cubic s u a :=
  Polar.from_pairings reg alt (pairings (Angle.regular_iff.mp reg).2.2.2.2.1 data)

example : AllChecksE → Jet.finiteTests := Balance.finite

example (hs : 0 < s) (lo : s < 1) (hi : 1 < u) :
    Determinants → Comparisons s u → Jet.identities s u := Balance.identities hs lo hi

#print axioms Balance.five_iff
#print axioms Balance.all_directions
#print axioms Balance.model_succeeds
#print axioms Balance.square32
#print axioms Balance.square35
#print axioms Balance.pairings
#print axioms Balance.separation
#print axioms Balance.finite
#print axioms Balance.off_identity
#print axioms Balance.on_identity
#print axioms Balance.identities
