import AppendixJ.UnmixFrame

open Ericksen.AppendixJ MvPolynomial
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000

section
variable {s u : ℝ} (spec : Angle.Simple s u)

include spec

example (k : Fin 15) : Ends.Entry s u (Ends.outstanding k) :=
  Unmixed.remaining spec k

example (j : Fin 40) : Ends.Entry s u j :=
  Unmixed.comparison spec j

example (z : Fin 17 → ℂ) :
    Ends.co (Ends.denominator 39) (Ends.height s u) u *
      Quadratic.quad 0 (Ends.plane (Ends.half s u) z) (Ends.corrected s u 0 212) =
    (2 * Pivot.gap s u * Pivot.ratio s u) * Ends.value (Ends.height s u) u z Ends.q212 :=
  Unmixed.comparison212 spec z

example (n : Radix.Gap.denominators s u 0 ≠ 0) :
    Section.Relative s u 0 endpointFirst := (Unmixed.sections spec).first n

example (n : Radix.Gap.denominators s u 1 ≠ 0) :
    Section.Relative s u 0 endpointSecond := (Unmixed.sections spec).second n

example (n : Radix.Gap.denominators s u 2 ≠ 0) :
    Section.Relative s u 0 endpointThird := (Unmixed.sections spec).third n

example (hs : 0 < s) (eq : s = 2*u-1) :
    Section.Relative s u 0 endpointGap :=
  (Unmixed.sections spec).gap eq (endpoint_pivot_positive hs eq).ne'

end

section
variable {s u : ℝ} (hs : 1 < s) (hu : 0 < u) (lo : u < 1)
include hs hu lo

example : Sweep.sixOrders Radix.Gap.Sections s u :=
  Unmixed.orders hs hu lo

example : Radix.Gap.Sections (u/s) (1/s) ∧ Radix.Gap.Sections (s/u) (1/u) :=
  (Unmixed.orders hs hu lo).2.2.2.2

end

#print axioms Unmixed.Check.sound
#print axioms Unmixed.remaining
#print axioms Unmixed.comparison
#print axioms Unmixed.available
#print axioms Unmixed.orders
#print axioms Unmixed.component_bound
#print axioms Unmixed.bound_of_independent
#print axioms Unmixed.whole_line
