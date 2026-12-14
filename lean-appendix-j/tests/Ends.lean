import AppendixJ.EndptSections

open Ericksen.AppendixJ MvPolynomial
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000

section
variable {s u : ℝ} (spec : Angle.Simple s u)

example (c : Ends.Cut) (nz : (Ends.gate c).read (Ends.height s u) u ≠ 0) :
    PowerWitness (Ends.rows c (Ends.height s u) u)
      (Ends.layout c).readings (Ends.layout c).powers :=
  Ends.powers c nz

include spec

example (a : ℂ) (j : Fin 40) :
    Minus.Flat a (Ends.corrected s u a (Ends.index j)) :=
  Ends.begins spec a j

example (y : Fin 17 → ℂ) :
    Normal.varC 0 y (Minus.source s u 55) = 4*(u : ℂ)/s *
      (y 8 - Pivot.scale s u / 2 * y 13) :=
  Ends.central55 spec y

example (k : Fin 25) : Ends.Entry s u (Ends.proved k) :=
  Ends.verified spec k

example : Ends.Entry s u 32 := Ends.comparison177 spec

example (eq : s = 2*u-1) (nz : 17447*u-4688 ≠ 0) (h : Ends.Remaining s u) :
    Section.Relative s u 0 endpointGap := (Ends.sections spec h).gap eq nz

example (h : Ends.Remaining s u) :
    Section.Endpoint s u (Radix.Gap.denominators s u) := Ends.endpoint spec h

end

#print axioms Ericksen.AppendixJ.Ends.powers
#print axioms Ericksen.AppendixJ.Ends.begins
#print axioms Ericksen.AppendixJ.Ends.verified
#print axioms Ericksen.AppendixJ.Ends.endpoint
