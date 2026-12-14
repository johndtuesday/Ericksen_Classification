import AppendixJ.AngleForms
import AppendixJ.AngleParameter
import AppendixJ.SectionTests

open Ericksen.AppendixJ
open Ericksen.AppendixJ.Angle

variable {s u b : ℂ} (h : Simple s u)
include h

example : (E3 s u).eval b = 0 ∧ (E4 s u).eval b = 0 ↔ s = u^2 ∧ u*b = -1 :=
  collision_iff h

example (good : regular s u b) :
    slope s u b^2 - conicB s u b*slope s u b + conicC s u b = 0 ↔
      (E3 s u).eval b = 0 ∨ (E4 s u).eval b = 0 :=
  obstruction_zero h good

example (e : (E3 s u).eval b = 0) : (s*b+1)*leftFactor s b ≠ 0 :=
  (parameter_iff h).mp e |>.1

example : (reduced s u).natDegree = 15 ∧ (exceptional s u).natDegree = 18 :=
  h.degrees.2.2

omit h in
example : Section.AllSpectra → Jet.finiteTests := Section.finite_tests

#print axioms Angle.form_k_num
#print axioms Angle.binary_iff
#print axioms Angle.parameter_square
#print axioms Angle.good_point
#print axioms Angle.two_counts
#print axioms Section.Reduction.transfer
#print axioms Section.pole_layer
#print axioms Section.relative_section
#print axioms Section.finite_tests
