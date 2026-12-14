import AppendixJ.NormalBound

open Ericksen.AppendixJ
open Ericksen.AppendixJ.Pivot
open Ericksen.AppendixJ.Normal

example {s u : ℝ} (a : ℂ) (spec : Angle.Simple s u) : Trace s u a := full_trace spec

example {s u : ℝ} {a : ℂ} (spec : Angle.Simple s u) (reg : Angle.regular s u (a^2)) :
    ∃ G : Section.Reduction (Section.shortSystem s u a) collisionSlots.free,
      G.tangent = tangent s u a := ordinary spec reg

example {s u : ℝ} {a : ℂ} (c : Chart s u a) : Function.Bijective (jac s u a) :=
  ⟨nonsingular c,invertible c⟩

example {s u : ℝ} {a : ℂ} (c : Chart s u a) : Approx s u a (graph c) := approximation c

example {s u : ℝ} {a : ℂ} (c : Chart s u a) (k : ℕ) :
    Accuracy s u a ((improve s u a (inverse c))^[k] (tangent s u a)) (2+k) :=
  every_order c (is_inverse c) k

example {s u : ℝ} {a : ℂ} (c : Chart s u a) :
    Higher s u a ↔ Coefficients s u a := higher_iff c

example : AllTests ↔ AllChecks := Normal.equivalent
example : AllTests → Jet.finiteTests := finite_normal

#print axioms Normal.full_trace
#print axioms Normal.ordinary
#print axioms Normal.inverse_exists
#print axioms Normal.every_order
#print axioms Normal.approximation
#print axioms Normal.higher_iff
#print axioms Normal.separation
#print axioms Normal.equivalent
#print axioms Normal.finite_normal
