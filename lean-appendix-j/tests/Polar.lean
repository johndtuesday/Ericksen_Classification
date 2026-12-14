import AppendixJ.PolarBound

open MvPolynomial Ericksen.AppendixJ
open Ericksen.AppendixJ.Pivot Ericksen.AppendixJ.Section
open Ericksen.AppendixJ.Polar

variable {s u : ℝ} {a : ℂ}

example (c : Chart s u a) (i : Fin 6) : six s u a i ∈ Section.vars 17 ^ 2 :=
  six_order c i

example (c : Chart s u a) (b : Fin 6 → ℂ) :
    sectionRow c b ∈ Section.vars 7 ^ 3 ↔
    ∀ i j, i ≤ j → pairing b ((readings c).square (probe i j)) = 0 := by
  rw [test_quadratic (section_order c b)]
  simp only [square_reading]

example (c : Chart s u a) (b : Fin 6 → ℂ) (x t : ℂ) :
    sample 3 (collisionPlane a x t) (sectionRow c b) =
      pairing b ((readings c).cube x t) := cubic_reading c b x t

example (R : Readings) (B D k : ℂ) (b : Fin 6 → ℂ)
    (h : ∀ i j, i ≤ j → pairing b (R.square (probe i j)) = 0)
    (g : pairing b (R.error B D k) = 0) (v : pairing b (R.signal B D) = 1) :
    R.succeeds B D k := witness R B D k b h g v

example : ¬ (⟨0,0,0,0⟩ : Binary).usable 0 0 0 := by
  simp [Binary.usable,Binary.amplitude,Binary.second]

example (d : (Angle.D s u).eval (a^2) ≠ 0) : Pencil.Cubic s u a ↔ Test s u a :=
  cubic_iff d

example (c : Chart s u a) (reg : Angle.regular s u (a^2)) :
    Test s u a → Normal.Higher s u a := Polar.complete c (Angle.regular_iff.mp reg).2.2.2.2.1

example (reg : Angle.regular s u (a^2)) (alt : (Angle.alt s u).eval (a^2) ≠ 0) :
    Pairings s u a → Pencil.Cubic s u a := from_pairings reg alt

example : AllChecksD → Pencil.AllChecksC := Polar.previous
example : AllChecksD → Jet.finiteTests := Polar.finite

#print axioms Polar.six_order
#print axioms Polar.replace_corrections
#print axioms Polar.cubic_reading
#print axioms Polar.succeeds_iff
#print axioms Polar.cubic_iff
#print axioms Polar.from_pairings
#print axioms Polar.separation
#print axioms Polar.finite
