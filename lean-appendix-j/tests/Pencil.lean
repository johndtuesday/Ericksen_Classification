import AppendixJ.PencilBound

open MvPolynomial Ericksen.AppendixJ
open Ericksen.AppendixJ.Pivot Ericksen.AppendixJ.Section
open Ericksen.AppendixJ.Pencil

variable {s u : ℝ} {a : ℂ} (w : Fin 214 → Fin 7 → ℂ)

example (c : Chart s u a) : ∃ q, Quadratics s u a (Quadratic.trim (correctedWeights s u a w)) q := nine c w

example (c : Chart s u a) : ∃ q, Quadratics s u a (Quadratic.trim (correctedWeights s u a w)) q ∧
    PowerWitness (listQ q) (independentReadings a ∘ Equiv.swap 1 4) (fun _ => 2) := by
  obtain ⟨q,h⟩ := nine c w
  exact ⟨q,h,powers c h.table⟩

example (c : Chart s u a) : ∃ q, Quadratics s u a (Quadratic.trim (correctedWeights s u a w)) q ∧
    ∀ y, (∀ g ∈ listQ q, eval y g = 0) ↔
      y = collisionPlane a (y 0) (y 6) ∧ eval y (pencil s u a) = 0 := by
  obtain ⟨q,h⟩ := nine c w
  exact ⟨q,h,zeros_iff c h.table⟩

example (c : Chart s u a) (d : (Angle.D s u).eval (a^2) ≠ 0) :
    ∃ q, Quadratics s u a (Quadratic.trim (correctedWeights s u a w)) q ∧
    ∀ x t, eval (collisionPlane a x t) (C ((lead s u a*headCoeff s u a)⁻¹)*q 55) =
      x^2+Angle.conicB s u (a^2)*x*t+Angle.conicC s u (a^2)*t^2 := by
  obtain ⟨q,h⟩ := nine c w
  exact ⟨q,h,normalized c h.table d⟩

example (c : Chart s u a) : Cubic s u a → Normal.Higher s u a := Pencil.complete c
example : AllChecksC → Quadratic.AllChecksQ := Pencil.previous
example : AllChecksC → Jet.finiteTests := Pencil.finite

#print axioms Pencil.obtain51
#print axioms Pencil.obtain55
#print axioms Pencil.obtain178
#print axioms Pencil.nine
#print axioms Pencil.zeros_iff
#print axioms Pencil.complete
#print axioms Pencil.separation
#print axioms Pencil.finite
