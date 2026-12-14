import AppendixJ.AnyLabels

open Ericksen.AppendixJ MvPolynomial

/- The second entry can be the largest or smallest squared stretch.
Check the public result without imposing any order or component data. -/
example {W : Ideal (MvPolynomial (Fin 17) ℂ)}
    {B : Matrix (Fin 17) (Fin 3) (MvPolynomial (Fin 17) ℂ)}
    (H : InvariantData W B) {s u : ℝ} (hs : 0 < s) (hu : 0 < u)
    (s1 : s ≠ 1) (u1 : u ≠ 1) (su : s ≠ u)
    (co : ∀ x ∈ zeroLocus W, x ≠ 0 → SpatialCoframe s u x (B.map (eval x))) :
    Algebra.trdeg ℂ (MvPolynomial (Fin 17) ℂ ⧸ W) ≤ 3 :=
  Unordered.dimension_any_labels H hs hu
    ⟨by exact_mod_cast hs.ne',one_ne_zero,by exact_mod_cast hu.ne',
      by exact_mod_cast s1,by exact_mod_cast u1.symm,by exact_mod_cast su.symm⟩ co

#print axioms Unordered.dimension_any_labels
