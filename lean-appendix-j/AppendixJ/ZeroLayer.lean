import AppendixJ.TwoCutDimension

namespace Ericksen.AppendixJ
open IsLocalRing

variable {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

/-- A zero layer of the local Hilbert function gives actual containment of the
corresponding power of the maximal ideal. All rows may be local germs. -/
theorem power_contained_of_zero_layer (I : Ideal R) (n : ℕ)
    (layer : maximalIdeal R ^ n ≤ I ⊔ maximalIdeal R ^ (n+1)) :
    maximalIdeal R ^ n ≤ I := by
  apply Submodule.le_of_le_smul_of_le_jacobson_bot (I := maximalIdeal R)
    (IsNoetherian.noetherian _) (by rw [jacobson_eq_maximalIdeal _ bot_ne_top])
  simpa only [pow_succ', smul_eq_mul] using layer

/-- The support of the section is the closed point, even if its local algebra
has nilpotents. No lift from a residue field is implicit in this statement. -/
theorem isolated_of_zero_layer (I : Ideal R) (through : I ≤ maximalIdeal R) (n : ℕ)
    (layer : maximalIdeal R ^ n ≤ I ⊔ maximalIdeal R ^ (n+1)) :
    I.radical = maximalIdeal R := by
  apply radical_eq_closed_point I through
  intro P prime inc
  have incl := (power_contained_of_zero_layer I n layer).trans inc
  exact le_antisymm (le_maximalIdeal prime.ne_top) (Ideal.IsPrime.le_of_pow_le incl)

/-- The characteristic-zero interface for a collision zero-layer check in the
normalized local ring. A separate specialization argument is required for
a receipt computed at a good prime. -/
theorem collision_dimension_of_zero_layer (x y : R) (through : Ideal.span {x,y} ≤ maximalIdeal R)
    (n : ℕ) (layer : maximalIdeal R ^ n ≤ Ideal.span {x,y} ⊔ maximalIdeal R ^ (n+1)) :
    ringKrullDim R ≤ 2 :=
  two_cut_dimension x y (isolated_of_zero_layer _ through n layer)

end Ericksen.AppendixJ
