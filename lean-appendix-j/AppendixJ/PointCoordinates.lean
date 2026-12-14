import AppendixJ.AlgebraicContact
import Mathlib.RingTheory.Localization.AtPrime
import Mathlib.RingTheory.Ideal.Quotient.Operations

namespace Ericksen.AppendixJ
open MvPolynomial IsLocalRing

/-- The coordinate differences generate the entire ideal of a point. This
computes the ideal itself and thus also works on nonreduced sections. -/
theorem point_kernel_generated {ι : Type*} (b : ι → ℂ) :
    RingHom.ker (eval b) = Ideal.span (Set.range (fun i => X i - C (b i))) := by
  let K : Ideal (MvPolynomial ι ℂ) := Ideal.span (Set.range fun i => X i - C (b i))
  apply le_antisymm
  · intro p hp
    have diff := polynomial_readings_congr (k := ℂ) K X (fun i => C (b i))
      (fun i => Ideal.subset_span (Set.mem_range_self i)) p
    have right : (aeval (fun i => C (b i) : ι → MvPolynomial ι ℂ)).toRingHom =
        C.comp (eval b) := by apply MvPolynomial.ringHom_ext <;> intro i <;> simp
    have left : (aeval (R := ℂ) (X : ι → MvPolynomial ι ℂ)).toRingHom = RingHom.id _ := by
      apply MvPolynomial.ringHom_ext <;> intro i <;> simp
    change (aeval X).toRingHom p - (aeval (fun i => C (b i))).toRingHom p ∈ K at diff
    rw [right,left] at diff
    simpa [RingHom.mem_ker.mp hp] using diff
  · apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    simp [RingHom.mem_ker]

/-- The same generators after taking a component quotient and localizing at
the center. The homomorphism e is the evaluation of component functions. -/
theorem localized_point_generators {ι : Type*} {D : Type*} [CommRing D] [Algebra ℂ D]
    (g : MvPolynomial ι ℂ →ₐ[ℂ] D) (surj : Function.Surjective g)
    (e : D →+* ℂ) (b : ι → ℂ) (compatible : e.comp g.toRingHom = eval b)
    [prime : (RingHom.ker e).IsPrime] :
    maximalIdeal (Localization.AtPrime (RingHom.ker e)) =
      Ideal.span (Set.range fun i =>
        algebraMap D (Localization.AtPrime (RingHom.ker e)) (g (X i) - g (C (b i)))) := by
  let P := RingHom.ker e
  let f := algebraMap D (Localization.AtPrime P)
  have contracted : P.comap g.toRingHom = RingHom.ker (eval b) := by
    rw [← compatible]
    rfl
  have localEq : maximalIdeal (Localization.AtPrime P) =
      ((P.comap g.toRingHom).map g.toRingHom).map f := by
    rw [Ideal.map_comap_of_surjective g.toRingHom (show Function.Surjective g.toRingHom from surj)]
    exact Localization.AtPrime.map_eq_maximalIdeal.symm
  rw [localEq, contracted, point_kernel_generated, Ideal.map_span, Ideal.map_span,
    ← Set.range_comp, ← Set.range_comp]
  congr 1
  apply congrArg Set.range
  funext i
  change f (g (X i - C (b i))) = f (g (X i) - g (C (b i)))
  rw [map_sub]

end Ericksen.AppendixJ
