import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

namespace Ericksen.AppendixJ
open Set MvPolynomial

/-- Infinite contact with a polynomially parametrized cylinder line implies containment
in an affine algebraic locus. This is the density step after the two relative cuts. -/
theorem polynomial_line_containment {K ι : Type*} [Field K]
    (L : ι → Polynomial K) (I : Ideal (MvPolynomial ι K)) (T : Set K)
    (many : T.Infinite)
    (contact : ∀ t ∈ T, ∀ f ∈ I, eval (fun i => (L i).eval t) f = 0) :
    ∀ t : K, ∀ f ∈ I, eval (fun i => (L i).eval t) f = 0 := by
  intro t f hf
  let g := eval₂Hom Polynomial.C L f
  have restriction (u : K) : g.eval u = eval (fun i => (L i).eval u) f := by
    have eq : (Polynomial.evalRingHom u).comp (eval₂Hom Polynomial.C L) =
        eval (fun i => (L i).eval u) := by
      ext <;> simp
    exact DFunLike.congr_fun eq f
  have zero : g = 0 := Polynomial.eq_zero_of_infinite_isRoot g
    (many.mono (fun u hu => (restriction u).trans (contact u hu f hf)))
  rw [← restriction, zero, Polynomial.eval_zero]

/-- A single ordinary point outside the component rules out infinite contact
on that line. A relative section must still supply infinitely many distinct angles. -/
theorem finite_contact_of_ordinary_point {K ι : Type*} [Field K]
    (L : ι → Polynomial K) (I : Ideal (MvPolynomial ι K))
    (ordinary : ∃ u : K, ∃ f ∈ I, eval (fun i => (L i).eval u) f ≠ 0) :
    {t : K | ∀ f ∈ I, eval (fun i => (L i).eval t) f = 0}.Finite := by
  by_contra h
  obtain ⟨u, f, mem, nz⟩ := ordinary
  exact nz (polynomial_line_containment L I _ h (fun _ ht => ht) u f mem)

/-- The projective cylinder in the A₁ = 1 chart of J.7.1, with the
paper's zero-based slot order. Its coordinate t is the moving mixing angle. -/
noncomputable def cylinderPolynomials (i : Fin 17) : Polynomial ℂ :=
  if i = 0 then Polynomial.X else if i = 1 then 1 else if i = 9 then -Polynomial.X else 0

noncomputable def cylinderPoint (t : ℂ) (i : Fin 17) := (cylinderPolynomials i).eval t

theorem cylinderPoint_injective : Function.Injective cylinderPoint := by
  intro a b h
  simpa [cylinderPoint, cylinderPolynomials] using congrFun h (0 : Fin 17)

/-- Vanishing of the fifteen transverse displacements cuts out the cylinder,
with z₉ measured relative to the current mixing parameter. -/
theorem transverse_zero_iff (x : Fin 17 → ℂ) (pivot : x 1 = 1) :
    (∀ j : Fin 17, j ≠ 0 → j ≠ 1 → x j - cylinderPoint (x 0) j = 0) ↔
      x = cylinderPoint (x 0) := by
  constructor
  · intro h
    funext j
    by_cases h0 : j = 0
    · simp [h0, cylinderPoint, cylinderPolynomials]
    by_cases h1 : j = 1
    · simp [h1, pivot, cylinderPoint, cylinderPolynomials]
    exact sub_eq_zero.mp (h j h0 h1)
  · intro h j _ _
    exact sub_eq_zero.mpr (congrFun h j)

end Ericksen.AppendixJ
