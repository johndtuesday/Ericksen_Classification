import ClosedPointContact
import AppendixJ.ChartDimension

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 240000
namespace Ericksen.AppendixJ.Integration
open Ericksen Local Frame Plane Compatibility MvPolynomial Matrix Module
attribute [local instance] RingHom.ker_isPrime

theorem quotient_dimension_of_count (I : Ideal StateRing) [I.IsPrime] (n : ℕ)
    (h : Algebra.trdeg ℂ (StateRing ⧸ I) = n) : ringKrullDim (StateRing ⧸ I) = n := by
  apply le_antisymm
  · apply dimension_of_component_trdeg (K := ℂ) I n
    intro P hp
    rw [Ideal.minimalPrimes_eq_subsingleton_self,Set.mem_singleton_iff] at hp
    subst P
    exact h.le
  · have nonneg : 0 ≤ ringKrullDim (StateRing ⧸ I) := ringKrullDim_nonneg_of_nontrivial
    generalize eq : ringKrullDim (StateRing ⧸ I) = m at nonneg ⊢
    induction m using WithBot.recBotCoe with
    | bot => simp at nonneg
    | coe m =>
      induction m using ENat.recTopCoe with
      | top => exact le_top
      | coe k =>
        have le := affine_domain_trdeg_bound (StateRing ⧸ I) k eq.le
        rw [h] at le
        have b : n ≤ k := by exact_mod_cast le
        exact Nat.cast_le.mpr b

variable {K : Type} [Field K] [Algebra ℂ K] {Z : Ideal StateRing}
  {B : Matrix (Fin 17) (Fin 3) StateRing} (G : GenericSlice K Z)
  (C : ConeDifferential Z B) {x : Fin 17 → ℂ}

include G in
theorem cone_dimension_eq [Z.IsPrime] : ringKrullDim (StateRing ⧸ Z) = ↑(C.dim + 1 : ℕ) :=
  quotient_dimension_of_count _ _ (cone_quotient_trdeg G C)

include G in
/-- Numerical Jacobian criterion at every nonvertex point of the selected
cone. Here Z is the family prime, not the surrounding compatibility ideal. -/
theorem cone_dimension_at [Z.IsPrime] (hx : x ∈ zeroLocus Z) (nx : x ≠ 0) :
    pointDimension Z x hx = ↑(finrank ℂ (LinearMap.ker (C.jac (eval x)).mulVecLin)) := by
  have nz : ∃ i, eval x (X i) ≠ 0 := by
    by_contra! h
    exact nx (funext fun i => by simpa using h i)
  rw [point_dimension_eq_global,cone_dimension_eq G C,
    cone_tangent_count C G.point _ (fun f h => hx f h) nz]

theorem chart_dimension_eq {q : Fin 17} (y : OnSlice Z (eval x) q)
    (gen : PolynomialFractions G.φ) :
    ringKrullDim (StateRing ⧸ RingHom.ker (G.localMap q)) = C.dim :=
  quotient_dimension_of_count _ _ (chart_quotient_trdeg G y C gen)

theorem chart_dimension_at {q : Fin 17} (y : OnSlice Z (eval x) q)
    (gen : PolynomialFractions G.φ) :
    pointDimension (RingHom.ker (G.localMap q)) x (fun _ h => G.specialization y h) =
      ↑(finrank ℂ (LinearMap.ker (tangentPivot (C.jac (eval x)) q))) := by
  rw [point_dimension_eq_global,chart_dimension_eq G C y gen,slice_dimension C y]

end Ericksen.AppendixJ.Integration
