import AppendixJ.ProjectionReduction
open Ericksen.AppendixJ Matrix

/-- The lift is available on the actual generic slice. -/
example {K : Type} [Field K] [Algebra ℂ K] {Z : Ideal (MvPolynomial (Fin 17) ℂ)}
    [Z.IsPrime] {B : Matrix (Fin 17) (Fin 3) (MvPolynomial (Fin 17) ℂ)}
    {G : GenericSlice K Z} (A : ConeDifferential Z B)
    (gen : PolynomialFractions G.φ) (cover : CoversPuncture Z) :
    ∃ π : BracketProjection G A.dim, FiniteConeProjection Z π.f ∧
      ∀ j, FiniteChartProjection G π.f j := by
  obtain ⟨π⟩ := finite_bracket_projection A gen cover
  exact ⟨π.toBracketProjection,π.cone,π.affine⟩

/-- A repeated row vanishes even if the coordinates are arbitrary. -/
example (v : Fin 17 → Fin 3 → ℂ) :
    wedgeValue v ![4,7,4] = 0 := by
  apply wedge_repeat
  intro h
  exact (by decide : (0 : Fin 3) ≠ 2) (h (by rfl))

/-- A nontrivial pivot and high powers away from infinity. -/
example (t : Fin 2 → ℂ) (ht : ∀ i, t i ≠ 0) :
    overlapProduct t 1 1 / overlapProduct t 1 0 ^ 7 ∈ affineVolumes t 0 :=
  divide_ordinary ht (by decide : (1 : Fin 3) ≠ 0) 7 (ordinary_unit _ _)

/-- At the pivot the shift changes no coefficient, even with a pole. -/
example (t : Fin 3 → ℂ) (ht : ∀ i, t i ≠ 0) (n : Fin 4 → ℤ) :
    chartMonomial t 2 (fun i => (if i = 2 then -4 else 0) + n i) = chartMonomial t 2 n := by
  rw [← chartMonomial_step ht,chartRatio_self ht,one_zpow,one_mul]

/-- The same multiplier away from f cancels both copies of f. -/
example {E : Type} [Field E] [Algebra ℂ E] (T : Subalgebra ℂ E) {f a : T}
    (hf : Prime f) (ha : ¬ f ∣ a) (u : E) (hu : (f : E)^2 * u ∈ T)
    (hv : (a : E)*u ∈ T) : u ∈ T := by
  refine cancel_prime_factor T hf ha u ?_ hv
  apply cancel_prime_factor T hf ha
  · rwa [← mul_assoc,← pow_two]
  · rw [mul_left_comm]
    exact T.mul_mem f.property hv

#print axioms finite_bracket_projection
#print axioms FiniteBracketMap.scalar_trace
#print axioms SliceFrames.overlap_volume
#print axioms PolePlan.iff_duality
#print axioms SliceFrames.trace_reduction
#print axioms TraceReduction.invariants
