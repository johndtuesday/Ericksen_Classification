import AppendixJ.TraceSpecialization

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
namespace Ericksen.AppendixJ
variable {R E K F : Type} [CommRing R] [Field E] [Field K] [Field F]
  [Algebra R E] [Algebra E K] [Algebra R K] [IsScalarTower R E K]
  [Algebra E F] [Algebra R F] [IsScalarTower R E F]

variable [IsFractionRing R E] [FiniteDimensional E K] [Algebra.IsSeparable E K]

theorem closure_base_nonzero (E K : Type) [Field E] [Field K]
    [Algebra R E] [IsFractionRing R E] [Algebra E K] [Algebra R K] [IsScalarTower R E K]
    {f : R} (hf : f ≠ 0) : algebraMap R (integralClosure R K) f ≠ 0 := by
  intro h
  have e : algebraMap R K f = 0 := congrArg Subtype.val h
  rw [IsScalarTower.algebraMap_apply R E K] at e
  exact hf ((map_eq_zero_iff _ (IsFractionRing.injective R E)).mp
    ((map_eq_zero_iff _ (algebraMap E K).injective).mp e))

/-- For a prime of the algebraic closure over the base prime, each
embedding pulls that prime back to one of the source branches. -/
theorem trace_at_place (F : Type) [Field F] [Algebra E F] [IsAlgClosed F]
    [Algebra R F] [IsScalarTower R E F] [Ring.DimensionLEOne (integralClosure R K)]
    (H : Ideal (integralClosure R F)) [H.IsPrime] {f : R} (nf : f ≠ 0)
    (hf : algebraMap R (integralClosure R F) f ∈ H) (x : K)
    (h : ∀ P : Ideal (integralClosure R K), P.IsMaximal →
      algebraMap R (integralClosure R K) f ∈ P → VanishesAbove P x) :
    VanishesAbove H (algebraMap E F (Algebra.trace E K x)) := by
  rw [trace_eq_sum_embeddings]
  apply vanishes_sum
  intro σ
  let P := H.comap (integralEmbedding σ)
  have hp : algebraMap R (integralClosure R K) f ∈ P := by
    change integralEmbedding σ _ ∈ H
    rwa [integralEmbedding_base]
  have ne : P ≠ ⊥ := fun e => closure_base_nonzero E K nf
    (show algebraMap R (integralClosure R K) f ∈ (⊥ : Ideal (integralClosure R K)) from e ▸ hp)
  exact vanishes_embedding σ H (h P ((Ideal.comap_isPrime _ _).isMaximal ne) hp)

/-- A trace vanishing at every branch contracts to the base prime,
even if we first multiply by a scalar and only then get an element of R. -/
theorem trace_contract [Ring.DimensionLEOne (integralClosure R K)]
    (J : Ideal R) [J.IsPrime] {f : R} (nf : f ≠ 0) (hf : f ∈ J) (x : K)
    (h : ∀ P : Ideal (integralClosure R K), P.IsMaximal →
      algebraMap R (integralClosure R K) f ∈ P → VanishesAbove P x)
    {a b : R} (eq : algebraMap R E a * Algebra.trace E K x = algebraMap R E b) : b ∈ J := by
  let L := AlgebraicClosure E
  let C := integralClosure R L
  have ker : RingHom.ker (algebraMap R C) ≤ J := by
    intro r hr
    by_cases e : r = 0
    · rw [e]; exact J.zero_mem
    exact (closure_base_nonzero E L e hr).elim
  obtain ⟨H,inst,hc⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain J ker
  have mem : algebraMap R C f ∈ H := show f ∈ H.comap (algebraMap R C) from hc.symm ▸ hf
  have hv := trace_at_place (E := E) L H nf mem x h
  rw [← hc]
  apply vanishes_contract H (show Function.Injective (algebraMap C L) from Subtype.val_injective) _
    hv (a := algebraMap R C a)
  change algebraMap R L a * algebraMap E L (Algebra.trace E K x) = algebraMap R L b
  rw [IsScalarTower.algebraMap_apply R E L,← map_mul,eq,IsScalarTower.algebraMap_apply R E L]

end Ericksen.AppendixJ
