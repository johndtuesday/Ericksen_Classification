import AppendixJ.IndependentReadings
import AppendixJ.SliceDirections

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
namespace Ericksen.AppendixJ
open MvPolynomial Algebra Matrix
open scoped IntermediateField.algebraAdjoinAdjoin
local notation "P" => MvPolynomial (Fin 17) ℂ
variable {K : Type} [Field K] [Algebra ℂ K] {Z : Ideal P}
  {B : Matrix (Fin 17) (Fin 3) P} {m : ℕ}

/-- After fixing the chosen readings, a scalar derivation would give
a tangent vector invisible to them. In characteristic zero their
separation property therefore implies algebraicity. -/
theorem separating_axes_algebraic (φ : P →ₐ[ℂ] K) (gen : PolynomialFractions φ)
    (C : ConeDifferential Z B) (hit : Z ≤ RingHom.ker φ.toRingHom) (s : Fin m → Fin 17)
    (sep : ∀ v, C.jac φ.toRingHom *ᵥ v = 0 → (∀ j, φ (X j) = 1 → v j = 0) →
      (∀ i, v (s i) = 0) → v = 0) :
    Algebra.IsAlgebraic (Algebra.adjoin ℂ (Set.range fun i => φ (X (s i)))) K := by
  let t := Set.range fun i => φ (X (s i))
  let L := IntermediateField.adjoin ℂ t
  haveI : EssFiniteType ℂ K := gen.essential
  letI : EssFiniteType L K := EssFiniteType.of_comp ℂ L K
  haveI : FormallyUnramified L K := by
    apply unramified_of_scalar_derivations
    intro D
    apply gen.derivation_zero D
    have e : aeval (R := ℂ) (fun i => φ (X i)) = φ := by ext; simp
    have tan : C.jac φ.toRingHom *ᵥ (fun j => D (φ (X j))) = 0 := by
      funext i
      have h := differentiate_readings D (fun n => φ (X n)) (C.f i)
      have z : φ (C.f i) = 0 := hit (C.generates.le (Ideal.subset_span (Set.mem_range_self i)))
      rw [e,z,map_zero] at h
      exact h.symm
    have van := sep _ tan (fun j ej => by rw [ej,Derivation.map_one_eq_zero])
      (fun i => D.map_algebraMap (⟨_,IntermediateField.subset_adjoin ℂ t ⟨i,rfl⟩⟩ : L))
    exact fun j => congrFun van j
  haveI : Algebra.IsSeparable L K := FormallyUnramified.isSeparable L K
  exact Algebra.IsAlgebraic.trans _ L _

theorem reading_basis_count {x : Fin m → K} (basis : IsTranscendenceBasis ℂ x) :
    trdeg ℂ K = m := by
  apply le_antisymm
  · haveI := basis.isAlgebraic
    exact (Algebra.IsAlgebraic.trdeg_le_cardinalMk ℂ (Set.range x)).trans
      (by simpa using Cardinal.mk_range_le (f := x))
  · simpa using basis.1.cardinalMk_le_trdeg

variable (G : GenericSlice K Z) (C : ConeDifferential Z B)
  (gen : PolynomialFractions G.φ) (T : TangentFrame C G.φ.toRingHom G.p)

include gen in
theorem slice_transcendence_basis :
    IsTranscendenceBasis ℂ (fun i => G.φ (X (T.s i))) := by
  obtain ⟨D,h⟩ := slice_basis_derivations G C gen T
  refine isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic.mpr
    ⟨independent_of_dual_derivations _ D (fun i j => (h i _).trans (T.dual j i)),?_⟩
  exact separating_axes_algebraic G.φ gen C G.point.hit T.s
    (fun v tan one => T.sep v tan (one _ G.point.one))

include G gen in
theorem slice_trdeg : trdeg ℂ K = C.dim := by
  obtain ⟨T⟩ := tangent_frame_exists C G.point
  exact reading_basis_count (slice_transcendence_basis G C gen T)

end Ericksen.AppendixJ
