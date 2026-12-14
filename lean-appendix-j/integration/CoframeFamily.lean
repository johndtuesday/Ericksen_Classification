import CoframeQuotient
import InvariantScaling

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000
namespace Ericksen.AppendixJ.Integration
open Ericksen Local Frame Plane Compatibility MvPolynomial

variable {d : V} {I : Ideal StateRing}
local notation "Q" => StateRing ⧸ I

variable {P : Ideal (StateRing ⧸ I)}

theorem family_contains_component_ideal (I : Ideal StateRing) (P : Ideal (StateRing ⧸ I)) :
    I ≤ P.comap (Ideal.Quotient.mk I) := by
  intro p hp
  change Ideal.Quotient.mk I p ∈ P
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr hp]
  exact P.zero_mem

theorem family_character {x : Fin 17 → ℂ} (hx : x ∈ zeroLocus (P.comap (Ideal.Quotient.mk I))) :
    ∃ χ : Q →ₐ[ℂ] ℂ, P ≤ RingHom.ker χ ∧
      ∀ p, χ (Ideal.Quotient.mkₐ ℂ I p) = eval x p := by
  have hit := zeroLocus_anti_mono (family_contains_component_ideal I P) hx
  refine ⟨pointEvaluation I x hit,?_,fun _ => rfl⟩
  intro q hq
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective q
  exact hx p hq

variable (component : I ∈ (paperIdeal d).minimalPrimes)
include component

theorem family_nonvertex (spec : Spectrum d) {x : Fin 17 → ℂ}
    (hx : x ∈ zeroLocus (P.comap (Ideal.Quotient.mk I))) (nx : x ≠ 0)
    (χ : Q →ₐ[ℂ] ℂ) (ev : ∀ p, χ (Ideal.Quotient.mkₐ ℂ I p) = eval x p) :
    ∃ j, χ (bracketClass I j) ≠ 0 := by
  have hit := zeroLocus_anti_mono (component.1.2.trans (family_contains_component_ideal I P)) hx
  obtain ⟨j,nz⟩ := exists_bracket_pivot spec hit nx
  refine ⟨j,?_⟩
  change χ (Ideal.Quotient.mkₐ ℂ I (X (into17 (into15 j)))) ≠ 0
  rwa [ev,eval_X]

/-- Constant ranks for the actual polynomial matrices at closed points
of any punctured minimal family, including singular points. -/
theorem coframe_fixed_ranks (spec : Spectrum d)
    (family : PuncturedMinimal (liftedField component) (bracketClass I) P) :
    FixedRanks (P.comap (Ideal.Quotient.mk I)) (circuitColumns d) := by
  intro x hx nx y hy ny
  obtain ⟨χ,p,e⟩ := family_character hx
  obtain ⟨ψ,q,f⟩ := family_character hy
  have a := family_nonvertex component spec hx nx χ e
  have b := family_nonvertex component spec hy ny ψ f
  obtain ⟨u,v⟩ := component_matrix_at component χ e
  obtain ⟨w,z⟩ := component_matrix_at component ψ f
  constructor
  · rw [← w,← u]
    exact rank_constant_of_stable_minors _ _ family _
      (fun k i _ hm => spatial_minor_differential component i k hm) ψ χ q p b a
  · rw [← z,← v]
    exact rank_constant_of_stable_minors _ _ family _
      (fun k i _ hm => augmented_minor_differential component i k hm) ψ χ q p b a

theorem coframe_minimal_family (spec : Spectrum d) (large : 3 < ringKrullDim Q) :
    ∃ P : Ideal Q, PuncturedMinimal (liftedField component) (bracketClass I) P ∧
      FixedRanks (P.comap (Ideal.Quotient.mk I)) (circuitColumns d) ∧
      (∃ x ∈ zeroLocus (P.comap (Ideal.Quotient.mk I)), x ≠ 0) ∧
      ∀ t : ℂˣ, ∀ x ∈ zeroLocus (P.comap (Ideal.Quotient.mk I)),
        scale cylinderWeight t x ∈ zeroLocus (P.comap (Ideal.Quotient.mk I)) := by
  obtain ⟨x,hx,nx⟩ := positive_component_has_nonvertex component.1.1
    ((show (0 : WithBot ℕ∞) < 3 by norm_num).trans large)
  obtain ⟨P,fam,⟨y,hy,ev,j,nj⟩,_⟩ := component_minimal_family_ranks component spec hx nx
  refine ⟨P,fam,coframe_fixed_ranks component spec fam,⟨y,?_,?_⟩,
    minimal_family_scale_closed component fam⟩
  · exact fun p hp => ev (show Ideal.Quotient.mk I p ∈ P from hp)
  · exact fun e => nj (congrFun e _)

end Ericksen.AppendixJ.Integration
