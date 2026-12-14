import AppendixJ.ProjectionCharts

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 240000
namespace Ericksen.AppendixJ
open MvPolynomial
local notation "P" => MvPolynomial (Fin 17) ℂ
variable {K : Type} [Field K] [Algebra ℂ K] {Z : Ideal P} {m n : ℕ}

open scoped IntermediateField.algebraAdjoinAdjoin

/-- Multiplication by a nonzero denominator preserves the span and
is injective, hence surjective on this finite-dimensional space. -/
theorem span_fraction_field {E : Type} [Field E] [Algebra E K]
    (φ : P →ₐ[ℂ] K) (gen : PolynomialFractions φ)
    (fg : (Submodule.span E (Set.range φ)).FG) : Submodule.span E (Set.range φ) = ⊤ := by
  let W := Submodule.span E (Set.range φ)
  letI : FiniteDimensional E W := Module.Finite.iff_fg.mpr fg
  have mem (a : P) : φ a ∈ W := Submodule.subset_span (Set.mem_range_self _)
  have all (z : K) : z ∈ W := by
    obtain ⟨a,b,nb,e⟩ := gen z
    let L := LinearMap.mulLeft E (φ b)
    have closed : W ≤ W.comap L := by
      apply Submodule.span_le.mpr
      rintro _ ⟨p,rfl⟩
      change φ b * φ p ∈ W
      rw [← map_mul]
      exact mem _
    let B : W →ₗ[E] W := L.restrict (fun _ h => closed h)
    have inj : Function.Injective B := by
      intro x y h
      exact Subtype.ext (mul_left_cancel₀ nb (congrArg Subtype.val h))
    obtain ⟨x,hx⟩ := LinearMap.surjective_of_injective inj ⟨_,mem a⟩
    have eq : φ b * (x : K) = φ a := congrArg Subtype.val hx
    rw [← e,mul_comm z] at eq
    exact (mul_left_cancel₀ nb eq) ▸ x.property
  exact top_unique fun z _ => all z

theorem finite_fraction_field {E : Type} [Field E] [Algebra E K]
    (φ : P →ₐ[ℂ] K) (gen : PolynomialFractions φ)
    (fg : (Submodule.span E (Set.range φ)).FG) : FiniteDimensional E K := by
  exact ⟨(span_fraction_field φ gen fg) ▸ fg⟩

noncomputable def sectionRatios (G : GenericSlice K Z) (f : Fin (m+1) → P) (i : Fin m) : K :=
  G.φ (f i.succ) / G.φ (f 0)

variable (G : GenericSlice K Z) {f : Fin (m+1) → P}

theorem normalized_over_ratios (sys : BracketSystem Z f) (nz : G.φ (f 0) ≠ 0)
    (j : Fin (m+1)) :
    G.normalizedMap f 0 (f j) ∈ IntermediateField.adjoin ℂ (Set.range (sectionRatios G f)) := by
  rw [G.section_ratio sys]
  cases j using Fin.cases with
  | zero => rw [div_self nz]; exact one_mem _
  | succ i => exact IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self i)

theorem ratios_finite (gen : PolynomialFractions G.φ)
    (sys : BracketSystem Z f) (nz : G.φ (f 0) ≠ 0) :
    FiniteDimensional (IntermediateField.adjoin ℂ (Set.range (sectionRatios G f))) K := by
  let E := IntermediateField.adjoin ℂ (Set.range (sectionRatios G f))
  let ψ := G.normalizedMap f 0
  have co (i) : ∃ t : E, algebraMap E K t = ψ (f i) :=
    ⟨⟨_,normalized_over_ratios G sys nz i⟩,rfl⟩
  exact finite_fraction_field ψ (G.normalized_fractions gen 0 nz)
    (BracketSystem.finite_span ψ sys co G.gradedCone (G.normalized_hit _ nz))

/-- A generating algebraic extension with exactly m parameters
forces all m ratios to be algebraically independent. -/
theorem ratios_basis (gen : PolynomialFractions G.φ) (dim : Algebra.trdeg ℂ K = m)
    (sys : BracketSystem Z f) (nz : G.φ (f 0) ≠ 0) :
    IsTranscendenceBasis ℂ (sectionRatios G f) := by
  let E := IntermediateField.adjoin ℂ (Set.range (sectionRatios G f))
  letI : FiniteDimensional E K := ratios_finite G gen sys nz
  letI : Algebra.IsAlgebraic (Algebra.adjoin ℂ (Set.range (sectionRatios G f))) K :=
    Algebra.IsAlgebraic.trans _ E _
  apply Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite
  simp [dim]

end Ericksen.AppendixJ
