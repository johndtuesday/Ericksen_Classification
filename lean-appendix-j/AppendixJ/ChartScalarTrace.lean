import AppendixJ.ChartParameters

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 240000
namespace Ericksen.AppendixJ
open MvPolynomial
local notation "P" => MvPolynomial (Fin 17) ℂ
variable {K : Type} [Field K] [Algebra ℂ K] {Z : Ideal P} {m n : ℕ}

open Matrix
local notation "I" => Fin m
local notation "J" => Fin (m+1)

variable {G : GenericSlice K Z} (π : FiniteBracketMap G m)

/-- Finiteness gives an integral equation for every scalar in the
source chart, with coefficients in the target polynomial ring. -/
theorem integral_normalized_map {T : Type} [CommRing T] [Algebra ℂ T] [Algebra T K]
    [IsScalarTower ℂ T K] (p : J) (coeffs : ∀ i : J, ∃ r : T,
      algebraMap T K r = G.normalizedMap π.f p (π.f i)) {a : K}
    (ha : a ∈ (G.normalizedMap π.f p).range) : IsIntegral T a := by
  let ψ := G.normalizedMap π.f p
  let W := Submodule.span T (Set.range ψ)
  have fg : W.FG := BracketSystem.finite_span ψ π.system coeffs G.gradedCone
    (G.normalized_hit _ (π.nz p))
  have mem (b : P) : ψ b ∈ W := Submodule.subset_span (Set.mem_range_self b)
  have ne : W ≠ ⊥ := by
    intro h
    have one := mem 1
    rw [map_one,h,Submodule.mem_bot] at one
    exact one_ne_zero one
  apply isIntegral_of_smul_mem_submodule W ne fg
  obtain ⟨g,rfl⟩ := ha
  intro b hb
  induction hb using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨f,rfl⟩ := hx
    change ψ g * ψ f ∈ W
    rw [← map_mul]; exact mem _
  | zero => rw [smul_zero]; exact W.zero_mem
  | add x y _ _ hx hy => rw [smul_add]; exact W.add_mem hx hy
  | smul r x _ hx => rw [smul_comm]; exact W.smul_mem r hx

theorem FiniteBracketMap.scalar_trace (p : J) {a : K}
    (ha : a ∈ (G.normalizedMap π.f p).range) :
    Algebra.trace π.E K a ∈ chartBase π.t p := by
  let T := chartBase π.t p
  letI := π.finite
  letI : Algebra T K := Algebra.compHom K (algebraMap T π.E)
  letI : IsScalarTower T π.E K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower ℂ T K := IsScalarTower.of_algebraMap_eq fun c =>
    IsScalarTower.algebraMap_apply ℂ π.E K c
  letI : IsFractionRing T π.E := chartBase_fractions π.independent.ne_zero π.generate p
  letI : IsIntegrallyClosed T := chartBase_closed π.independent π.generate p
  have coeffs (i : J) : ∃ r : T, algebraMap T K r = G.normalizedMap π.f p (π.f i) :=
    ⟨⟨_,chartRatio_mem π.independent.ne_zero p i⟩,π.ratio_image p i⟩
  have h : IsIntegral T (Algebra.trace π.E K a) :=
    Algebra.isIntegral_trace (integral_normalized_map π p coeffs ha)
  obtain ⟨b,hb⟩ := IsIntegrallyClosed.isIntegral_iff.mp h
  exact hb ▸ b.property

/-- Membership in the trace dual of the normalized chart ring. -/
def FiniteBracketMap.traceDual (p : J) : Set K :=
  {z | ∀ b ∈ (G.normalizedMap π.f p).range, Algebra.trace π.E K (b*z) ∈ chartBase π.t p}

theorem FiniteBracketMap.ring_in_dual (p : J) :
    ((G.normalizedMap π.f p).range : Set K) ⊆ π.traceDual p :=
  fun _ ha _ hb => π.scalar_trace p (Subalgebra.mul_mem _ hb ha)

end Ericksen.AppendixJ
