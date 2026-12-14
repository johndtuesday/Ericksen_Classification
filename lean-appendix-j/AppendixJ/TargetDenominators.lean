import AppendixJ.DualVolumes

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 240000
namespace Ericksen.AppendixJ
open MvPolynomial
local notation "P" => MvPolynomial (Fin 17) ℂ
variable {K : Type} [Field K] [Algebra ℂ K] {Z : Ideal P} {m n : ℕ}

open Matrix
local notation "I" => Fin m
local notation "J" => Fin (m+1)
local notation "W" => (Fin m → K)
variable {G : GenericSlice K Z} (π : FiniteBracketMap G m)
  {S : ScaleAtlas K (ProjectiveReading Z) m} (C : ScaleCharts S)

theorem FiniteBracketMap.base_maps (p : J) {b : π.E} (h : b ∈ chartBase π.t p) :
    algebraMap π.E K b ∈ (G.normalizedMap π.f p).range := by
  unfold chartBase at h
  induction h using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    exact ⟨_,(π.ratio_image p (p.succAbove i)).symm⟩
  | algebraMap c =>
    rw [← IsScalarTower.algebraMap_apply]
    exact Subalgebra.algebraMap_mem _ _
  | add x y _ _ hx hy => rw [map_add]; exact Subalgebra.add_mem _ hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact Subalgebra.mul_mem _ hx hy

/-- A rational function upstairs can be cleared by a polynomial
downstairs. No trace values enter the choice of denominator. -/
theorem FiniteBracketMap.target_denominator (gen : PolynomialFractions G.φ) (p : J) (v : K) :
    ∃ d : chartBase π.t p, d ≠ 0 ∧
      algebraMap π.E K (d : π.E) * v ∈ (G.normalizedMap π.f p).range := by
  let ψ := G.normalizedMap π.f p
  let T := chartBase π.t p
  letI := π.finite
  letI : IsFractionRing T π.E := chartBase_fractions π.independent.ne_zero π.generate p
  have fg : (Submodule.span π.E (Set.range ψ)).FG := Module.Finite.iff_fg.mp inferInstance
  have mem : v ∈ Submodule.span π.E (Set.range ψ) := by
    rw [span_fraction_field ψ (G.normalized_fractions gen _ (π.nz p)) fg]; trivial
  induction mem using Submodule.span_induction with
  | mem x hx =>
    refine ⟨1,one_ne_zero,?_⟩
    rw [Subalgebra.coe_one,map_one,one_mul]; exact hx
  | zero =>
    refine ⟨1,one_ne_zero,?_⟩
    rw [mul_zero]; exact zero_mem _
  | add x y _ _ hx hy =>
    obtain ⟨a,na,ha⟩ := hx
    obtain ⟨b,nb,hb⟩ := hy
    refine ⟨a*b,mul_ne_zero na nb,?_⟩
    rw [Subalgebra.coe_mul,map_mul,mul_add,mul_comm (algebraMap π.E K (a : π.E)),
      mul_assoc,mul_comm (algebraMap π.E K (b : π.E)) (algebraMap π.E K (a : π.E)),mul_assoc]
    exact ψ.range.add_mem (ψ.range.mul_mem (π.base_maps p b.property) ha)
      (ψ.range.mul_mem (π.base_maps p a.property) hb)
  | smul c x _ hx =>
    obtain ⟨a,na,ha⟩ := hx
    obtain ⟨b,d,nd,e⟩ := IsFractionRing.div_surjective (A := T) c
    have ne := mem_nonZeroDivisors_iff_ne_zero.mp nd
    have nz : (d : π.E) ≠ 0 := fun h => ne (Subtype.ext h)
    have eq : (d : π.E) * c = (b : π.E) := by
      rw [← e]; exact mul_div_cancel₀ _ nz
    refine ⟨d*a,mul_ne_zero ne na,?_⟩
    rw [Algebra.smul_def,Subalgebra.coe_mul,map_mul,← mul_assoc,← map_mul,← map_mul,
      mul_right_comm,eq,map_mul,mul_assoc]
    exact ψ.range.mul_mem (π.base_maps p b.property) ha

end Ericksen.AppendixJ
