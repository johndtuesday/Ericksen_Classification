import AppendixJ.LocalWedgeClear
import AppendixJ.ProjectionBasis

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

/-- The denominator ideal of a rational volume in a fixed affine chart. -/
noncomputable def volumeDenominators (ψ : P →ₐ[ℂ] K) (Δ : Fin m → Derivation ℂ K K) (u : K) : Ideal P where
  carrier := {b | ψ b * u ∈ wedgeModule ψ.range.toSubring (coordinateRows ψ Δ)}
  zero_mem' := by
    change ψ 0 * u ∈ wedgeModule _ _
    rw [map_zero,zero_mul]
    exact Submodule.zero_mem _
  add_mem' := by
    intro a b ha hb
    change ψ (a+b) * u ∈ wedgeModule _ _
    rw [map_add,add_mul]
    exact Submodule.add_mem _ ha hb
  smul_mem' := by
    intro a b hb
    change ψ (a*b) * u ∈ wedgeModule _ _
    rw [map_mul,mul_assoc]
    exact Submodule.smul_mem _ (⟨ψ a,a,rfl⟩ : ψ.range.toSubring) hb

theorem volume_kernel (ψ : P →ₐ[ℂ] K) (Δ : Fin m → Derivation ℂ K K) (u : K)
    (g : P) (e : ψ g = 0) : g ∈ volumeDenominators ψ Δ u := by
  change ψ g * u ∈ wedgeModule _ _
  rw [e,zero_mul]
  exact Submodule.zero_mem _

theorem GenericSlice.open_of_value (G : GenericSlice K Z) {f : P} (wt : BracketSection f)
    (y : ProjectiveReading Z) (nz : eval y.x f ≠ 0) :
    (G.φ (X y.q))⁻¹ * G.φ f ∈ G.ring y.q y.x ∧
      ((G.φ (X y.q))⁻¹ * G.φ f)⁻¹ ∈ G.ring y.q y.x := by
  let T := G.regular y.slice
  have val : T.ρ (T.ψ f) = eval y.x f := DFunLike.congr_fun T.residue f
  obtain ⟨v,hv⟩ := (T.units _ (val.symm ▸ nz)).exists_right_inv
  rw [← wt G.φ]
  have a : orbitEval G.φ (G.φ (X y.q))⁻¹ f * (v : K) = 1 := congrArg Subtype.val hv
  rw [inv_eq_of_mul_eq_one_right a]
  exact ⟨(T.ψ f).property,v.property⟩

theorem GenericSlice.unit_value (G : GenericSlice K Z) {f : P} (wt : BracketSection f)
    (x : Fin 17 → ℂ) (hx : eval x f = 1)
    (y : ProjectiveReading Z) (u : ℂˣ) (e : y.x = scale cylinderWeight u x)
    (g : P) (ng : G.sectionMap (G.φ f) g ≠ 0)
    (ig : (G.sectionMap (G.φ f) g)⁻¹ ∈ G.ring y.q y.x) : eval x g ≠ 0 := by
  obtain ⟨_,_,ev⟩ := G.section_evaluation wt x hx y u e
  obtain ⟨b,hb,eb⟩ := ev g
  let c : G.ring y.q y.x := ⟨_,ig⟩
  have prod : b * c = 1 := Subtype.ext (show (b : K) * (G.sectionMap (G.φ f) g)⁻¹ = 1 by
    rw [hb,mul_inv_cancel₀ ng])
  have bad := congrArg (G.regular y.slice).ρ prod
  intro zero
  rw [map_mul,eb,zero,zero_mul,map_one] at bad
  exact zero_ne_one bad

end Ericksen.AppendixJ
