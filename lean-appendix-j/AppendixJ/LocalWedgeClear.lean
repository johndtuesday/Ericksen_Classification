import AppendixJ.CoordinateVolumes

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

variable (ψ : P →ₐ[ℂ] K) (Δ : Fin m → Derivation ℂ K K)
  (O : Subring K) (frac : ∀ a ∈ O, ∃ d : ψ.range.toSubring,
    (d : K) ≠ 0 ∧ (d : K)⁻¹ ∈ O ∧ (d : K)*a ∈ ψ.range)
include frac

/-- A single local frame admits separate denominators at its rows.
Their product clears the whole wedge without any independence condition
on the seventeen global coordinate differentials. -/
theorem clear_frame_rows (M : Matrix I I K)
    (coords : ∀ i, ∃ a ∈ O, M i = differentialRow Δ a) :
    ∃ d : ψ.range.toSubring, (d : K) ≠ 0 ∧ (d : K)⁻¹ ∈ O ∧
      (d : K) * M.det ∈ wedgeModule ψ.range.toSubring (coordinateRows ψ Δ) := by
  choose a he using coords
  choose b hb using fun i => frac (a i) (he i).1
  let c : I → ψ.range.toSubring := fun i => b i * b i
  have rows (i : I) : (c i : K) • M i ∈ polynomialRows ψ Δ := by
    rw [(he i).2]
    exact fraction_differential ψ Δ (b i).property (hb i).2.2
  let D : Matrix I I K := Matrix.of fun i => (c i : K) • M i
  have det : D.det = (∏ i, (c i : K)) * M.det :=
    det_mul_column (fun i => (c i : K)) M
  have mem : D.det ∈ wedgeModule ψ.range.toSubring (coordinateRows ψ Δ) :=
    wedge_mem D rows
  rw [det] at mem
  have prod : ((∏ i, c i : ψ.range.toSubring) : K) = ∏ i, (c i : K) :=
    map_prod ψ.range.toSubring.subtype c Finset.univ
  refine ⟨∏ i, c i,?_,?_,?_⟩
  · rw [prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => mul_ne_zero (hb i).1 (hb i).1
  · rw [prod,← Finset.prod_inv_distrib]
    apply O.prod_mem
    intro i _
    change ((b i : K) * (b i : K))⁻¹ ∈ O
    rw [mul_inv]
    exact O.mul_mem (hb i).2.1 (hb i).2.1
  · rwa [prod]

theorem clear_local_volume (M : Matrix I I K) (basis : IsUnit M)
    (coords : ∀ i, ∃ a ∈ O, M i = differentialRow Δ a)
    (u : K) (reg : u * M⁻¹.det ∈ O) :
    ∃ d : ψ.range.toSubring, (d : K) ≠ 0 ∧ (d : K)⁻¹ ∈ O ∧
      (d : K) * u ∈ wedgeModule ψ.range.toSubring (coordinateRows ψ Δ) := by
  obtain ⟨b,nb,ib,hb⟩ := clear_frame_rows ψ Δ O frac M coords
  obtain ⟨c,nc,ic,hc⟩ := frac _ reg
  refine ⟨c*b,mul_ne_zero nc nb,?_,?_⟩
  · rw [Subring.coe_mul,mul_inv]
    exact O.mul_mem ic ib
  let a : ψ.range.toSubring := ⟨_,hc⟩
  have mem := (wedgeModule ψ.range.toSubring (coordinateRows ψ Δ)).smul_mem a hb
  change (c : K) * (u * M⁻¹.det) * ((b : K) * M.det) ∈ _ at mem
  have one : M⁻¹.det * M.det = 1 := by
    rw [← det_mul,nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp basis),det_one]
  rw [Subring.coe_mul,show (c : K) * b * u =
      c * (u * M⁻¹.det) * ((b : K) * M.det) by
        calc
          _ = (c : K) * b * u * (M⁻¹.det * M.det) := by rw [one,mul_one]
          _ = _ := by ring]
  exact mem

end Ericksen.AppendixJ
