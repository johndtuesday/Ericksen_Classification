import AppendixJ.SliceCover
import AppendixJ.FractionResidue

set_option maxHeartbeats 1600000
namespace Ericksen.AppendixJ
open MvPolynomial
local notation "P" => MvPolynomial (Fin 17) ℂ
variable {K : Type*} [Field K] [Algebra ℂ K] {Z : Ideal P}

noncomputable def orbitEval (φ : P →ₐ[ℂ] K) (t : K) : P →ₐ[ℂ] K :=
  aeval (fun n => t ^ cylinderWeight n * φ (X n))

theorem orbit_variable (φ : P →ₐ[ℂ] K) (t : K) (i : Fin 17) :
    orbitEval φ t (X i) = t ^ cylinderWeight i * φ (X i) := by simp [orbitEval]

theorem orbit_comp (φ : P →ₐ[ℂ] K) (s t : K) :
    orbitEval (orbitEval φ s) t = orbitEval φ (t*s) := by
  ext i
  simp only [orbit_variable,mul_pow,mul_assoc]

theorem orbit_one (φ : P →ₐ[ℂ] K) : orbitEval φ 1 = φ := by
  ext i
  simp [orbit_variable]

/-- Genericity on a normalized section is expressed by testing the
whole scale orbit. The section itself has the extra equation X p = 1. -/
structure GenericSlice (K : Type*) [Field K] [Algebra ℂ K] (Z : Ideal P) where
  φ : P →ₐ[ℂ] K
  p : Fin 17
  point : OnSlice Z φ.toRingHom p
  dense : ∀ f : P, f ∈ Z ↔ ∀ u : K, u ≠ 0 → orbitEval φ u f = 0

variable (G : GenericSlice K Z) {x : Fin 17 → ℂ} {q : Fin 17}
  (y : OnSlice Z (eval x) q)
include y in
theorem GenericSlice.survives : G.φ (X q) ≠ 0 := by
  intro zero
  have h : X q ∈ Z := (G.dense _).2 (fun u _ => by rw [orbit_variable,zero,mul_zero])
  exact one_ne_zero (y.one.symm.trans (y.hit h))

include y in
/-- Clear the denominator of a polynomial on the q-slice by a single
power of X q. This also handles sums of different weighted degrees. -/
theorem GenericSlice.clear_denominator (f : P) :
    ∃ (n : ℕ) (h : P), eval x h = eval x f ∧ ∀ u : K,
      orbitEval G.φ u h = (u * G.φ (X q)) ^ n * orbitEval G.φ (G.φ (X q))⁻¹ f := by
  have bracket (u : K) : orbitEval G.φ u (X q) = u * G.φ (X q) := by
    rw [orbit_variable,y.weight,pow_one]
  induction f using MvPolynomial.induction_on with
  | C c => exact ⟨0,C c,rfl,fun u => by simp [orbitEval]⟩
  | add f g hf hg =>
    obtain ⟨m,h,a,b⟩ := hf
    obtain ⟨n,k,c,d⟩ := hg
    refine ⟨m+n,h * X q ^ n + k * X q ^ m,by simp [y.one,a,c],fun u => ?_⟩
    rw [map_add,map_mul,map_mul,map_pow,map_pow,bracket,b,d,map_add,pow_add]
    ring
  | mul_X f i hf =>
    obtain ⟨m,h,a,b⟩ := hf
    refine ⟨m+cylinderWeight i,h*X i,by rw [map_mul,a,map_mul],fun u => ?_⟩
    rw [map_mul,b,orbit_variable,map_mul,orbit_variable,pow_add,mul_pow,inv_pow]
    have nz := pow_ne_zero (cylinderWeight i) (G.survives y)
    field_simp
    rw [mul_pow]
    ring

include y in
theorem GenericSlice.specialization :
    RingHom.ker (orbitEval G.φ (G.φ (X q))⁻¹) ≤ RingHom.ker (eval x) := by
  intro f hf
  obtain ⟨n,h,a,b⟩ := G.clear_denominator y f
  have van : orbitEval G.φ (G.φ (X q))⁻¹ f = 0 := hf
  have mem := (G.dense h).2 (fun u _ => by rw [b,van,mul_zero])
  exact RingHom.mem_ker.mpr (a.symm.trans (y.hit mem))

noncomputable def GenericSlice.localMap (q : Fin 17) : P →+* K :=
  (orbitEval G.φ (G.φ (X q))⁻¹).toRingHom

noncomputable def GenericSlice.ring (q : Fin 17) (x : Fin 17 → ℂ) : Subring K :=
  fractionRingAt (G.localMap q) (eval x)

noncomputable def GenericSlice.regular (y : OnSlice Z (eval x) q) :
    RegularSlice Z (G.ring q x) q where
  ψ := localPolynomial (G.localMap q) (eval x)
  ρ := fractionResidue (G.specialization y)
  units := residue_units (G.specialization y)
  x := x
  residue := residue_polynomial (G.specialization y)
  point := by
    change OnSlice Z (G.localMap q) q
    refine ⟨fun f hf => (G.dense f).1 hf _ (inv_ne_zero (G.survives y)),y.weight,?_⟩
    change orbitEval G.φ (G.φ (X q))⁻¹ (X q) = 1
    rw [orbit_variable,y.weight,pow_one,inv_mul_cancel₀ (G.survives y)]

end Ericksen.AppendixJ
