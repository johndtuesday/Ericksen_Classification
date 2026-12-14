import AppendixJ.ConeDimension
import AppendixJ.GlobalRegularity

set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 220000
namespace Ericksen.AppendixJ
open Matrix MvPolynomial Algebra
local notation "P" => MvPolynomial (Fin 17) ℂ
variable {K : Type} [Field K] [Algebra ℂ K] {Z : Ideal P}
  {B : Matrix (Fin 17) (Fin 3) P} (G : GenericSlice K Z)
  {x : Fin 17 → ℂ} {q : Fin 17} (y : OnSlice Z (eval x) q)

/-- A nonempty bracket chart has the same function field. The inverse
change of scale is read off at the original pivot. -/
noncomputable def GenericSlice.switchPivot (y : OnSlice Z (eval x) q) : GenericSlice K Z where
  φ := orbitEval G.φ (G.φ (X q))⁻¹
  p := q
  point := (G.regular y).point
  dense f := by
    rw [G.dense]
    constructor
    · intro h u nz
      rw [orbit_comp]
      exact h _ (mul_ne_zero nz (inv_ne_zero (G.survives y)))
    · intro h u nz
      have e := h (u * G.φ (X q)) (mul_ne_zero nz (G.survives y))
      rwa [orbit_comp,mul_inv_cancel_right₀ (G.survives y)] at e

theorem GenericSlice.chart_fractions (gen : PolynomialFractions G.φ) :
    PolynomialFractions (G.switchPivot y).φ := by
  intro z
  let u := (G.φ (X q))⁻¹
  have nz := inv_ne_zero (G.survives y)
  have piv : orbitEval G.φ u (X G.p) = u := by
    rw [orbit_variable,G.point.weight,pow_one,show G.φ (X G.p) = 1 from G.point.one,mul_one]
  obtain ⟨a,b,h,e⟩ := gen z
  obtain ⟨m,f,_,_,hf⟩ := homogeneous_lift_of_direction 0 G rfl a
  obtain ⟨n,g,_,_,hg⟩ := homogeneous_lift_of_direction 0 G rfl b
  refine ⟨X G.p ^ n * f,X G.p ^ m * g,?_,?_⟩
  · change orbitEval G.φ u _ ≠ 0
    rw [map_mul,map_pow,piv,hg]
    exact mul_ne_zero (pow_ne_zero _ nz) (mul_ne_zero (pow_ne_zero _ nz) h)
  · change z * orbitEval G.φ u _ = orbitEval G.φ u _
    rw [map_mul,map_pow,piv,hg,map_mul,map_pow,piv,hf,← e]
    ring

/-- Transfer a finite coordinate basis through the injective map out
of the affine quotient, retaining the numerical equality on both sides. -/
theorem quotient_reading_count (φ : P →ₐ[ℂ] K) (eq : RingHom.ker φ.toRingHom = Z)
    {m : ℕ} {s : Fin m → Fin 17}
    (basis : IsTranscendenceBasis ℂ (fun i => φ (X (s i)))) :
    trdeg ℂ (P ⧸ Z) = m := by
  let χ := Ideal.Quotient.liftₐ Z φ (fun _ h => eq.ge h)
  have inj : Function.Injective χ := by
    rw [injective_iff_map_eq_zero]
    intro a
    obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective a
    intro h
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (eq.le h)
  apply le_antisymm ((trdeg_le_of_injective χ inj).trans (reading_basis_count basis).le)
  have ind : AlgebraicIndependent ℂ (fun i => Ideal.Quotient.mk Z (X (s i))) :=
    AlgebraicIndependent.of_comp χ basis.1
  simpa using ind.cardinalMk_le_trdeg

variable (C : ConeDifferential Z B)

include y in
theorem chart_quotient_trdeg (gen : PolynomialFractions G.φ) :
    trdeg ℂ (P ⧸ RingHom.ker (G.localMap q)) = C.dim := by
  let H := G.switchPivot y
  obtain ⟨T⟩ := tangent_frame_exists C H.point
  exact quotient_reading_count H.φ rfl (s := T.s)
    (slice_transcendence_basis H C (G.chart_fractions y gen) T)

include G in
theorem cone_quotient_trdeg [Z.IsPrime] :
    trdeg ℂ (P ⧸ Z) = ↑(C.dim + 1 : ℕ) := by
  have eq := coneGeneric_kernel Z
  have nz : ∃ i, (coneGeneric Z).toRingHom (X i) ≠ 0 :=
    ⟨G.p,fun e => one_ne_zero (G.point.one.symm.trans (G.point.hit (eq.le e)))⟩
  obtain ⟨s,h⟩ := cone_transcendence_basis C _ (coneGeneric_fractions Z) eq
    (cone_tangent_count C G.point _ eq.ge nz)
  exact quotient_reading_count _ eq (s := s) h

end Ericksen.AppendixJ
