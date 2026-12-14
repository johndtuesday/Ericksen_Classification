import AppendixJ.JacobianTransport
import AppendixJ.ScaleImmersion

set_option maxHeartbeats 1400000
namespace Ericksen.AppendixJ
open Matrix MvPolynomial
local notation "P" => MvPolynomial (Fin 17) ℂ
variable {K R : Type*} [Field K] [CommRing R] [Algebra ℂ R]
variable {Z : Ideal P} {B : Matrix (Fin 17) (Fin 3) P} {r : ℕ}

/-- The equations of the entire family, their common Jacobian rank,
and tangency of the four specified polynomial fields. -/
structure ConeDifferential (Z : Ideal P) (B : Matrix (Fin 17) (Fin 3) P) where
  count : ℕ
  f : Fin count → P
  generates : Ideal.span (Set.range f) = Z
  rank : ℕ
  fixed : ∀ x ∈ zeroLocus Z, x ≠ 0 → ((relationRows f).map (eval x)).rank = rank
  tangent : ∀ i j, (relationRows f * withEuler B eulerRows) i j ∈ Z

theorem cone_tangent (q : P →ₐ[ℂ] R) (f : Fin r → P)
    (gen : Ideal.span (Set.range f) = RingHom.ker q)
    (D : Option (Fin 3) → Derivation ℂ R R)
    (act : ∀ i j, D j (q (X i)) = q (withEuler B eulerRows i j)) (i : Fin r) (j : Option (Fin 3)) :
    (relationRows f * withEuler B eulerRows) i j ∈ RingHom.ker q := by
  have z : q (f i) = 0 := RingHom.mem_ker.mp
    (gen ▸ (Ideal.subset_span (Set.mem_range_self i) : f i ∈ Ideal.span (Set.range f)))
  have h := quotient_polynomial_chain q (D j) (f i)
  rw [z,map_zero] at h
  simp only [act] at h
  apply RingHom.mem_ker.mpr
  simpa only [Matrix.mul_apply,map_sum,map_mul,relationRows] using h.symm

variable (C : ConeDifferential Z B) (φ : P →+* K)
noncomputable def ConeDifferential.jac := (relationRows C.f).map φ

theorem ConeDifferential.field_rank (hit : Z ≤ RingHom.ker φ) (off : ∃ i, φ (X i) ≠ 0) :
    (C.jac φ).rank = C.rank :=
  constant_rank_at_field_point Z _ φ hit off C.rank C.fixed

theorem ConeDifferential.field_tangent (hit : Z ≤ RingHom.ker φ) (j : Option (Fin 3)) :
    C.jac φ *ᵥ (fun i => φ (withEuler B eulerRows i j)) = 0 := by
  funext i
  have h := RingHom.mem_ker.mp (hit (C.tangent i j))
  simpa only [mulVec,dotProduct,Matrix.mul_apply,map_sum,map_mul,ConeDifferential.jac,
    Matrix.map_apply,Pi.zero_apply] using h

theorem ConeDifferential.euler_tangent (hit : Z ≤ RingHom.ker φ) :
    C.jac φ *ᵥ (fun i => φ (eulerRows i)) = 0 :=
  C.field_tangent φ hit none

theorem ConeDifferential.spatial_tangent (hit : Z ≤ RingHom.ker φ) (j : Fin 3) :
    C.jac φ *ᵥ (B.map φ).col j = 0 :=
  C.field_tangent φ hit (some j)

end Ericksen.AppendixJ
