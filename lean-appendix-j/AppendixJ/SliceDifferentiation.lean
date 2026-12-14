import AppendixJ.SliceCover

set_option maxHeartbeats 1600000
namespace Ericksen.AppendixJ
open Matrix MvPolynomial
local notation "P" => MvPolynomial (Fin 17) ℂ
variable {K Y : Type*} [Field K] [Algebra ℂ K] {Z : Ideal P} {B : Matrix (Fin 17) (Fin 3) P}
  {C : ConeDifferential Z B} {D : SliceCover K Y Z} (F : SliceFrames C D)
  (δ : Derivation ℂ K K)

theorem log_power_rule (t : K) (nz : t ≠ 0) (n : ℕ) :
    δ (t^n) = (n : K) * t^n * (δ t / t) := by
  induction n with
  | zero => simp
  | succ n h =>
    rw [pow_succ,δ.leibniz,h]
    simp only [smul_eq_mul,Nat.cast_succ]
    field_simp
    ring

theorem slice_derivative_tangent (C : ConeDifferential Z B) (φ : P →ₐ[ℂ] K)
    (hit : Z ≤ RingHom.ker φ) :
    C.jac φ.toRingHom *ᵥ (fun i => δ (φ (X i))) = 0 := by
  funext i
  have mem : C.f i ∈ Z := C.generates.le (Ideal.subset_span (Set.mem_range_self i))
  have van : φ (C.f i) = 0 := hit mem
  have eq := quotient_polynomial_chain φ δ (C.f i)
  rw [van,map_zero] at eq
  exact eq.symm

/-- In dimension one the value on one selected coordinate determines
the derivative of every polynomial reading. -/
theorem slice_curve_column (one : C.dim = 1) (i : Fin C.dim)
    (norm : δ (D.φ (X (F.T.s i))) = 1) (n : Fin 17) :
    F.T.H n i = δ (D.φ (X n)) := by
  have piv : δ (D.φ (X D.p)) = 0 := by
    rw [show D.φ (X D.p) = 1 from D.point.one,Derivation.map_one_eq_zero]
  have h := F.T.recover (slice_derivative_tangent δ C D.φ D.point.hit) piv
  have e : (fun j => δ (D.φ (X j))) ∘ F.T.s = (Pi.single i 1 : Fin C.dim → K) := by
    funext j
    have eq : j = i := Fin.ext (by have := j.isLt; have := i.isLt; omega)
    subst j
    simp [norm]
  rw [e,mulVec_single_one] at h
  exact congrFun h n

theorem slice_curve_change (one : C.dim = 1) (i : Fin C.dim)
    (norm : δ (D.φ (X (F.T.s i))) = 1) (y : Y) :
    F.atlas.g y i = δ (D.σ y) / D.σ y := by
  have a := (F.change y).readings (D.q y)
  rw [show (D.U y).generic (X (D.q y)) = 1 from (D.U y).point.one,
    (D.U y).point.weight,pow_one] at a
  change 1 = D.σ y * D.φ (X (D.q y)) at a
  have z := congrArg δ a
  rw [Derivation.map_one_eq_zero,δ.leibniz,smul_eq_mul,smul_eq_mul] at z
  have b : D.φ (X (D.q y)) = (D.σ y)⁻¹ := (inv_eq_of_mul_eq_one_right a.symm).symm
  change -D.σ y * F.T.H (D.q y) i = _
  rw [slice_curve_column F δ one i norm,neg_mul,div_eq_inv_mul,← b]
  exact neg_eq_of_add_eq_zero_right z.symm

theorem slice_curve_coordinate (one : C.dim = 1) (i : Fin C.dim)
    (norm : δ (D.φ (X (F.T.s i))) = 1) (y : Y) (j : Fin C.dim) :
    F.atlas.M y j i = δ ((D.U y).generic (X ((F.U y).s j))) := by
  let n := (F.U y).s j
  change D.σ y ^ cylinderWeight n *
    (F.T.H n i + D.φ (eulerRows n) * F.atlas.g y i) = δ ((D.U y).generic (X n))
  rw [(F.change y).readings,δ.leibniz,smul_eq_mul,smul_eq_mul,log_power_rule δ _ (D.nz y),
    slice_curve_change F δ one i norm,slice_curve_column F δ one i norm]
  have E : D.φ (eulerRows n) = (cylinderWeight n : K) * D.φ (X n) := by
    rw [eulerRows,map_mul,show D.φ (MvPolynomial.C (cylinderWeight n : ℂ)) =
      algebraMap ℂ K (cylinderWeight n : ℂ) from D.φ.commutes _,map_natCast]
  rw [E]
  change _ = _ * δ (D.φ (X n)) + D.φ (X n) * _
  ring

end Ericksen.AppendixJ
