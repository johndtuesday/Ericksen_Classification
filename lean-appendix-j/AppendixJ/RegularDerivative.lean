import AppendixJ.LocalPowers

set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 230000
namespace Ericksen.AppendixJ
open Matrix MvPolynomial
local notation "P" => MvPolynomial (Fin 17) ℂ
variable {K : Type} [Field K] [Algebra ℂ K] {Z : Ideal P}
  {B : Matrix (Fin 17) (Fin 3) P} (G : GenericSlice K Z)
  {x : Fin 17 → ℂ} {q : Fin 17} (y : OnSlice Z (eval x) q)
  (A : ConeDifferential Z B) (δ : Derivation ℂ K K)

/-- On a curve, a derivation is fixed on the entire field by its
value on a single chosen coordinate. -/
theorem curve_derivation_unique (gen : PolynomialFractions G.φ)
    (T : TangentFrame A G.φ.toRingHom G.p) (one : A.dim = 1) (i : Fin A.dim)
    (E : Derivation ℂ K K) (e : δ (G.φ (X (T.s i))) = E (G.φ (X (T.s i)))) : δ = E := by
  apply sub_eq_zero.mp
  apply gen.derivation_zero
  have van := T.sep _ (slice_derivative_tangent (δ-E) A G.φ G.point.hit)
    (by rw [show G.φ (X G.p) = 1 from G.point.one,Derivation.map_one_eq_zero])
    (fun j => by
      have eq : j = i := Fin.ext (by have := i.isLt; have := j.isLt; omega)
      rw [eq,Derivation.sub_apply,e,sub_self])
  exact fun j => congrFun van j

include y in
theorem GenericSlice.derivative_preserves_ring
    (reg : ∀ j, δ (G.localMap q (X j)) ∈ G.ring q x) (a : G.ring q x) :
    δ (a : K) ∈ G.ring q x := by
  let U := G.regular y
  let O := G.ring q x
  let φ := (G.switchPivot y).φ
  have poly (p : P) : δ (φ p) ∈ O := by
    induction p using MvPolynomial.induction_on with
    | C c =>
      rw [show φ (C c) = _ from φ.commutes c,δ.map_algebraMap]
      exact O.zero_mem
    | add f g hf hg =>
      rw [map_add,map_add]
      exact O.add_mem hf hg
    | mul_X f i hf =>
      rw [map_mul,δ.leibniz,smul_eq_mul,smul_eq_mul]
      exact O.add_mem (O.mul_mem (U.ψ f).property (reg i)) (O.mul_mem (U.ψ (X i)).property hf)
  obtain ⟨n,d,u,e⟩ := G.local_presentation y a
  obtain ⟨v,hv⟩ := u.exists_right_inv
  have unit : φ d * (v : K) = 1 := congrArg Subtype.val hv
  have h : (a : K) * φ d = φ n := congrArg Subtype.val e
  have b := congrArg δ h
  rw [δ.leibniz,smul_eq_mul,smul_eq_mul] at b
  have r := O.mul_mem v.property (O.sub_mem (poly n) (O.mul_mem a.property (poly d)))
  rw [← b,add_sub_cancel_left,← mul_assoc,mul_comm (v : K),unit,one_mul] at r
  exact r

include y in
/-- Every regular function has differential a regular multiple of
the differential of the selected chart coordinate. -/
theorem GenericSlice.regular_differential (gen : PolynomialFractions G.φ)
    (T : TangentFrame A (G.localMap q) q) (reg : ∀ n j, T.H n j ∈ G.ring q x)
    (one : A.dim = 1) (i : Fin A.dim) (a : G.ring q x) :
    ∃ b : G.ring q x, δ (a : K) = δ (G.localMap q (X (T.s i))) * (b : K) := by
  let H := G.switchPivot y
  obtain ⟨E,h⟩ := slice_basis_derivations H A (G.chart_fractions y gen) T
  have ea := G.derivative_preserves_ring y (E i)
    (fun j => (h i j).symm ▸ reg j i) a
  let c := δ (H.φ (X (T.s i)))
  have eq := curve_derivation_unique H A δ (G.chart_fractions y gen) T one i (c • E i)
    (by rw [Derivation.smul_apply,h,T.dual,Pi.single_eq_same,smul_eq_mul,mul_one])
  exact ⟨⟨_,ea⟩,DFunLike.congr_fun eq _⟩

end Ericksen.AppendixJ
