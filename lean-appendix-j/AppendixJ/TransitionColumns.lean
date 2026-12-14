import AppendixJ.SliceTransition

set_option maxHeartbeats 1800000
namespace Ericksen.AppendixJ
open Matrix MvPolynomial
local notation "P" => MvPolynomial (Fin 17) ℂ
variable {K : Type*} [Field K] {Z : Ideal P} {B : Matrix (Fin 17) (Fin 3) P}
  {C : ConeDifferential Z B} {φ χ : P →+* K} {p q : Fin 17} {t : K}
  (T : TangentFrame C φ p) (U : TangentFrame C χ q)

theorem TangentFrame.entry (i : Fin 3) (n : Fin 17) :
    (T.H *ᵥ T.A.col i) n = φ (B n i) - verticalRow B φ p i * φ (eulerRows n) :=
  congrFun (T.decompose i) n

variable (w : WeightedChange C φ χ t)
include w

include U in
theorem shiftRow_column (i : Fin 3) :
    shiftRow (q := q) T t ⬝ᵥ T.A.col i = verticalRow B φ p i - t * φ (B q i) := by
  have e := w.euler q
  rw [U.point.euler,U.point.weight,pow_one] at e
  rw [shiftRow_apply,T.entry]
  calc
    _ = verticalRow B φ p i * (t * φ (eulerRows q)) - t * φ (B q i) := by ring
    _ = _ := by rw [← e,mul_one]

include U in
theorem shift_vertical :
    verticalRow B χ q = t • (verticalRow B φ p - shiftRow (q := q) T t ᵥ* T.A) := by
  funext i
  change χ (B q i) = t * (verticalRow B φ p i - shiftRow (q := q) T t ⬝ᵥ T.A.col i)
  rw [shiftRow_column T U w,w.columns,U.point.weight,pow_add,pow_one]
  ring

theorem shift_horizontal : U.A = t • (shiftMatrix T U t * T.A) := by
  ext l i
  change χ (B (U.s l) i - eulerRows (U.s l) * B q i) =
    t * (shiftMatrix T U t *ᵥ T.A.col i) l
  rw [_root_.map_sub,map_mul,w.columns,w.euler,w.columns,U.point.weight,
    shiftMatrix_apply,Function.comp_apply,shiftVector,shiftRow_column T U w,T.entry,
    pow_add,pow_one,pow_add,pow_one]
  ring

include T in
theorem shift_scale_regular {O : Subring K} (reg : ∀ i, χ (X i) ∈ O) : t ∈ O := by
  have h := reg p
  rwa [w.readings,T.point.weight,pow_one,T.point.one,mul_one] at h

theorem shift_bracket_regular {O : Subring K} (reg : ∀ i, χ (X i) ∈ O)
    {n : Fin 17} (hn : n.val < 9) : t * φ (X n) ∈ O := by
  have h := reg n
  have a : cylinderWeight n = 1 := by fin_cases n <;> first | rfl | simp at hn
  rwa [w.readings,a,pow_one] at h

end Ericksen.AppendixJ
