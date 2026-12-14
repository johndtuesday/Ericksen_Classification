import AppendixJ.FlagDifferential

namespace Ericksen.AppendixJ
open Matrix
variable {K X : Type*} [Field K] [Algebra ℂ K] {D : CurveOrders K X}
variable {m : ℕ} {S : ScaleAtlas K X m} {A : Matrix (Fin m) (Fin 3) K}
variable {F : CurveFrame K} {p v : Fin 3 → K}
variable (B : CurveDifferential S A F) (C : ScaleFlag S A F.h)

/-- Coefficients for evaluating a pulled-back one-form on δ.
They lift the same base tangent vector in all charts. -/
def differentialLift (x : X) : Fin 3 → K :=
  (S.σ x * B.δ (B.f x)) • (C.frame x).q

theorem differential_lift_unit (x : X) :
    differentialLift B C x ⬝ᵥ A B.t = 1 := by
  have e := (C.frame x).horizontal.2.1
  conv at e => lhs; rhs; rw [differential_projection B]
  have row : baseRow F (S.σ x) (B.f x) = (S.σ x * B.δ (B.f x)) • (A B.t) := by
    funext i
    simp only [baseRow,B.spatial,Pi.smul_apply,smul_eq_mul]
    ring
  rw [row,dotProduct_smul] at e
  rw [differentialLift,smul_dotProduct,e]

theorem differential_lift_global (dim : m = 1) (x : X) :
    A *ᵥ differentialLift B C x = (fun _ => 1) := by
  funext i
  have e : i = B.t := Fin.ext (by have := i.isLt; have := B.t.isLt; omega)
  subst i
  exact (dotProduct_comm _ _).trans (differential_lift_unit B C x)

theorem differential_lift_log (x : X) (u : K) :
    differentialLift B C x ⬝ᵥ logRow F u = B.δ u / u := by
  simp only [logRow,dotProduct,B.spatial,← mul_div_assoc,← Finset.sum_div,← mul_assoc,
    ← Finset.sum_mul]
  have e := differential_lift_unit B C x
  unfold dotProduct at e
  rw [e,one_mul]

theorem differential_lift_regular (loc : ScalePlaces D S) (x : X) {w : Fin 3 → K}
    (reg : ∀ i, S.σ x * w i ∈ D.regular x) :
    ∃ a ∈ D.regular x, differentialLift B C x ⬝ᵥ w = B.δ (B.f x) * a := by
  refine ⟨(C.frame x).q ⬝ᵥ (S.σ x • w),?_,?_⟩
  · rw [← loc.rings x]
    apply flag_dot_regular (C.frame x).horizontal.1
    intro i
    rw [loc.rings]
    exact reg i
  · rw [differentialLift,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul]
    ring

theorem horizontal_lift_change (dim : m = 1)
    (hp : A *ᵥ p = 0) (ep : F.h ⬝ᵥ p = 1) (hv : A *ᵥ v = 0)
    (ev : F.h ⬝ᵥ v = 0) (nv : v ≠ 0) {w : Fin 3 → K}
    (wp : p ⬝ᵥ w = 0) (wv : v ⬝ᵥ w = 0) (x y : X) :
    differentialLift B C x ⬝ᵥ w = differentialLift B C y ⬝ᵥ w := by
  apply sub_eq_zero.mp
  rw [← sub_dotProduct]
  exact vertical_annihilator C x hp ep hv ev nv wp wv
    (by rw [mulVec_sub,differential_lift_global B C dim,differential_lift_global B C dim,sub_self])

/-- Scalar residue input on the complete curve. All laws concern
ordinary rational differentials in one basis. There are no spatial
lifts, horizontal rows or transport coefficients in these hypotheses. -/
structure ScalarResidues (D : CurveOrders K X) (δ : Derivation ℂ K K) (f : X → K) where
  res : X → K →ₗ[ℂ] ℂ
  logarithm : ∀ x u, u ≠ 0 → res x (δ u / u) = (D.ord x u : ℂ)
  regular : ∀ x a, a ∈ D.regular x → res x (δ (f x) * a) = 0
  total : ∀ a, ∀ T : Finset X, (∀ x ∉ T, res x a = 0) → ∑ x ∈ T, res x a = 0
  residueField : ∀ x u, D.ord x u = 0 → ∃ c : ℂ, u = algebraMap ℂ K c ∨
      0 < D.ord x (u - algebraMap ℂ K c)

end Ericksen.AppendixJ
