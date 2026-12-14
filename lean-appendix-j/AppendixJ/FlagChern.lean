import AppendixJ.FlagDeterminant

namespace Ericksen.AppendixJ
open Matrix
variable {K X R : Type*} [Field K] {m : ℕ} {S : ScaleAtlas K X m}
variable {A : Matrix (Fin m) (Fin 3) K} {h : Fin 3 → K} (C : ScaleFlag S A h)

def scaleTransition (S : ScaleAtlas K X m) (x y : X) := S.σ y / S.σ x

def planeTransition (x y : X) := scaleTransition S x y * killingTransition C x y

def flagJacobian (x : X) := (flagMatrix (flagRow C x) (localVertical S A h x) (C.k x)).det

theorem flag_jacobian_unit (x : X) : flagJacobian C x ≠ 0 ∧
    flagJacobian C x ∈ S.O x ∧ (flagJacobian C x)⁻¹ ∈ S.O x :=
  flag_matrix_unit (C.pivot x)

theorem flag_transition_det (x y : X) :
    motionTransition C x y * planeTransition C x y = flagJacobian C y / flagJacobian C x := by
  let L := C.frame x
  have va := (flag_line C x L.v).mp ⟨L.killing.2.1,L.killing.2.2.1⟩
  obtain ⟨v₁,v₂⟩ := (flag_line C y L.v).mpr va
  have p₁ : L.p ⬝ᵥ flagRow C y = 0 := (C.plane y _).mpr ((C.plane x _).mp L.proper.2.1)
  have p₂ := flag_scale_change C x y L.p L.proper.2.1
  rw [L.proper.2.2.1,mul_one] at p₂
  have d : flagJacobian C x * (flagColumns L.q L.p L.v).det = 1 := by
    have t := flag_det_formula L.q L.p L.v L.proper.2.1 L.killing.2.1 L.killing.2.2.1 (C.k x)
    rw [L.horizontal.2.1,L.proper.2.2.1,L.killing.2.2.2,mul_one,mul_one] at t
    exact t
  have e := flag_det_formula L.q L.p L.v p₁ v₁ v₂ (C.k y)
  rw [p₂,mul_assoc] at e
  rw [div_eq_mul_inv,inv_eq_of_mul_eq_one_right d]
  exact e.symm

/-- Rules on transition functions. The last rule trivializes a
coboundary only when its primitives are units in all local rings. -/
structure FirstClasses (S : ScaleAtlas K X m) (R : Type*) [CommRing R] where
  c : (X → X → K) → R
  tensor : ∀ a b, (∀ x y, a x y ≠ 0) → (∀ x y, b x y ≠ 0) →
    c (fun x y => a x y * b x y) = c a + c b
  trivial : ∀ u : X → K, (∀ x, u x ≠ 0 ∧ u x ∈ S.O x ∧ (u x)⁻¹ ∈ S.O x) →
    c (fun x y => u y / u x) = 0

theorem flag_first_classes [CommRing R] (B : FirstClasses S R) :
    B.c (planeTransition C) + B.c (motionTransition C) = 0 ∧
    B.c (planeTransition C) = B.c (killingTransition C) + B.c (scaleTransition S) := by
  have lu (x y) : scaleTransition S x y ≠ 0 := div_ne_zero (S.nz _) (S.nz _)
  have pu (x y) : planeTransition C x y ≠ 0 := mul_ne_zero (lu x y) (killing_nonzero C x y)
  constructor
  · rw [add_comm,← B.tensor _ _ (motion_nonzero C) pu]
    simp_rw [flag_transition_det]
    exact B.trivial _ (flag_jacobian_unit C)
  · rw [add_comm,← B.tensor _ _ lu (killing_nonzero C)]
    rfl

end Ericksen.AppendixJ
