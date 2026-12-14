import Mathlib.LinearAlgebra.Matrix.Nondegenerate

namespace Ericksen.G

/-- Transport of the real kernel in G.1, after the two linear transport
equations have been integrated. No constant-rank or smooth-locus hypothesis. -/
def transportedKernel {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (A B : V →ₗ[K] W)
    (P : V ≃ₗ[K] V) (Q : W ≃ₗ[K] W) (h : ∀ x, B (P x) = Q (A x)) :
    LinearMap.ker A ≃ₗ[K] LinearMap.ker B where
  toFun x := ⟨P x, by rw [LinearMap.mem_ker, h, x.property, map_zero]⟩
  invFun y := ⟨P.symm y, by
    apply Q.injective
    rw [map_zero, ← h, P.apply_symm_apply]
    exact y.property⟩
  left_inv x := Subtype.ext (P.symm_apply_apply x)
  right_inv y := Subtype.ext (P.apply_symm_apply y)
  map_add' x y := Subtype.ext (P.map_add x y)
  map_smul' c x := Subtype.ext (P.map_smul c x)

theorem transportedKernelNonzero {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (A B : V →ₗ[K] W)
    (P : V ≃ₗ[K] V) (Q : W ≃ₗ[K] W) (h : ∀ x, B (P x) = Q (A x))
    (x : LinearMap.ker A) (hx : x ≠ 0) :
    transportedKernel A B P Q h x ≠ 0 := by
  intro hz
  apply hx
  apply (transportedKernel A B P Q h).injective
  simpa only [map_zero] using hz

end Ericksen.G
