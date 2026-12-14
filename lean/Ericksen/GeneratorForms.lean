import Ericksen.PairedGenerators
import Mathlib.LinearAlgebra.CrossProduct

namespace Ericksen.Frame
noncomputable section
open Local Matrix
open scoped Matrix

/-- A nonzero-rate Euclidean generator has one center, anywhere in the ambient
Cartesian space. Shifting that center removes the translation. -/
theorem Generator.unique_center {γ : ℝ} (g : Generator γ) (hg : γ ≠ 0) :
    ∃ p : V, g.field p = 0 ∧ (∀ q, g.field q = 0 → q = p) ∧
      ∀ q, g.field (p+q) = γ • q + g.rotation q := by
  let L := γ • ContinuousLinearMap.id ℝ V + g.rotation
  have eq (v) : L v = γ • v + g.rotation v := rfl
  have inj : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    intro v hv
    have rot : g.rotation v = -(γ • v) := eq_neg_of_add_eq_zero_right ((eq v).symm.trans hv)
    have sk := g.skew v v
    rw [rot] at sk
    have product : γ * dot v v = 0 := by
      simp only [dot,Pi.neg_apply,Pi.smul_apply,smul_eq_mul,neg_mul,mul_neg,Finset.sum_neg_distrib,
        mul_left_comm,mul_assoc,← Finset.mul_sum] at sk ⊢
      linarith
    have zero := (mul_eq_zero.mp product).resolve_left hg
    funext a
    have h := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (v j))).mp zero a (Finset.mem_univ _)
    simpa using h
  obtain ⟨p,hp⟩ := LinearMap.surjective_of_injective (f := L.toLinearMap) inj (-g.translation)
  have center : g.field p = 0 := by change L p + g.translation = 0; rw [show L p = _ from hp,neg_add_cancel]
  refine ⟨p,center,?_,?_⟩
  · intro q hq
    apply inj
    change L q + g.translation = 0 at hq
    exact (eq_neg_of_add_eq_zero_left hq).trans hp.symm
  · intro q
    change L (p+q) + g.translation = L q
    rw [map_add,show L p = _ from hp]
    abel

/-- The axial vector in the right-handed Cartesian basis. -/
def Generator.spin {γ : ℝ} (g : Generator γ) : V :=
  ![g.rotation (basisVector 1) 2,g.rotation (basisVector 2) 0,g.rotation (basisVector 0) 1]

theorem Generator.rotation_eq_cross {γ : ℝ} (g : Generator γ) (z : V) :
    g.rotation z = crossProduct (g.spin) z := by
  have sk (i j : Fin 3) : g.rotation (basisVector i) j + g.rotation (basisVector j) i = 0 := by
    simpa [dot,basisVector] using g.skew (basisVector i) (basisVector j)
  have col (i : Fin 3) : g.rotation (basisVector i) = crossProduct (g.spin) (basisVector i) := by
    funext j
    fin_cases i <;> fin_cases j <;> simp [Generator.spin,crossProduct,basisVector] at * <;>
      linarith [sk 0 0,sk 1 1,sk 2 2,sk 0 1,sk 1 2,sk 2 0]
  conv_lhs => rw [← Cartesian.basis_sum z]
  simp only [map_sum,map_smul,col]
  conv_rhs => rw [← Cartesian.basis_sum z]
  simp only [map_sum,map_smul]

/-- At zero dilation rate the zero axial vector gives a translation. Otherwise
translation of the origin removes the transverse velocity, leaving axial pitch
and a rotation about that same line. Zero pitch is allowed. -/
theorem Generator.killing_forms (g : Generator 0) :
    (g.spin = 0 → ∀ z, g.field z = g.translation) ∧
    (g.spin ≠ 0 → ∃ p : V, ∃ h : ℝ, h = dot g.spin g.translation / dot g.spin g.spin ∧
      ∀ z, g.field (p+z) = h • g.spin + crossProduct g.spin z) := by
  constructor
  · intro zero z
    simp [Generator.field,g.rotation_eq_cross,zero]
  · intro nz
    have ne : dot g.spin g.spin ≠ 0 := by
      intro eq
      apply nz
      funext a
      have q := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg (g.spin i))).mp eq a (Finset.mem_univ _)
      simpa using q
    let den := dot g.spin g.spin
    let p := den⁻¹ • crossProduct g.spin g.translation
    refine ⟨p,_,rfl,?_⟩
    intro z
    have atCenter : crossProduct g.spin p + g.translation =
        (dot g.spin g.translation / den) • g.spin := by
      funext j
      fin_cases j <;> simp [p,crossProduct,dot,den,Fin.sum_univ_three] <;>
        field_simp [show (∑ i, g.spin i * g.spin i) ≠ 0 from ne,
          show g.spin 0 * g.spin 0 + g.spin 1 * g.spin 1 + g.spin 2 * g.spin 2 ≠ 0 by
            simpa [dot,Fin.sum_univ_three] using ne] <;> ring
    simp only [Generator.field,zero_smul,zero_add,g.rotation_eq_cross,map_add]
    rw [← atCenter]
    abel

end
end Ericksen.Frame
