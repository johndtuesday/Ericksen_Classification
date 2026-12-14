import Ericksen.AffineTransport
import Mathlib.LinearAlgebra.CrossProduct

namespace Ericksen.Plane
noncomputable section
open Matrix Local Frame

/-- Signed volume of the ordered principal ruler in physical Cartesian space. -/
def signedRulerVolume (A : Fin 3 → V) : ℝ := dotProduct (A 0) (crossProduct (A 1) (A 2))

/-- Cyclic cross products of a unit ruler recover its three axes with one
common orientation sign. This applies to both possible frame orientations. -/
theorem unit_ruler_cross_axes (A : Fin 3 → V) (unit : gram A (fun _ => 1)) :
    crossProduct (A 1) (A 2) = signedRulerVolume A • A 0 ∧
    crossProduct (A 2) (A 0) = signedRulerVolume A • A 1 ∧
    crossProduct (A 0) (A 1) = signedRulerVolume A • A 2 := by
  have exp (v : V) : ∑ i,dotProduct (A i) v • A i = v := by
    simpa [rulerCoords,dotProduct,mul_comm] using ruler_expansion (fun _ => 1) A unit (by simp) v
  have c1 := (triple_product_permutation (A 0) (A 1) (A 2)).symm
  have c2 := (triple_product_permutation (A 1) (A 2) (A 0)).symm.trans c1
  refine ⟨?_,?_,?_⟩
  · simpa [Fin.sum_univ_three,signedRulerVolume] using (exp (crossProduct (A 1) (A 2))).symm
  · simpa [Fin.sum_univ_three,signedRulerVolume,c1] using (exp (crossProduct (A 2) (A 0))).symm
  · simpa [Fin.sum_univ_three,signedRulerVolume,c2] using (exp (crossProduct (A 0) (A 1))).symm

theorem signed_ruler_volume_sq (A : Fin 3 → V) (unit : gram A (fun _ => 1)) : (signedRulerVolume A)^2 = 1 := by
  have eq := congrArg (fun v : V => dotProduct v v) (unit_ruler_cross_axes A unit).1
  have gram' (i j : Fin 3) : dotProduct (A i) (A j) = if i=j then 1 else 0 := unit i j
  simpa [cross_dot_cross,smul_dotProduct,dotProduct_smul,smul_eq_mul,gram',pow_two] using eq.symm

/-- The three axial entries of the rotation matrix in an orthonormal
ruler are the physical spin components times the signed ruler volume. -/
theorem signed_ruler_axial_entries (A : Fin 3 → V) (unit : gram A (fun _ => 1)) (v : V) :
    ![dotProduct (crossProduct v (A 1)) (A 2),dotProduct (crossProduct v (A 2)) (A 0),
      dotProduct (crossProduct v (A 0)) (A 1)] = fun i => signedRulerVolume A * dotProduct v (A i) := by
  have cyclic (j k : Fin 3) : dotProduct (crossProduct v (A j)) (A k) = dotProduct v (crossProduct (A j) (A k)) :=
    (dotProduct_comm _ _).trans (triple_product_permutation (A k) v (A j))
  obtain ⟨a,b,c⟩ := unit_ruler_cross_axes A unit
  funext i; fin_cases i <;> simp [cyclic,a,b,c,dotProduct_smul,smul_eq_mul]

end
end Ericksen.Plane
