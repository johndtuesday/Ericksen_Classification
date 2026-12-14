import Ericksen.NormalLapseHessian
namespace Ericksen.Repeated
open Filter Topology Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane
open scoped ContDiff
noncomputable section

/-- Coordinate components of the actual Cartesian derivative of the normal.
The first index chooses the differentiated coordinate direction. -/
def shapeColumn (X N : V → V) (i : Fin 3) (y : V) : V :=
  (fderiv ℝ X y).inverse (pd i N y)

/-- A nonsingular chart derivative in three dimensions is a continuous linear isomorphism. -/
theorem normal_immersion_invertible {D : V →L[ℝ] V} (inj : Function.Injective D) : D.IsInvertible := by
  let e := (LinearEquiv.ofBijective D.toLinearMap ⟨inj,LinearMap.surjective_of_injective (f:=D.toLinearMap) inj⟩).toContinuousLinearEquiv
  exact ⟨e,rfl⟩

/-- Mixed shape components are differentiable at C² immersed chart and normal data. -/
theorem shape_column_regular {X N : V → V} {z : V} (sx : ContDiffAt ℝ 2 X z)
    (sn : ContDiffAt ℝ 2 N z) (inj : Function.Injective (fderiv ℝ X z)) (i : Fin 3) :
    ContDiffAt ℝ 1 (shapeColumn X N i) z :=
  ((normal_immersion_invertible inj).contDiffAt_map_inverse.comp z
    (sx.fderiv_right (m:=1) (by decide))).clm_apply (normal_pd_regular (k:=1) sn i)

/-- The normal component of each shape column is zero and its two remaining
components reconstruct the derivative in the original coordinate tangent basis. -/
theorem shape_column_expansion {X N : V → V} {L : V → ℝ} {z : V} (dn : DifferentiableAt ℝ N z)
    (chart : normalChart X N L z) (inj : Function.Injective (fderiv ℝ X z)) (i : Fin 3) :
    shapeColumn X N i z 0=0 ∧ pd i N z =
      shapeColumn X N i z 1 • pd 1 X z + shapeColumn X N i z 2 • pd 2 X z := by
  obtain ⟨a,b,eq⟩:=normal_tangent_span chart inj (normal_derivative_tangent dn chart i)
  have S : shapeColumn X N i z = a • basisVector 1 + b • basisVector 2 := by
    apply (normal_immersion_invertible inj).inverse_apply_eq.mpr
    simpa [pd] using eq
  rw [S];simp [basisVector,eq]

/-- The lowered second form is the contraction of the mixed column with the actual horizontal Gram. -/
theorem shape_column_metric {X N : V → V} {L : V → ℝ} {z : V} (dn : DifferentiableAt ℝ N z)
    (chart : normalChart X N L z) (inj : Function.Injective (fderiv ℝ X z)) (i j : Fin 3) :
    leafII X N i j z = shapeColumn X N i z 1 * metricEntry X 1 j z +
      shapeColumn X N i z 2 * metricEntry X 2 j z := by
  unfold leafII
  rw [(shape_column_expansion dn chart inj i).2]
  exact add_dotProduct .. |>.trans (by rw [smul_dotProduct,smul_dotProduct];rfl)

/-- A pair annihilated by both rows of an immersed leaf Gram must vanish. -/
theorem leaf_gram_injective {X : V → V} {z : V} (inj : Function.Injective (fderiv ℝ X z)) {a b : ℝ}
    (h : ∀ j : Fin 3,j≠0 → a*metricEntry X 1 j z+b*metricEntry X 2 j z=0) : a=0 ∧ b=0 := by
  let v:=a • pd 1 X z+b • pd 2 X z
  have r (j : Fin 3) (hj : j≠0) : dotProduct v (pd j X z)=0 := by
    simp only [v,add_dotProduct,smul_dotProduct]; exact h j hj
  have zero : dotProduct v v=0 := by
    change dotProduct v (_+_)=0
    rw [dotProduct_add,dotProduct_smul,dotProduct_smul,r 1 (by decide),r 2 (by decide)];simp
  have van : fderiv ℝ X z (a • basisVector 1+b • basisVector 2)=fderiv ℝ X z 0 := by
    simpa [v,pd] using dotProduct_self_eq_zero.mp zero
  exact ⟨by simpa [basisVector] using congrFun (inj van) 1,
    by simpa [basisVector] using congrFun (inj van) 2⟩

end
end Ericksen.Repeated
