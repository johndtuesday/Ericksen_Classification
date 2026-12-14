import Ericksen.RegularSurfaceNormal
import Ericksen.SurfaceCurvatureInvariants

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Phase Ericksen.Plane Ericksen.Frame
open scoped ContDiff
noncomputable section

/-- First fundamental form in the two original parameter coordinates. -/
def surfaceFirstForm (X : P→V) (z : P) := surfacePairMatrix (fderiv ℝ X z) (fderiv ℝ X z)

/-- Second fundamental form measured directly by projecting the position
Hessian on the unit normal of the ordered tangent columns. -/
def surfaceSecondForm (X : P→V) (z : P) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j=>dot (surfaceUnitNormal X z) (surfacePartial i (surfacePartial j X) z)

/-- At a C² immersed mark the position-Hessian measurement is precisely
minus the pairing between the normal differential and position differential. -/
theorem surface_position_second_form {X : P→V} {z : P} (sx : ContDiffAt ℝ 2 X z)
    (rank : Function.Injective (fderiv ℝ X z)) :
    surfaceSecondForm X z=surfacePairMatrix (-fderiv ℝ (surfaceUnitNormal X) z) (fderiv ℝ X z) := by
  obtain ⟨sn,orth⟩:=surface_unit_normal_regular (m:=1) sx rank
  ext i j;change _=dotProduct (-(fderiv ℝ (surfaceUnitNormal X) z (basisVector i))) (surfacePartial j X z)
  rw [neg_dotProduct]
  exact (surface_normal_hessian sx (sn.differentiableAt le_rfl) (orth.mono fun _ h=>h.2) i j).symm

/-- The position Hessian defines a symmetric second form on every C²
surface parametrization. -/
theorem surface_position_symmetry {X : P→V} {z : P} (sx : ContDiffAt ℝ 2 X z) :
    (surfaceSecondForm X z).transpose=surfaceSecondForm X z := by
  ext i j;change dot _ _=dot _ _
  rw [surface_partial_commute sx j i]

/-- At a regular C² mark, two scalar measurements of position determine
orthonormal principal readings for the canonical normal. This also yields
the reality of both curvature roots at that mark. -/
theorem principal_readings_of_position {X : P→V} {z : P} {H K : ℝ} (sx : ContDiffAt ℝ 2 X z)
    (rank : Function.Injective (fderiv ℝ X z))
    (data : SurfaceCurvatureInvariants (surfaceFirstForm X z) (surfaceSecondForm X z) H K) :
    0≤H^2-K ∧ SurfaceCurvatureReading X (surfaceUnitNormal X) (surfaceCurvatureRoots H K) z := by
  have q:=surface_position_second_form sx rank
  have sy:=surface_position_symmetry sx
  rw [q] at sy data
  obtain ⟨sn,norm⟩:=surface_unit_normal_regular (m:=1) sx rank
  exact ⟨surface_invariant_discriminant rank sy data,curvature_reading_of_forms sx
    (sn.differentiableAt le_rfl) rank norm (surface_roots_of_invariants rank sy data)⟩

/-- Constant mean and Gaussian curvature on a germ give simultaneous
pointwise principal readings there, starting with only the C² position
and immersion rank at the marked point. -/
theorem position_curvature_germ {X : P→V} {z : P} {H K : ℝ} (sx : ContDiffAt ℝ 2 X z)
    (rank : Function.Injective (fderiv ℝ X z))
    (data : ∀ᶠ y in 𝓝 z,SurfaceCurvatureInvariants (surfaceFirstForm X y) (surfaceSecondForm X y) H K) :
    0≤H^2-K ∧ ∀ᶠ y in 𝓝 z,SurfaceCurvatureReading X (surfaceUnitNormal X) (surfaceCurvatureRoots H K) y := by
  refine ⟨(principal_readings_of_position sx rank data.self_of_nhds).1,?_⟩
  filter_upwards [data,sx.eventually (by decide),surface_rank_near (sx.of_le (by decide)) rank] with y hy sm live
  exact (principal_readings_of_position sm live hy).2

end
end Ericksen.Variable
