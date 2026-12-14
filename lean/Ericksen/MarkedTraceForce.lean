import Ericksen.CylinderGramGerm

namespace Ericksen.Plane.Meridian
open Set Filter Topology Local Phase Cartesian Matrix
noncomputable section

/-- Evaluate d(F·dx) on the unit radial and axial vectors. The indices of
the derivatives are in the fixed Cartesian coordinates. -/
def radialAxialDefect (F : V → V) (y : V) : ℝ :=
  (y 0*(partialD 0 (fun p => F p 2) y - partialD 2 (fun p => F p 0) y) +
   y 1*(partialD 1 (fun p => F p 2) y - partialD 2 (fun p => F p 1) y)) / Real.sqrt (radiusSq y)

theorem radial_axial_zero_of_closed {F : V → V} {y : V}
    (closed : ∀ i j, partialD i (fun p => F p j) y = partialD j (fun p => F p i) y) :
    radialAxialDefect F y = 0 := by
  simp [radialAxialDefect,closed 0 2,closed 1 2]

theorem radial_axial_congr {F G : V → V} {y : V} (germ : F =ᶠ[𝓝 y] G) :
    radialAxialDefect F y = radialAxialDefect G y := by
  have eq (i j : Fin 3) : partialD i (fun p => F p j) y = partialD i (fun p => G p j) y :=
    congrArg (fun L : V →L[ℝ] ℝ => L (basisVector i)) (germ.fun_comp (fun v : V => v j)).fderiv_eq
  simp only [radialAxialDefect,eq]

/-- The mixed component of the closedness tensor measures the constant
cylindrical axial–radial entry, at any positive radius and any angle. -/
theorem radial_axial_reading (K : Mat) {y : V} (hy : 0 < radiusSq y) :
    radialAxialDefect (divergence (rotatedCylinderTensor K)) y = -(K 2 0)/radiusSq y := by
  let ρ := Real.sqrt (radiusSq y)
  have hρ : 0 < ρ := Real.sqrt_pos.mpr hy
  have hs : ρ^2 = radiusSq y := Real.sq_sqrt hy.le
  have hx := axial_force_differential K hy (basisVector 0)
  have hu := axial_force_differential K hy (basisVector 1)
  simp only [basisVector,Fin.isValue,ite_true,ite_false,one_ne_zero,zero_ne_one,mul_one,mul_zero,add_zero,zero_add] at hx hu
  unfold radialAxialDefect
  rw [force_height_partial_zero,force_height_partial_zero,sub_zero,sub_zero]
  unfold partialD
  rw [hx,hu,← show ρ=Real.sqrt (radiusSq y) from rfl]
  have cart : (y 0)^2+(y 1)^2 = ρ^2 := by simpa [radiusSq,pow_two] using hs.symm
  rw [show y 0*(-(K 2 0)*y 0/ρ^3)+y 1*(-(K 2 0)*y 1/ρ^3) =
      -(K 2 0)*((y 0)^2+(y 1)^2)/ρ^3 by ring,cart,← hs]
  field_simp [hρ.ne']
  ring

theorem marked_force_no_shear (K : Mat) {y : V} (hy : 0 < radiusSq y)
    (closed : radialAxialDefect (divergence (rotatedCylinderTensor K)) y = 0) : K 2 0 = 0 := by
  rw [radial_axial_reading K hy,div_eq_zero_iff] at closed
  exact neg_eq_zero.mp (closed.resolve_right hy.ne')

end
end Ericksen.Plane.Meridian
