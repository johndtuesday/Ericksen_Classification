import Ericksen.WeightedPhaseGrowth

namespace Ericksen.Plane.RadialLift
open Set Filter Topology Local Phase
noncomputable section

abbrev X := Fin 4 → ℝ
abbrev Space := X × ℝ

def radius (x : X) := Real.sqrt (∑ i, x i ^ 2)
def direction (x : X) (i : Fin 4) := x i / radius x

theorem direction_unit (x : X) (hr : 0 < radius x) : ∑ i, direction x i ^ 2 = 1 := by
  simp only [direction,div_pow,← Finset.sum_div]
  have h := Real.sq_sqrt (Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => sq_nonneg (x i)))
  change radius x ^ 2 = _ at h
  rw [← h, div_self (pow_ne_zero _ hr.ne')]

/-- Cartesian derivative of the actual four-dimensional radius along the i-th
coordinate line, at a point off the axis. -/
theorem radius_partial (x : X) (hr : 0 < radius x) (i : Fin 4) :
    HasDerivAt (fun t : ℝ => radius (x + t • basisVector i)) (direction x i) 0 := by
  have d (j : Fin 4) : HasDerivAt (fun t : ℝ => (x + t • basisVector i) j)
      (basisVector i j) 0 := by
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
      (((hasDerivAt_id (0:ℝ)).mul_const (basisVector i j)).const_add (x j))
  have ds := HasDerivAt.sum (u := Finset.univ) (fun j _ => (d j).pow 2)
  have pos : 0 < ∑ j, x j ^ 2 := Real.sqrt_pos.mp hr
  have h := ds.sqrt (by simpa using pos.ne')
  convert h using 1
  simp [basisVector,direction,radius,Finset.sum_ite_eq',mul_ite]
  ring

/-- Cartesian derivative of the i-th component of the radial unit vector in
that same direction. Summing its numerator gives three transverse directions. -/
theorem direction_partial (x : X) (hr : 0 < radius x) (i : Fin 4) :
    HasDerivAt (fun t : ℝ => direction (x + t • basisVector i) i)
      ((1 - direction x i ^ 2) / radius x) 0 := by
  have num : HasDerivAt (fun t : ℝ => (x + t • basisVector i) i) 1 0 := by
    simpa [basisVector] using (hasDerivAt_id (0:ℝ)).const_add (x i)
  have d := num.div (radius_partial x hr i) (by simpa using hr.ne')
  convert d using 1
  simp only [zero_smul,add_zero,one_mul,direction]
  field_simp [hr.ne']
  ring

/-- A quotient flux with radial component F and vertical component G. -/
def flux (F G : P → ℝ) (p : Space) : Space :=
  (fun i => F ![radius p.1,p.2] * direction p.1 i, G ![radius p.1,p.2])

/-- Cartesian divergence computed with the five actual coordinate line derivatives. -/
def cartesianDiv (B : Space → Space) (x : X) (z : ℝ) :=
  (∑ i, deriv (fun t : ℝ => (B (x + t • basisVector i,z)).1 i) 0) +
    deriv (fun t : ℝ => (B (x,z+t)).2) 0

/-- Off-axis differential identity for general radial and axial fluxes. The
partial derivatives on the right are taken in the original quotient coordinates. -/
theorem flux_divergence (F G : P → ℝ) (x : X) (z : ℝ) (hr : 0 < radius x)
    (dF : DifferentiableAt ℝ F ![radius x,z]) (dG : DifferentiableAt ℝ G ![radius x,z]) :
    cartesianDiv (flux F G) x z =
      fderiv ℝ F ![radius x,z] (basisVector 0) + 3 * F ![radius x,z] / radius x +
      fderiv ℝ G ![radius x,z] (basisVector 1) := by
  let y : P := ![radius x,z]
  let n := direction x
  let a := fderiv ℝ F y (basisVector 0)
  let b := F y / radius x
  have term (i : Fin 4) :
      deriv (fun t : ℝ => (flux F G (x + t • basisVector i,z)).1 i) 0 =
        (a-b) * n i ^ 2 + b := by
    let line : ℝ → P := fun t => ![radius (x + t • basisVector i), z]
    have dline : HasDerivAt line (n i • basisVector 0) 0 := by
      apply hasDerivAt_pi.mpr
      intro j
      fin_cases j <;> simp [line,basisVector] <;> first | exact radius_partial x hr i | exact hasDerivAt_const _ _
    have start : line 0 = y := by simp [line, y]
    have df : HasFDerivAt F (fderiv ℝ F y) (line 0) := start.symm ▸ (show HasFDerivAt F (fderiv ℝ F y) y from dF.hasFDerivAt)
    have d := df.comp_hasDerivAt 0 dline
    have dc := (d.mul (direction_partial x hr i)).deriv
    change deriv (fun t => (F ∘ line) t * direction (x+t • basisVector i) i) 0 = _
    rw [dc]
    simp [Function.comp_apply,start,n,a,b,div_eq_mul_inv]
    ring
  have zline : HasDerivAt (fun t : ℝ => (![radius x,z+t] : P)) (basisVector 1) 0 := by
    apply hasDerivAt_pi.mpr
    intro j
    fin_cases j <;> simp [basisVector] <;> first | exact hasDerivAt_const _ _ | exact (hasDerivAt_id _).const_add _
  have dg : DifferentiableAt ℝ G ![radius x,z+0] := by simpa using dG
  have axial := (dg.hasFDerivAt.comp_hasDerivAt 0 zline).deriv
  unfold cartesianDiv
  simp_rw [term]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, direction_unit x hr]
  change _ + deriv (G ∘ fun t : ℝ => ![radius x,z+t]) 0 = _
  rw [axial]
  simp [a,b,y]
  ring

end
end Ericksen.Plane.RadialLift
