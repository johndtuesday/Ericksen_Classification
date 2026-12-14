import Ericksen.PhysicalPolarSlab

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- The radial unit vector in physical cylindrical coordinates. -/
def tubeRadialUnit (t : ℝ) : V := cyl 1 t 0

/-- The increasing-azimuth unit vector on the unwrapped angular coordinate. -/
def tubeAngularUnit (t : ℝ) : V := ![-Real.sin t,Real.cos t,0]

/-- The radial, angular and axial velocities of the physical cylindrical position,
together with the rotation rates of both unit vectors. -/
theorem cylindrical_path_rates (u t z : ℝ) :
    HasDerivAt (fun r=>cyl r t z) (tubeRadialUnit t) u ∧
    HasDerivAt (fun s=>cyl u s z) (u • tubeAngularUnit t) t ∧
    HasDerivAt (fun s=>cyl u t s) (basisVector 2) z ∧
    HasDerivAt tubeRadialUnit (tubeAngularUnit t) t ∧ HasDerivAt tubeAngularUnit (-tubeRadialUnit t) t := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · apply hasDerivAt_pi.mpr;intro i;fin_cases i
    · simpa [cyl,tubeRadialUnit,tubeAngularUnit,basisVector] using (hasDerivAt_id' u).mul_const (Real.cos t)
    · simpa [cyl,tubeRadialUnit,tubeAngularUnit,basisVector] using (hasDerivAt_id' u).mul_const (Real.sin t)
    · simpa [cyl,tubeRadialUnit,tubeAngularUnit,basisVector] using hasDerivAt_const u z
  · apply hasDerivAt_pi.mpr;intro i;fin_cases i
    · simpa [cyl,tubeRadialUnit,tubeAngularUnit,basisVector] using (Real.hasDerivAt_cos t).const_mul u
    · simpa [cyl,tubeRadialUnit,tubeAngularUnit,basisVector] using (Real.hasDerivAt_sin t).const_mul u
    · simpa [cyl,tubeRadialUnit,tubeAngularUnit,basisVector] using hasDerivAt_const t z
  · apply hasDerivAt_pi.mpr;intro i;fin_cases i
    · simpa [cyl,tubeRadialUnit,tubeAngularUnit,basisVector] using hasDerivAt_const z (u*Real.cos t)
    · simpa [cyl,tubeRadialUnit,tubeAngularUnit,basisVector] using hasDerivAt_const z (u*Real.sin t)
    · simpa [cyl,tubeRadialUnit,tubeAngularUnit,basisVector] using hasDerivAt_id' z
  · apply hasDerivAt_pi.mpr;intro i;fin_cases i
    · simpa [cyl,tubeRadialUnit,tubeAngularUnit,basisVector] using Real.hasDerivAt_cos t
    · simpa [cyl,tubeRadialUnit,tubeAngularUnit,basisVector] using Real.hasDerivAt_sin t
    · simpa [cyl,tubeRadialUnit,tubeAngularUnit,basisVector] using hasDerivAt_const t (0:ℝ)
  · apply hasDerivAt_pi.mpr;intro i;fin_cases i
    · simpa [cyl,tubeRadialUnit,tubeAngularUnit,basisVector] using (Real.hasDerivAt_sin t).neg
    · simpa [cyl,tubeRadialUnit,tubeAngularUnit,basisVector] using Real.hasDerivAt_cos t
    · simpa [cyl,tubeRadialUnit,tubeAngularUnit,basisVector] using hasDerivAt_const t (0:ℝ)

/-- Derivative of a Euclidean scalar product along a one-dimensional curve. -/
theorem polar_dot_rate {a b : ℝ→V} {da db : V} {s : ℝ} (ha : HasDerivAt a da s) (hb : HasDerivAt b db s) :
    HasDerivAt (fun t=>dot (a t) (b t)) (dot da (b s)+dot (a s) db) s := by
  simpa only [dot,Finset.sum_add_distrib] using HasDerivAt.sum (u:=Finset.univ)
    (fun i _=>(hasDerivAt_pi.mp ha i).mul (hasDerivAt_pi.mp hb i))

/-- Differentiation of matrix action along a curve retains both the tensor variation
and the variation of the test vector. -/
theorem polar_matrix_action_rate {S : ℝ→Mat} {v : ℝ→V} {D : Mat} {w : V} {s : ℝ}
    (hs : HasDerivAt S D s) (hv : HasDerivAt v w s) :
    HasDerivAt (fun t=>(S t).mulVec (v t)) (D.mulVec (v s)+(S s).mulVec w) s := by
  apply hasDerivAt_pi.mpr;intro i
  simpa only [Pi.add_apply,mulVec,dotProduct,Finset.sum_add_distrib] using HasDerivAt.sum (u:=Finset.univ)
    (fun j _=>(hasDerivAt_pi.mp (hasDerivAt_pi.mp hs i) j).mul (hasDerivAt_pi.mp hv j))

/-- All three variations of a moving-frame stress reading: the first basis vector,
the Cartesian tensor and the second basis vector. -/
theorem polar_tensor_reading_rate {S : ℝ→Mat} {v w : ℝ→V} {D : Mat} {a b : V} {s : ℝ}
    (hs : HasDerivAt S D s) (hv : HasDerivAt v a s) (hw : HasDerivAt w b s) :
    HasDerivAt (fun t=>dot (v t) ((S t).mulVec (w t)))
      (dot a ((S s).mulVec (w s))+dot (v s) (D.mulVec (w s))+dot (v s) ((S s).mulVec b)) s := by
  simpa only [dot,dotProduct,Pi.add_apply,mul_add,Finset.sum_add_distrib,add_assoc] using
    polar_dot_rate hv (polar_matrix_action_rate hs hw)

/-- The standard cylindrical triad is an orthogonal Cartesian ruler, in radial,
increasing-azimuth and axial order. -/
theorem cylindrical_unit_ruler (t : ℝ) :
    let O : Mat:=![tubeRadialUnit t,tubeAngularUnit t,basisVector 2]
    O.transpose*O=1 := by
  intro O
  have eq : O=(F3.rotation t).transpose:=by
    ext i j;fin_cases i <;> fin_cases j <;> simp [O,F3.rotation,tubeRadialUnit,tubeAngularUnit,cyl,basisVector]
  rw [eq,transpose_transpose]
  exact mul_eq_one_comm.mp (F3.rotation_transpose_mul _)

end
end Ericksen.Plane.Dilation
