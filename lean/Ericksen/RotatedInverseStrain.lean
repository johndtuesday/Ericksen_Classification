import Ericksen.RotatedBracketReading

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

open scoped ContDiff

/-- The inverse strain transforms by orthogonal conjugation under a proper change of source ruler. -/
theorem rotor_inverse_strain (U : Mat) (ort : U.transpose*U=1) (det : U.det=1) (H : V→V)
    (x : V) (df : DifferentiableAt ℝ H (U.mulVec x)) :
    inverseStrain (H ∘ U.mulVec) x=U.transpose*inverseStrain H (U.mulVec x)*U := by
  have adj : U.adjugate=U.transpose:=by
    calc
      _=U.transpose*(U*U.adjugate):=by rw [←Matrix.mul_assoc,ort,one_mul]
      _=_:=by rw [mul_adjugate,det,one_smul,mul_one]
  unfold inverseStrain
  rw [jac_comp _ _ _ df (Cartesian.linear U).differentiableAt,jac_linear,adjugate_mul_distrib,adj]
  simp only [transpose_mul,transpose_transpose,Matrix.mul_assoc]

/-- A spectral germ of a physical inverse placement pulls back to a smooth ordered spectral germ. -/
theorem rotor_inverse_spectrum (d : V) (U : Mat) (ort : U.transpose*U=1) (det : U.det=1)
    (H : V→V) (A : V→Mat) (x : V) (a : spectralGerm d (inverseStrain H) A (U.mulVec x))
    (df : ∀ᶠ y in 𝓝 (U.mulVec x),DifferentiableAt ℝ H y) :
    spectralGerm d (inverseStrain (H ∘ U.mulVec)) (fun y=>U.transpose*A (U.mulVec y)) x := by
  have ct:= (Cartesian.linear U).continuous.continuousAt (x:=x)
  filter_upwards [ct.eventually a,ct.eventually df] with y hy dy
  simp only [Cartesian.linear_apply] at hy dy
  refine ⟨?_,?_,?_⟩
  · simp only [transpose_mul,transpose_transpose,Matrix.mul_assoc,←Matrix.mul_assoc U U.transpose,
      mul_eq_one_comm.mp ort,one_mul,hy.1]
  · rw [rotor_inverse_strain U ort det H y dy,hy.2.1]
    simp only [BlockStress.conjugate,transpose_mul,transpose_transpose,Matrix.mul_assoc]
  · intro i j
    change ContDiffAt ℝ ∞ (fun w=>∑ k,U.transpose i k*A (U.mulVec w) k j) y
    exact ContDiffAt.sum (fun k _=>contDiffAt_const.mul ((hy.2.2 k j).comp y (Cartesian.linear U).contDiff.contDiffAt))

/-- Two measured frames related only by a rotated inverse germ have identical bracket size.
Their chosen eigenvectors may have different signs. -/
theorem rotated_inverse_bracket_eq {d d' : V} (same : d'=d) (inj : Function.Injective d)
    (U : Mat) (ort : U.transpose*U=1) (det : U.det=1) (f : BasedFrame d) (h : BasedFrame d')
    (mark : U.mulVec h.point=f.point)
    (germ : inverseCoord h.chart =ᶠ[𝓝 h.point] inverseCoord f.chart ∘ U.mulVec) :
    ‖brackets h.state‖=‖brackets f.state‖ := by
  subst d'
  let H:=inverseCoord f.chart
  have spec:= (actual_intrinsic_bracket inj f (H:=H) EventuallyEq.rfl).1
  have inside:=f.chart.openTarget.mem_nhds (f.chart.mapsTo _ f.chart.hasBase)
  have df : ∀ᶠ y in 𝓝 f.point,DifferentiableAt ℝ H y:=by
    filter_upwards [inside] with y hy
    exact (f.chart.smoothInverse.contDiffAt (f.chart.openTarget.mem_nhds hy)).differentiableAt (by simp)
  have cov:=rotor_inverse_spectrum d U ort det H f.axes h.point (mark.symm ▸ spec) (mark.symm ▸ df)
  have eq:=frameBracketNorm_eq inj (actual_intrinsic_bracket inj h germ).1 cov
  have reg (i) : DifferentiableAt ℝ (eigenFrame d f.axes i) (U.mulVec h.point):=by
    rw [mark]
    exact (contDiffAt_pi.mpr fun j=>(spec.self_of_nhds.2.2 j i).mul contDiffAt_const : ContDiffAt ℝ ∞ _ _).differentiableAt (by simp)
  rw [←frameBracketNorm_at_mark,eq]
  unfold frameBracketNorm
  rw [show eigenFrame d (fun y=>U.transpose*f.axes (U.mulVec y))=_ from funext (rotor_eigenframe d U f.axes)] 
  rw [rotor_measured d U ort _ _ reg,mark]
  exact frameBracketNorm_at_mark f

end
end Ericksen.Plane.Dilation
