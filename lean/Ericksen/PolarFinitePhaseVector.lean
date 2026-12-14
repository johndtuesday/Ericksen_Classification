import Ericksen.PolarSimilarityCovector

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- At the marks of two physical charts whose placements agree by finite
similarity transport, the two Jacobian matrices intertwine the finite rotations. -/
theorem pole_chart_jacobians {d : V} (f h : BasedFrame d) (Y D : Generator 1) (q : V) (t : ℝ)
    (mark : h.chart.base.coords=properRay Y 0 f.chart.base.coords t)
    (eq : placed h.chart =ᶠ[𝓝 h.chart.base.coords] polarTransport Y D q t (placed f.chart)) :
    chartJac (placed h.chart) h.chart.base.coords * rotationMatrix (sphereRotation 0 Y.spin) t=
      rotationMatrix (sphereRotation 0 D.spin) t * chartJac (placed f.chart) f.chart.base.coords := by
  have df : DifferentiableAt ℝ (placed f.chart) f.chart.base.coords:=(f.chart.smooth.contDiffAt (f.chart.openSource.mem_nhds f.chart.hasBase)).differentiableAt (by decide)
  have dh : DifferentiableAt ℝ (placed h.chart) h.chart.base.coords:=(h.chart.smooth.contDiffAt (h.chart.openSource.mem_nhds h.chart.hasBase)).differentiableAt (by decide)
  have mat (v : V) : (chartJac (placed h.chart) h.chart.base.coords * rotationMatrix (sphereRotation 0 Y.spin) t).mulVec v=
      (rotationMatrix (sphereRotation 0 D.spin) t * chartJac (placed f.chart) f.chart.base.coords).mulVec v:=by
    rw [←mulVec_mulVec,←mulVec_mulVec,matrix_action,matrix_action,chartJac_eq df,chartJac_eq dh,mat_action,mat_action]
    exact finite_similarity_derivative f h Y D 0 q t mark eq v
  ext i j;simpa [mulVec,dotProduct,basisVector] using congrFun (mat (basisVector j)) i

/-- The full relative vector at a transported chart mark is the original vector
rotated by the source flow and divided by its length dilation. Both centered
velocities and the target position are read from these same two charts. -/
theorem pole_chart_relative_transport {d : V} (f h : BasedFrame d) (Y D : Generator 1) (q : V) (t : ℝ)
    (cy : Y.field 0=0) (cd : D.field q=0)
    (mark : h.chart.base.coords=properRay Y 0 f.chart.base.coords t)
    (eq : placed h.chart =ᶠ[𝓝 h.chart.base.coords] polarTransport Y D q t (placed f.chart)) :
    poleRelativeVector (placed h.chart) Y D h.chart.base.coords=
      (Real.exp t)⁻¹ • (rotationMatrix (sphereRotation 0 Y.spin) t).mulVec
        (poleRelativeVector (placed f.chart) Y D f.chart.base.coords) := by
  have value : placed h.chart h.chart.base.coords=properRay D q (placed f.chart f.chart.base.coords) t:=by
    rw [eq.self_of_nhds,polarTransport,mark,polar_ray_back]
  have source := proper_ray_velocity Y 0 f.chart.base.coords cy t
  rw [←mark] at source
  simp only [poleRelativeVector,value,proper_ray_velocity D q _ cd t,source]
  rw [proper_relative_time_transform _ _ _ _ _ _ _ _ (pole_chart_jacobians f h Y D q t mark eq),mulVec_neg,smul_neg]

/-- The two Cartesian readings of a vector in the transverse plane of a specified ruler. -/
def polePlaneComponents (U : Mat) (b : V) : P := fun i=>U.transpose.mulVec b i.castSucc

/-- A rotation fixing the posed axial vector preserves the transverse amplitude,
including vectors with a nonzero axial component. -/
theorem pole_fixed_axis_amplitude (U Q : Mat) (ou : U.transpose*U=1) (oq : Q.transpose*Q=1)
    (axis : Q.mulVec (U.mulVec (basisVector 2))=U.mulVec (basisVector 2)) (v : V) :
    polePlaneAmplitude (polePlaneComponents U (Q.mulVec v))=polePlaneAmplitude (polePlaneComponents U v) := by
  have iso (M : Mat) (orth : M.transpose*M=1) (a b : V) : dot (M.mulVec a) (M.mulVec b)=dot a b:=by
    change dotProduct _ _=_;rw [dotProduct_mulVec,←mulVec_transpose,mulVec_mulVec,orth,one_mulVec];rfl
  have ut : U.transpose.transpose*U.transpose=1:=by simpa using mul_eq_one_comm.mp ou
  let a:=U.transpose.mulVec (Q.mulVec v)
  let b:=U.transpose.mulVec v
  have full : dot a a=dot b b:=by dsimp [a,b];rw [iso _ ut,iso _ ut,iso _ oq]
  have last (x : V) : U.transpose.mulVec x 2=dot (U.mulVec (basisVector 2)) x:=by
    change _=dotProduct _ _
    rw [dotProduct_comm,dotProduct_mulVec,←mulVec_transpose]
    simp [basisVector,dotProduct]
  have ax : a 2=b 2:=by
    change U.transpose.mulVec _ 2=U.transpose.mulVec _ 2
    rw [last,last,←axis,iso _ oq,axis]
  change Real.sqrt ((a 0)^2+(a 1)^2)=Real.sqrt ((b 0)^2+(b 1)^2)
  congr 1
  simp only [dot,dotProduct,Fin.sum_univ_three,ax] at full
  nlinarith only [full]

/-- Positive dilations multiply the transverse phase amplitude by the same factor. -/
theorem pole_plane_amplitude_smul (U : Mat) (v : V) (k : ℝ) (pk : 0≤k) :
    polePlaneAmplitude (polePlaneComponents U (k • v))=k*polePlaneAmplitude (polePlaneComponents U v) := by
  simp only [polePlaneAmplitude,polePlaneComponents,mulVec_smul,Pi.smul_apply,smul_eq_mul,mul_pow,←mul_add]
  rw [Real.sqrt_mul (sq_nonneg k),Real.sqrt_sq pk]

/-- Spin alignment fixes the axial ruler for every time, including zero spin. -/
theorem pole_spin_fixed_ruler (Y : Generator 1) (U : Mat) (ω : ℝ) (spin : Y.spin=ω • U.mulVec (basisVector 2)) (t : ℝ) :
    (rotationMatrix (sphereRotation 0 Y.spin) t).mulVec (U.mulVec (basisVector 2))=U.mulVec (basisVector 2) := by
  rw [matrix_action]
  apply spin_kernel_fixed
  rw [Y.rotation_eq_cross,spin,map_smul,LinearMap.smul_apply,cross_self,smul_zero]

end
end Ericksen.Plane.Dilation
