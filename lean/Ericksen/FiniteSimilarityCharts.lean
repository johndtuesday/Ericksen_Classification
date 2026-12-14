import Ericksen.UnitShellProjectorRates
import Ericksen.SimilarityPosedGerm
import Ericksen.AlignmentDilation

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- A simultaneous flow step, including independent source and target centers, has an actual
based incompressible chart with the same ordered spectrum. Its forward map agrees everywhere
with the explicitly conjugated representative. No upper bound on the finite time is needed. -/
theorem finite_similarity_chart {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (Y D : Generator 1) (p q : V) (t : ℝ) :
    ∃ h : BasedFrame d,h.chart.base.coords=properRay Y p f.chart.base.coords t ∧
      placed h.chart=fun y=>properRay D q (placed f.chart (properRay Y p y (-t))) t := by
  let s:=Real.exp (-t)
  have nz : s≠0:=Real.exp_ne_zero _
  have inv : s⁻¹=Real.exp t:=by simp [s,Real.exp_neg]
  let g:=dilationFrame f s nz
  let A:=rotationMatrix (sphereRotation 0 Y.spin) (-t)
  let B:=rotationMatrix (sphereRotation 0 D.spin) t
  let P : SourcePose:=⟨A,orthogonal ..,rotation_det ..,s⁻¹ • p-A.mulVec p⟩
  let Q : SourcePose:=⟨B.transpose,by simpa [B] using mul_eq_one_comm.mp (orthogonal (sphereRotation 0 D.spin) t),
    by simp [B,rotation_det],s⁻¹ • q-B.transpose.mulVec q⟩
  have source (y : V) : s • P.act y=properRay Y p y (-t):=by
    change s • (A.mulVec y+(s⁻¹ • p-A.mulVec p))=_
    simp only [A,matrix_action,properRay,map_sub,smul_add,smul_sub,smul_inv_smul₀ nz];dsimp [s];abel
  have target (v : V) : Q.back (s⁻¹ • v)=properRay D q v t:=by
    change B.transpose.transpose.mulVec (s⁻¹ • v-(s⁻¹ • q-B.transpose.mulVec q))=_
    rw [transpose_transpose,sub_sub_eq_add_sub, mulVec_sub,mulVec_add,mulVec_mulVec,mul_eq_one_comm.mp (orthogonal _ _),one_mulVec]
    simp only [mulVec_smul,B,matrix_action,properRay,map_sub,smul_sub,inv];abel
  let x:=properRay Y p f.chart.base.coords t
  have mark : P.act x=g.chart.base.coords:=by
    apply smul_right_injective V nz
    change s • P.act x=s • g.chart.base.coords
    rw [source,show g.chart.base.coords=s⁻¹ • f.chart.base.coords from rfl,smul_inv_smul₀ nz]
    rw [show x=properRay Y p f.chart.base.coords t from rfl,←proper_ray_add,neg_add_cancel];simp [properRay,rotation_zero]
  obtain ⟨h,base,eq⟩:=based_paired_pose g pos inj P Q x mark
  refine ⟨h,base,?_⟩
  funext y
  rw [eq]
  change Q.back (s⁻¹ • placed f.chart (s • P.act y))=_
  rw [source,target]

/-- The derivative of a transported placement intertwines the two finite rotations at the
marks. The common exponential scale cancels. Germ agreement is sufficient. -/
theorem finite_similarity_derivative {d : V} (f h : BasedFrame d) (Y D : Generator 1) (p q : V) (t : ℝ)
    (base : h.chart.base.coords=properRay Y p f.chart.base.coords t)
    (transport : placed h.chart =ᶠ[𝓝 h.chart.base.coords] fun y=>properRay D q (placed f.chart (properRay Y p y (-t))) t)
    (v : V) :
    fderiv ℝ (placed h.chart) h.chart.base.coords (linearPart (sphereRotation 0 Y.spin) t v)=
      linearPart (sphereRotation 0 D.spin) t (fderiv ℝ (placed f.chart) f.chart.base.coords v) := by
  let x:=f.chart.base.coords
  have back (y : V) : properRay Y p (properRay Y p y t) (-t)=y:=by rw [←proper_ray_add,neg_add_cancel];simp [properRay,rotation_zero]
  have eq : (fun y=>placed h.chart (properRay Y p y t)) =ᶠ[𝓝 x] fun y=>properRay D q (placed f.chart y) t:=by
    rw [base] at transport
    filter_upwards [(proper_ray_position Y p t x).continuousAt.eventually transport] with y hy
    simpa only [back] using hy
  have df:=(f.chart.smooth.contDiffAt (f.chart.openSource.mem_nhds f.chart.hasBase)).differentiableAt (by simp)
  have dh:=(h.chart.smooth.contDiffAt (h.chart.openSource.mem_nhds h.chart.hasBase)).differentiableAt (by simp)
  rw [base] at dh ⊢
  have lhs:=dh.hasFDerivAt.comp x (proper_ray_position Y p t x)
  have rhs:=(proper_ray_position D q t _).comp x df.hasFDerivAt
  apply smul_right_injective V (Real.exp_ne_zero t)
  simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply,map_smul] using
    DFunLike.congr_fun (lhs.unique (rhs.congr_of_eventuallyEq eq)) v

end
end Ericksen.Plane.Dilation
