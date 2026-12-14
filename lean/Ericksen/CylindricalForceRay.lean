import Ericksen.MarkedRotationPose

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Matrix Local Phase Frame Cartesian OrbitPair

/-- The measured material pullback has the same trace and squared reading
as the spatial ruler at the corresponding point. -/
theorem based_material_readings {d : V} (f : BasedFrame d) :
    fixedReadings f.chart (tr (diagonal d)) (squaredReading (diagonal d)) := by
  let c:=f.chart
  have ct:ContinuousAt (placed c) c.base.coords := (c.smooth.contDiffAt (c.openSource.mem_nhds c.hasBase)).continuousAt
  filter_upwards [ct.eventually f.frame,c.openSource.mem_nhds c.hasBase] with x fr hx
  have df: DifferentiableAt ℝ (placed c) x := (c.smooth.contDiffAt (c.openSource.mem_nhds hx)).differentiableAt (by simp)
  let J:=jac (placed c) x
  have g:pullMetric (placed c) x=J.transpose*J := by rw [pullMetric,chartJac_eq df]
  have B:spatialB c (placed c x)=J*J.transpose := by
    unfold spatialB; change (let J := gradient c.place (c.inverse (c.place ⟨x⟩)).coords; J*J.transpose)=_; rw [c.leftInv _ hx]; rfl
  have eq:=fr.2.2.1
  change spatialB c (placed c x)=_ at eq
  rw [B] at eq
  rw [g]
  constructor
  · rw [show tr (J.transpose*J)=tr (J*J.transpose) from trace_mul_comm _ _,eq,trace_orthogonal _ _ fr.2.1]
  · calc
      squaredReading (J.transpose*J) = squaredReading (J*J.transpose) := by
        rw [squared_eq_trace,squared_eq_trace,transpose_mul,transpose_transpose,transpose_mul,transpose_transpose]
        change ((J.transpose*J)*(J.transpose*J)).trace= ((J*J.transpose)*(J*J.transpose)).trace
        simp only [Matrix.mul_assoc]; rw [trace_mul_comm J.transpose]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [eq,squared_orthogonal _ _ fr.2.1]

/-- On the canonical radial ray, an affine orbit Gram block, constant
spectrum and the actual two force equations determine the full tensor.
The image of the axial generator can be any Euclidean Killing field. -/
theorem physical_ray_tensor (c : Chart) (inc : incompressible c) (L S : ℝ) (spec : fixedReadings c L S)
    (h k : Generator 0) {R : ℝ} (pos : 0<R) (base : c.base.coords=ray 0 R)
    (pair : ∀ᶠ x in 𝓝 c.base.coords,fderiv ℝ (placed c) x (angularGenerator.field x)=h.field (placed c x))
    (ax : ∀ᶠ x in 𝓝 c.base.coords,fderiv ℝ (placed c) x (basisVector 2)=k.field (placed c x))
    (a b m n e f : ℝ)
    (block : ∀ᶠ r in 𝓝 R,let H:=pullMetric (placed c) (ray 0 r)
      r^2*H 1 1=a+b*r^2 ∧ r*H 2 1=m+n*r^2 ∧ H 2 2=e+f*r^2) :
    ∃ u : ℝ,∀ᶠ r in 𝓝 R,pullMetric (placed c) (ray 0 r)=symTensor (L-b-e) u 0 b 0 e := by
  let H:=fun r => pullMetric (placed c) (ray 0 r)
  let U:=fun r => H r 1 0
  let W:=fun r => H r 2 0
  have vel (r : ℝ) : angularGenerator.field (ray 0 r)=r • basisVector 1 := by
    rw [angular_model]; ext i; fin_cases i <;> simp [model,ray,basisVector]
  have rot₁ : angularGenerator.rotation (basisVector 1)=(-1:ℝ) • basisVector 0 := by
    ext i; fin_cases i <;> simp [angularGenerator,SourcePose.linear,basisVector,mulVec,Fin.sum_univ_three,dotProduct]
  have rot₂ : angularGenerator.rotation (basisVector 2)=0 := by
    ext i; fin_cases i <;> simp [angularGenerator,SourcePose.linear,basisVector,mulVec,Fin.sum_univ_three,dotProduct]
  obtain ⟨P,Q,force⟩:=ray_force_equations c inc angularGenerator h k 0 R 1 id base vel rot₁ rot₂ ax pair
  have path : Tendsto (ray 0) (𝓝 R) (𝓝 c.base.coords) := base ▸ (ray_derivative 0 R).continuousAt.tendsto
  have spectral := path.eventually spec
  refine ⟨P/2,cylindrical_orbit_rigidity H U W R L S P Q a b m n e f pos ?_ ?_ (spectral.mono fun _ h => h.2)⟩
  · filter_upwards [block,spectral,isOpen_ne.mem_nhds pos.ne'] with r bl sp nz
    obtain ⟨aa,mm,dd⟩:=bl
    have A : H r 1 1=(a+b*r^2)/r^2 := (eq_div_iff (pow_ne_zero _ nz)).2 ((mul_comm _ _).trans aa)
    have M : H r 2 1=(m+n*r^2)/r := (eq_div_iff nz).2 ((mul_comm _ _).trans mm)
    have D : H r 2 2=e+f*r^2 := dd
    have trc : H r 0 0+H r 1 1+H r 2 2=L := by simpa only [tr,Fin.sum_univ_three] using sp.1
    have T : H r 0 0=L-(a+b*r^2)/r^2-(e+f*r^2) := by linarith
    have sym (i j : Fin 3) : H r i j=H r j i := pullMetric_symmetric _ _ i j
    ext i j; fin_cases i <;> fin_cases j <;> simp [symTensor,U,W,T,A,M,D,sym 0 1,sym 0 2,sym 1 2]
  · filter_upwards [force,isOpen_ne.mem_nhds pos.ne'] with r h nr
    refine ⟨h.1,h.2.1,by simpa only [id_eq,mul_one,one_mul] using h.2.2.1,?_⟩
    have t : r*deriv W r+W r=r*Q := by simpa only [id_eq,one_mul] using h.2.2.2
    field_simp [nr]; linarith

end
end Ericksen.Plane
