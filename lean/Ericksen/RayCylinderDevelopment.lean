import Ericksen.PolarOrbitMetric
import Ericksen.CylinderMetricCalibration

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Matrix Local Phase Frame Cartesian OrbitPair Meridian

/-- A regular incompressible Cartesian derivative gives positive angular
and height readings and determinant one for the measured block. -/
theorem physical_cylinder_block {F : V → V} {x : V} (df : DifferentiableAt ℝ F x)
    (vol : (jac F x).det=1) (l u b e : ℝ) (shape : pullMetric F x=symTensor l u 0 b 0 e) :
    0<b ∧ 0<e ∧ (l*b-u^2)*e=1 := by
  let J:=jac F x
  have eq : J.transpose*J=symTensor l u 0 b 0 e := by rwa [pullMetric,chartJac_eq df] at shape
  have unit : IsUnit J := (Matrix.isUnit_iff_isUnit_det _).mpr (by change IsUnit (jac F x).det; rw [vol]; exact isUnit_one)
  have pos (i : Fin 3) : 0<(J.transpose*J) i i := by
    let v:=J.mulVec (basisVector i)
    have nv : v≠0 := by
      intro zero
      have z : basisVector i=(0 : V) := (mulVec_injective_iff_isUnit.mpr unit) (zero.trans (mulVec_zero _).symm)
      simpa [basisVector] using congrFun z i
    have entries : v=fun j=>J j i := by ext j; simp [v,mulVec,dotProduct,basisVector]
    have vv : 0<dotProduct v v := lt_of_le_of_ne (Finset.sum_nonneg (fun k _=>mul_self_nonneg (v k)))
      (Ne.symm fun z => nv (dotProduct_self_eq_zero.mp z))
    simpa only [entries,dotProduct,mul_apply,transpose_apply] using vv
  have p1:=pos 1; have p2:=pos 2; rw [eq] at p1 p2
  have determinant:=congrArg Matrix.det eq
  rw [det_mul,det_transpose,show J.det=1 from vol,one_mul] at determinant
  refine ⟨p1,p2,?_⟩
  simp [symTensor,det_fin_three] at determinant
  linear_combination -determinant

/-- The Gram tensor on the radial section determines its full polar
parameter Gram germ for the matched pair. -/
theorem measured_polar_block (c : Chart) {R : ℝ} (base : c.base.coords=ray 0 R) (h k : Generator 0)
    (pair : ∀ᶠ x in 𝓝 c.base.coords,fderiv ℝ (placed c) x (angularGenerator.field x)=h.field (placed c x))
    (ax : ∀ᶠ x in 𝓝 c.base.coords,fderiv ℝ (placed c) x (basisVector 2)=k.field (placed c x))
    {T : Mat} (raylaw : ∀ᶠ r in 𝓝 R,pullMetric (placed c) (ray 0 r)=T) :
    ∀ᶠ z in 𝓝 (ray 0 R),pullMetric (placed c ∘ F3.source) z=
      (F3.scaleColumns (z 0)).transpose*T*F3.scaleColumns (z 0) := by
  have path : Tendsto (ray 0) (𝓝 R) (𝓝 c.base.coords) := base ▸ (ray_derivative 0 R).continuousAt.tendsto
  have rayMetric : ∀ᶠ r in 𝓝 R,pullMetric (placed c ∘ F3.source) (ray 0 r)=
      (F3.scaleColumns r).transpose*T*F3.scaleColumns r := by
    filter_upwards [raylaw,path.eventually (c.openSource.mem_nhds c.hasBase)] with r eq src
    let x:=ray 0 r
    have pt : F3.source x=x := by ext i; fin_cases i <;> simp [F3.source,x,ray,cyl]
    have df : DifferentiableAt ℝ (placed c) (F3.source x) := by rw [pt]; exact (c.smooth.contDiffAt (c.openSource.mem_nhds src)).differentiableAt (by simp)
    have dg := (cylinder_smooth x).differentiableAt (by norm_num)
    have J : jac F3.source x=F3.scaleColumns r := by rw [F3.source_jac]; simp [x,ray,F3.rotation,show (!![1,0,0;0,1,0;0,0,1] : Mat)=1 by ext i j; fin_cases i <;> fin_cases j <;> rfl]
    have comp : pullMetric (placed c ∘ F3.source) x=(jac F3.source x).transpose*pullMetric (placed c) (F3.source x)*jac F3.source x := by
      simp only [pullMetric,chartJac_eq (df.comp x dg),jac_comp _ _ _ df dg,chartJac_eq df,transpose_mul,Matrix.mul_assoc]
    exact comp.trans (by rw [pt,J,show pullMetric (placed c) x=T from eq])
  have proj: Tendsto (fun z : V=>z 0) (𝓝 (ray 0 R)) (𝓝 R) := (continuous_apply (0 : Fin 3)).continuousAt.tendsto
  filter_upwards [polar_metric_from_ray c base h k pair ax,proj.eventually rayMetric] with _ same val
  exact same.trans val

/-- Integrate the measured cylindrical Gram germ by uniqueness of regular
Euclidean developments. The fixed target motion works on one open box. -/
theorem log_development_of_ray (c : Chart) (inc : incompressible c) {R : ℝ} (pos : 0<R)
    (base : c.base.coords=ray 0 R) (h k : Generator 0)
    (pair : ∀ᶠ x in 𝓝 c.base.coords,fderiv ℝ (placed c) x (angularGenerator.field x)=h.field (placed c x))
    (ax : ∀ᶠ x in 𝓝 c.base.coords,fderiv ℝ (placed c) x (basisVector 2)=k.field (placed c x))
    {l u b e : ℝ} (raylaw : ∀ᶠ r in 𝓝 R,pullMetric (placed c) (ray 0 r)=symTensor l u 0 b 0 e) :
    ∃ (A M K E : ℝ) (t : Motion),0<A ∧ A^2*M*E=1 ∧
      ∀ᶠ z in 𝓝 (ray 0 R),placed c (F3.source z)=t.act (cyl (A*z 0) (M*z 1+K*Real.log (z 0)) (E*z 2)) := by
  let o:=ray 0 R
  let F:=placed c ∘ F3.source
  have mark : F3.source o=c.base.coords := by rw [base]; ext i; fin_cases i <;> simp [F3.source,o,ray,cyl]
  have reg : ContDiffAt ℝ 2 (placed c) c.base.coords := (c.smooth.contDiffAt (c.openSource.mem_nhds c.hasBase)).of_le (by decide)
  obtain ⟨N,_,mem,_,iso⟩:=inc.1
  have vol : (jac (placed c) c.base.coords).det=1 := iso _ mem
  have T:=physical_cylinder_block (reg.differentiableAt (by norm_num)) vol l u b e (base ▸ raylaw.self_of_nhds)
  obtain ⟨A,M,K,E,pA,volume,gram⟩:=fit_cylinder_metric l u b e T.1 T.2.1 T.2.2
  let G:=cylinderProfile A M K E 0 (fun _=>0)
  have smooth : ContDiffAt ℝ 2 G o:=log_model_smooth A M K E pos
  have sf : ContDiffAt ℝ 2 F o:=(mark ▸ reg).comp o (cylinder_smooth o)
  have metric : pullMetric F =ᶠ[𝓝 o] pullMetric G := by
    filter_upwards [measured_polar_block c base h k pair ax raylaw,
      (continuous_apply (0 : Fin 3)).continuousAt (x:=o) |>.eventually (lt_mem_nhds (show 0<o 0 from pos))] with z val hz
    exact val.trans (by rw [←gram]; exact (log_model_polar_metric A M K E hz).symm)
  have detF : (jac F o).det=R := by
    rw [show F=placed c ∘ F3.source from rfl,jac_comp _ _ _ (mark ▸ reg.differentiableAt (by norm_num))
      ((cylinder_smooth _).differentiableAt (by norm_num)),det_mul,mark,vol,one_mul,F3.source_jac,det_mul,F3.rotation_det,one_mul]
    simp [F3.scaleColumns,det_fin_three,o,ray]
  have detG : (jac G o).det≠0 := by
    intro zero
    have eq:=congrArg Matrix.det metric.self_of_nhds
    simp only [pullMetric,chartJac_eq (sf.differentiableAt (by norm_num)),chartJac_eq (smooth.differentiableAt (by norm_num)),det_mul,det_transpose,zero,detF,mul_zero] at eq
    exact (mul_ne_zero pos.ne' pos.ne') eq
  obtain ⟨t,agree⟩:=developments_rigid F G o sf smooth detG metric
  refine ⟨A,M,K,E,t,pA,volume,?_⟩
  simpa only [F,G,Function.comp_apply,cylinderProfile,add_zero] using agree

end
end Ericksen.Plane
