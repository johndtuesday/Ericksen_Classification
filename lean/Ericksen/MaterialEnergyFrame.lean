import Ericksen.EndpointTwistGerm

namespace Ericksen.Plane.Meridian
open Set Filter Topology Local Phase Frame Cartesian Matrix
open scoped ContDiff
noncomputable section

/-- Pull the actual spatial principal columns back through the transposed
deformation gradient, normalized by the fixed principal stretches. This
constructs a smooth material eigenframe on a neighborhood of the base. -/
theorem based_material_spectral_germ {d : V} (s : BasedFrame d) (pos : ∀ i,0<d i) :
    ∃ A : V → Mat,spectralGerm d (placementGram (placed s.chart)) A s.chart.base.coords := by
  let f := placed s.chart
  let D := diagonal (fun i => Real.sqrt (d i))
  let I := diagonal (fun i => (Real.sqrt (d i))⁻¹)
  let A := fun x => (jac f x).transpose*s.axes (f x)*I
  have inv : D*I=1 := by
    rw [diagonal_mul_diagonal]; simp [mul_inv_cancel₀ (Real.sqrt_pos.mpr (pos _)).ne',diagonal_one]
  have dt : D.transpose=D := diagonal_transpose _
  have square : D*D=diagonal d := by
    rw [diagonal_mul_diagonal]; apply congrArg diagonal; funext i; exact Real.mul_self_sqrt (pos _).le
  have src := s.chart.openSource.mem_nhds s.chart.hasBase
  have ct : Tendsto f (𝓝 s.chart.base.coords) (𝓝 s.point) := (s.chart.smooth.contDiffAt src).continuousAt.tendsto
  refine ⟨A,?_⟩
  filter_upwards [src,ct.eventually s.frame] with x hx sp
  have spec : jac f x*(jac f x).transpose=BlockStress.conjugate (s.axes (f x)) (diagonal d) := by
    have h:=sp.2.2.1
    change (let J:=gradient s.chart.place (s.chart.inverse (s.chart.place ⟨x⟩)).coords; J*J.transpose)=_ at h
    rwa [s.chart.leftInv _ hx] at h
  obtain ⟨W,wo,fac⟩ := spectral_rotation_factor d pos (jac f x) _ sp.2.1 spec
  change s.axes (f x)*D*W=jac f x at fac
  have read : A x=W.transpose := by
    calc
      _=W.transpose*(D*((s.axes (f x)).transpose*s.axes (f x))*I) := by
        simp only [A,←fac,transpose_mul,dt,Matrix.mul_assoc]
      _=W.transpose := by rw [sp.2.1,mul_one,inv,mul_one]
  refine ⟨by rw [read,transpose_transpose,mul_eq_one_comm.mp wo],?_,?_⟩
  · change (jac f x).transpose*jac f x=_
    calc
      _=W.transpose*(D*((s.axes (f x)).transpose*s.axes (f x))*D)*W := by
        simp only [placementGram,←fac,transpose_mul,dt,Matrix.mul_assoc]
      _=_ := by rw [sp.2.1,mul_one,square,read]; rfl
  · intro i j
    have sf : ContDiffAt ℝ ∞ f x := s.chart.smooth.contDiffAt (s.chart.openSource.mem_nhds hx)
    have dj (a b : Fin 3) : ContDiffAt ℝ ∞ (fun z => jac f z a b) x :=
      (contDiff_apply ℝ ℝ a).contDiffAt.comp x
        ((sf.fderiv_right (m:=∞) (by simp)).clm_apply (contDiffAt_const (c:=(basisVector b : V))))
    have ax (a b : Fin 3) := (sp.2.2.2 a b).comp x sf
    change ContDiffAt ℝ ∞ (fun z => ((jac f z).transpose*s.axes (f z)*I) i j) x
    simp only [I,mul_diagonal]
    simp only [mul_apply,transpose_apply]
    exact (ContDiffAt.sum fun k _ => (dj k i).mul (ax k j)).mul contDiffAt_const

end
end Ericksen.Plane.Meridian
