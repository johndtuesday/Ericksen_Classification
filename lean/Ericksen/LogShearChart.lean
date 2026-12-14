import Ericksen.ReciprocalChart
import Ericksen.IsochoricInverseChart
import Ericksen.RotationSpectrumContinuation
import Ericksen.ListedCylinderTwists
import Ericksen.Sufficiency
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

namespace Ericksen.Plane.Meridian
open Set Filter Topology Local Phase Frame Cartesian Matrix
open scoped ContDiff
noncomputable section

/-- Constant deformation gradient between the two moving orthonormal
cylindrical frames of a logarithmic shear. -/
def logShearBlock (a κ σ b : ℝ) : Mat := !![a,0,0;a*σ,a*κ,0;0,0,b]

/-- Recover the Cartesian derivative from local polar placement agreement
at any regular mark, including independent axial and angular origins. -/
theorem log_shear_cartesian_gradient {f : V → V} {q : V} {a κ σ b δ h : ℝ}
    (hr : 0<q 0) (df : DifferentiableAt ℝ f (F3.source q))
    (agree : f ∘ F3.source =ᶠ[𝓝 q] cylinderProfile a κ σ b δ (fun _ => h)) :
    jac f (F3.source q)=F3.rotation (κ*q 1+σ*Real.log (q 0)+δ)*
      logShearBlock a κ σ b*(F3.rotation (q 1)).transpose := by
  have chain : jac f (F3.source q)*jac F3.source q=jac (cylinderProfile a κ σ b δ (fun _ => h)) q := by
    rw [←jac_comp _ _ _ df ((F3.source_smooth q).differentiableAt le_rfl)]
    ext i j; exact congrArg (fun L : V →L[ℝ] V => L (basisVector j) i) agree.fderiv_eq
  have cancel : F3.scaleColumns (q 0)*F3.scaleColumns (q 0)⁻¹=1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [F3.scaleColumns,mul_apply,Fin.sum_univ_three,one_apply,hr.ne']
  have eq := congrArg (fun M : Mat => M*F3.scaleColumns (q 0)⁻¹) chain
  dsimp only at eq
  rw [F3.source_jac,Matrix.mul_assoc,Matrix.mul_assoc,cancel,mul_one,
    cylinder_profile_jac _ _ _ _ _ _ hr (differentiableAt_const h),deriv_const] at eq
  rw [show F3.rotation _*logShearBlock a κ σ b=_ from eq.symm,
    Matrix.mul_assoc,mul_eq_one_comm.mp (F3.rotation_transpose_mul _),mul_one]

/-- Single-valued Cartesian realization with unit angular winding. -/
def cartesianLogShear (a σ b : ℝ) (x : V) : V :=
  let t := (σ/2)*Real.log (radiusSq x)
  ![a*(x 0*Real.cos t-x 1*Real.sin t),a*(x 1*Real.cos t+x 0*Real.sin t),b*x 2]

theorem cartesian_log_shear_analytic (a σ b : ℝ) : AnalyticOnNhd ℝ (cartesianLogShear a σ b)
    {x | 0<radiusSq x} := by
  intro x hx
  have pr (i : Fin 3) := (ContinuousLinearMap.proj i : V →L[ℝ] ℝ).analyticAt x
  have rad : AnalyticAt ℝ radiusSq x := ((pr 0).mul (pr 0)).add ((pr 1).mul (pr 1))
  let t := fun z => (σ/2)*Real.log (radiusSq z)
  have ta : AnalyticAt ℝ t x := analyticAt_const.mul ((analyticAt_log hx).comp rad)
  have co := (Real.contDiff_cos (n:=ω)).contDiffAt.analyticAt.comp ta
  have si := (Real.contDiff_sin (n:=ω)).contDiffAt.analyticAt.comp ta
  apply analyticAt_pi_iff.mpr
  intro i
  fin_cases i
  · exact analyticAt_const.mul (((pr 0).mul co).sub ((pr 1).mul si))
  · exact analyticAt_const.mul (((pr 1).mul co).add ((pr 0).mul si))
  · exact analyticAt_const.mul (pr 2)

theorem cartesian_log_shear_polar (a σ b : ℝ) (q : V) :
    cartesianLogShear a σ b (F3.source q)=cylinderProfile a 1 σ b 0 (fun _ => 0) q := by
  have r : radiusSq (F3.source q)=(q 0)^2 := BlockStress.radius_cyl _ _ _
  rw [cartesianLogShear,r,Real.log_pow]
  ext i; fin_cases i <;>
    simp [F3.source,cyl,cylinderProfile,Real.cos_add,Real.sin_add,show σ/2*(2*Real.log (q 0))=σ*Real.log (q 0) by ring] <;> ring

/-- Every positive-radius mark of the explicit unit-winding, signed
unit-volume shear belongs to a regular oriented incompressible chart. -/
theorem log_shear_chart (a σ b : ℝ) (ha : 0<a) (vol : a^2*b=1) {q : V} (hr : 0<q 0) :
    ∃ c : Chart,F3.source q=c.base.coords ∧ placed c=cartesianLogShear a σ b ∧ incompressible c := by
  let f := cartesianLogShear a σ b
  have polar (p : V) : f ∘ F3.source =ᶠ[𝓝 p] cylinderProfile a 1 σ b 0 (fun _ => 0) :=
    Filter.Eventually.of_forall fun z => cartesian_log_shear_polar _ _ _ z
  have near : ∀ᶠ x in 𝓝 (F3.source q),0<radiusSq x ∧ (jac f x).det=1 := by
    rw [←F3.source_map_nhds q hr]
    change ∀ᶠ p in 𝓝 q,0<radiusSq (F3.source p) ∧ _
    filter_upwards [(continuous_apply (0:Fin 3)).continuousAt.eventually (lt_mem_nhds hr)] with p hp
    have pos : 0<radiusSq (F3.source p) := (BlockStress.radius_cyl ..) ▸ sq_pos_of_pos hp
    refine ⟨pos,?_⟩
    rw [log_shear_cartesian_gradient hp ((cartesian_log_shear_analytic a σ b _ pos).differentiableAt) (polar p)]
    simp only [det_mul,det_transpose,F3.rotation_det,one_mul,mul_one]
    simpa [logShearBlock,det_fin_three,pow_two,mul_assoc] using vol
  obtain ⟨U,sub,op,mem⟩ := mem_nhds_iff.mp near
  obtain ⟨c,base,_,_,inv,_⟩ := chart_of_analytic_inverse op f
    (fun x hx => cartesian_log_shear_analytic _ _ _ x (sub hx).1) (fun _ hx => (sub hx).2) mem
  let g := reciprocalChart c
  have mark : F3.source q=g.base.coords := base.symm
  have form : placed g=f := inv
  have agreement : placed g ∘ F3.source =ᶠ[𝓝 q] cylinderProfile a 1 σ b 0 (fun _ => 0) := form ▸ polar q
  have listed := listed_log_profile ha (show 1*a^2*b=1 by simpa using vol) hr mark agreement
  exact ⟨g,mark,form,sufficiency_proved g ((listed_iff_exists_family g).mpr ⟨_,listed⟩)⟩

/-- Spectral data for the constant cylindrical block yield an actual
oriented smooth principal frame on a spatial neighborhood of the mark. -/
theorem log_shear_based_frame {c : Chart} {q : V} {d : V} {a κ σ b δ h : ℝ}
    (hr : 0<q 0) (mark : F3.source q=c.base.coords) (ha : 0<a) (vol : a^2*κ*b=1)
    (agree : placed c ∘ F3.source =ᶠ[𝓝 q] cylinderProfile a κ σ b δ (fun _ => h))
    (inj : Function.Injective d) {W : Mat} (orth : W.transpose*W=1)
    (diagonalize : let L:=logShearBlock a κ σ b; L*L.transpose=BlockStress.conjugate W (diagonal d)) :
    ∃ s : BasedFrame d,s.chart=c := by
  apply basedFrame_of_chart c (sufficiency_proved c ((listed_iff_exists_family c).mpr
    ⟨_,listed_log_profile ha (by linear_combination vol) hr mark agree⟩)) _ inj
  rw [←F3.place_map_nhds c c.hasBase,←mark,←F3.source_map_nhds q hr]
  change ∀ᶠ p in 𝓝 q,∃ W : Mat,W.transpose*W=1 ∧ spatialB c (placed c (F3.source p))=_
  have src := (F3.source_smooth q).continuousAt.eventually (mark ▸ c.openSource.mem_nhds c.hasBase)
  filter_upwards [src,(continuous_apply (0:Fin 3)).continuousAt.eventually (lt_mem_nhds hr),
    agree.eventuallyEq_nhds] with p hs hp eq
  let Q := F3.rotation (κ*p 1+σ*Real.log (p 0)+δ)
  refine ⟨Q*W,?_ ,?_⟩
  · rw [transpose_mul,Matrix.mul_assoc,←Matrix.mul_assoc Q.transpose,F3.rotation_transpose_mul,one_mul,orth]
  · have sp : spatialB c (placed c (F3.source p))=
        jac (placed c) (F3.source p)*(jac (placed c) (F3.source p)).transpose := by
      change (let F:=gradient c.place (c.inverse (c.place ⟨F3.source p⟩)).coords; F*F.transpose)=_
      rw [c.leftInv _ hs]; rfl
    rw [sp,log_shear_cartesian_gradient (f:=placed c) hp ((c.smooth.contDiffAt (c.openSource.mem_nhds hs)).differentiableAt (by simp)) eq,
      BlockStress.gram_right _ _ (F3.rotation_transpose_mul _),BlockStress.gram_left,diagonalize]
    simp only [Q,BlockStress.conjugate,transpose_mul,Matrix.mul_assoc]

end
end Ericksen.Plane.Meridian
