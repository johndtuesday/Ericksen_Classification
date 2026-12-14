import Ericksen.SphericalExteriorData

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes
open scoped ContDiff

/-- A Cartesian scalar differential evaluated on an angular velocity of the unit
sphere, with its physical radius restored before applying the derivative. -/
def angularDifferential (f : V → ℝ) (p : V) (r : ℝ) (E : Mat) (a : Fin 2) :=
  fderiv ℝ f (p+r • E 0) (r • E a.succ)

/-- Great-circle chain rule for a differentiable Cartesian scalar. -/
theorem sphere_scalar_derivative {p : V} {r : ℝ} {E : Mat} (a : Fin 2) {f : V → ℝ}
    (df : DifferentiableAt ℝ f (p+r • E 0)) :
    HasDerivAt (f ∘ coneCircle p r E a.succ) (angularDifferential f p r E a) 0 := by
  have eq : coneCircle p r E a.succ 0=p+r • E 0 := by simp [coneCircle]
  have h:=((eq ▸ df).hasFDerivAt.comp_hasDerivAt 0 (cone_circle_velocity p r E a.succ))
  rw [eq] at h;exact h

/-- After changing only exact scalar potentials, the metric work Y and the
divergence X are determined by differentials of ordinary Cartesian extensions
along the sphere. This is an identity at an actual regular material radius. -/
theorem exact_metric_work {F : V → V} (p q : V) (P Q : V → ℝ) (K L r : ℝ) (hr : 0<r)
    (E : Mat) (ort : E.transpose*E=1) (reg : ContDiffAt ℝ 2 F (p+r • E 0))
    (smooth : ∀ i j,ContDiffAt ℝ 2 (fun z=>pullMetric F z i j) (p+r • E 0))
    (law : ∀ᶠ z in 𝓝 (p+r • E 0),fderiv ℝ F z (z-p)=F z-q)
    (vol : ∀ᶠ z in 𝓝 (p+r • E 0),(chartJac F z).det=1 ∧ (pullMetric F z).trace=L)
    (pres : DifferentiableAt ℝ P (p+r • E 0) ∧ DifferentiableAt ℝ Q (p+r • E 0))
    (balance : reducedPressureLaws F p P Q K L r E) :
    let T:=pullMetric F
    let G:=sphereGram T p r E
    let u:=radialValue T p r
    let s:=angularSquareField T p r
    let Z:=fun y=>Q y-gaugeField T p r L y-s y/8
    let x:=p+r • E 0
    let δ:=fun f a=>angularDifferential f p r E a
    ∀ a : Fin 2,angularCovector G a=δ u a ∧
      deriv (fun t=>gradientSquare (circleGram T p r E a t)) 0=δ s a ∧
      blockDivergence weightedShape T p r E a=δ P a-(K/(4*u x)-s x/(4*(u x)^2))*δ u a-δ s a/(8*u x) ∧
      angularMetricWork G a=δ Z a+u x*δ P a-(K/4+s x/(8*u x))*δ u a := by
  intro T G u s Z x δ a
  let B:=circleRuler E a
  let X:=coneCircle p r E a.succ
  let g:=circleGram T p r E a
  have point (t : ℝ) : p+r • B t 0=X t:=rfl
  have gram (t : ℝ) : sphereGram T p r (B t)=g t:=rfl
  have at0 : X 0=x := by simp [X,coneCircle,x]
  have tend := (cone_circle_velocity p r E a.succ).continuousAt.tendsto
  rw [show coneCircle p r E a.succ 0=x from at0] at tend
  have loc (t : ℝ) := sphere_scalar_values T p r hr.ne' (B t) (circle_ruler_orthogonal E ort a t)
  have scal:=sphere_scalars_smooth T p r L x smooth
  have ur : (fun t=>g t 0 0)=ᶠ[𝓝 0] u ∘ X := Eventually.of_forall fun t=>(loc t).1.symm
  have sr : (fun t=>gradientSquare (g t))=ᶠ[𝓝 0] s ∘ X := Eventually.of_forall fun t=>(loc t).2.symm
  have gr : (fun t=>inverseGauge L (g t))=ᶠ[𝓝 0] gaugeField T p r L ∘ X := by
    filter_upwards [tend.eventually vol,tend.eventually (reg.eventually (by norm_num))] with t h sm
    have basis:=circle_ruler_orthogonal E ort a t
    exact (sphere_gauge_value T p r L hr.ne' (B t) basis (by ext;exact pullMetric_symmetric ..)
      (by change (pullMetric F (X t)).det=1;rw [pullMetric,det_mul,det_transpose,show (chartJac F (X t)).det=1 from h.1,one_mul]) h.2
      (radial_gram_ne_zero (sm.differentiableAt (by norm_num)) h.1 basis)).symm
  have e:=sphere_scalar_values T p r hr.ne' E ort
  have jet:=(physical_radius_angular_jets p q r hr.ne' E reg law).1 a
  have gu : angularCovector G a=δ u a :=
    jet.deriv.symm.trans (ur.deriv_eq.trans (sphere_scalar_derivative a (scal.1.differentiableAt (by norm_num))).deriv)
  have gs : deriv (fun t=>gradientSquare (g t)) 0=δ s a :=
    sr.deriv_eq.trans (sphere_scalar_derivative a (scal.2.1.differentiableAt (by norm_num))).deriv
  have gg : deriv (fun t=>inverseGauge L (g t)) 0=δ (gaugeField T p r L) a :=
    gr.deriv_eq.trans (sphere_scalar_derivative a (scal.2.2.differentiableAt (by norm_num))).deriv
  have fwd:=(sphere_scalar_derivative a pres.1).unique (balance a).1
  have inv:=(sphere_scalar_derivative a pres.2).unique (balance a).2
  let A:=blockDivergence weightedShape T p r E a
  change δ P a=A+(K/(4*G 0 0)-gradientSquare G/(4*(G 0 0)^2))*angularCovector G a+
    deriv (fun t=>gradientSquare (g t)) 0/(8*G 0 0) at fwd
  change δ Q a= -(G 0 0)*A+angularMetricWork G a+3*gradientSquare G/(8*G 0 0)*angularCovector G a+
    deriv (fun t=>inverseGauge L (g t)) 0 at inv
  change u x=G 0 0 ∧ s x=gradientSquare G at e
  rw [←e.1,←e.2,gu,gs] at fwd
  rw [←e.1,←e.2,gu,gg] at inv
  have dz : δ Z a=δ Q a-δ (gaugeField T p r L) a-δ s a/8 := by
    have zd:=((pres.2.hasFDerivAt.sub (scal.2.2.differentiableAt (by norm_num)).hasFDerivAt).sub
      ((scal.2.1.differentiableAt (by norm_num)).hasFDerivAt.mul_const (8:ℝ)⁻¹))
    change fderiv ℝ (fun y=>Q y-gaugeField T p r L y-s y/8) x _=_
    simp only [div_eq_mul_inv];rw [zd.fderiv];simp [δ,angularDifferential,x,s,div_eq_mul_inv,mul_comm];ring
  have nz : u x≠0:=e.1 ▸ radial_gram_ne_zero (reg.differentiableAt (by norm_num)) vol.self_of_nhds.1 ort
  refine ⟨gu,gs,by linarith [fwd],?_⟩
  rw [dz]
  linear_combination (norm := (field_simp [nz] <;> ring)) -inv-(u x)*fwd

end
end Ericksen.Plane.Dilation
