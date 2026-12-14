import Ericksen.PlaneEigenangle
import Ericksen.LocalPrimitive

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Matrix Local Phase Frame Cartesian Tilt
open scoped ContDiff

private abbrev πi (i : Fin 3) := (ContinuousLinearMap.proj i : V →L[ℝ] ℝ)

/-- Cartesian identification of vectors with scalar one-forms is a continuous linear map. -/
def lower : V →L[ℝ] (V →L[ℝ] ℝ) := ∑ i,(πi i).smulRight (πi i)

theorem lower_apply (v : V) : lower v=axisForm v := by simp [lower,axisForm,πi,ContinuousLinearMap.sum_apply]

/-- A scalar with a smooth measured differential on a germ is smooth there. -/
theorem smooth_of_measured_derivative {f : V → ℝ} {F : V → V →L[ℝ] ℝ} {x : V}
    (law : ∀ᶠ z in 𝓝 x,HasFDerivAt f (F z) z) (sm : ContDiffAt ℝ ∞ F x) : ContDiffAt ℝ ∞ f x := by
  apply contDiffAt_infty.mpr; intro n
  cases n with
  | zero =>
    obtain ⟨U,sub,op,mem⟩:=mem_nhds_iff.mp law
    exact contDiffAt_zero.mpr ⟨U,op.mem_nhds mem,fun y hy => (sub hy).continuousAt.continuousWithinAt⟩
  | succ n => exact contDiffAt_succ_iff_hasFDerivAt.mpr ⟨F,⟨_,law,fun _ h => h⟩,sm.of_le (by exact_mod_cast le_top)⟩

/-- An actual smooth Cartesian covector with a symmetric derivative integrates to a smooth local coordinate. -/
theorem coordinate_of_closed_vector (X : V → V) (o : V)
    (h : ∀ᶠ z in 𝓝 o,ContDiffAt ℝ ∞ X z ∧ (jac X z).transpose=jac X z) :
    ∃ f : V → ℝ,∀ᶠ z in 𝓝 o,ContDiffAt ℝ ∞ f z ∧ HasFDerivAt f (axisForm (X z)) z := by
  let oneForm:=fun z => lower (X z)
  have sf {z} (s : ContDiffAt ℝ ∞ X z) : ContDiffAt ℝ ∞ oneForm z := lower.contDiff.contDiffAt.comp _ s
  obtain ⟨f,F⟩:=pressure_of_closed_form oneForm o (h.mono fun z hz => by
    refine ⟨(sf hz.1).of_le (by decide),?_⟩
    intro v w
    have der := lower.hasFDerivAt.comp z (hz.1.differentiableAt (by simp)).hasFDerivAt
    change fderiv ℝ (lower ∘ X) z v w=fderiv ℝ (lower ∘ X) z w v
    rw [der.fderiv]; simp only [ContinuousLinearMap.comp_apply,lower_apply,axisForm_apply]
    change dotProduct _ _=dotProduct _ _
    rw [←mat_action,←mat_action,dotProduct_comm _ w,dotProduct_mulVec,←mulVec_transpose,hz.2])
  refine ⟨f,?_⟩
  filter_upwards [eventually_eventually_nhds.mpr F,h] with z law sm
  exact ⟨smooth_of_measured_derivative law (sf sm.1),by simpa only [oneForm,lower_apply] using law.self_of_nhds⟩

/-- The first two rows of the unit-area coordinate coframe. -/
def firstRow (θ p : V → ℝ) (z : V) := Real.exp (p z) • normal θ z
def secondRow (θ p : V → ℝ) (z : V) := Real.exp (-p z) • tangent θ z

/-- The pressure-gradient expression is smooth wherever the measured angle is smooth. -/
theorem angle_force_smooth {θ : V → ℝ} {x : V} (h : ContDiffAt ℝ ∞ θ x) :
    ContDiffAt ℝ ∞ (angleForce θ) x := by
  have d (i) : ContDiffAt ℝ ∞ (partialD i θ) x:=pd_smooth h i
  apply contDiffAt_pi.mpr; intro i; fin_cases i
  · exact ((((contDiffAt_const.mul h.sin).mul h.cos).mul (d 0)).add (((h.cos.pow 2).sub (h.sin.pow 2)).mul (d 1)))
  · exact ((((h.cos.pow 2).sub (h.sin.pow 2)).mul (d 0)).add (((contDiffAt_const.mul h.sin).mul h.cos).mul (d 1)))
  · exact contDiffAt_const

/-- Both scaled principal one-forms are closed as a consequence of the measured pressure and the axial derivative equation. -/
theorem principal_coframe_closed {θ p : V → ℝ} {x : V} (d : DifferentiableAt ℝ θ x)
    (axial : partialD 2 θ x=0) (dp : HasFDerivAt p (axisForm (angleForce θ x)) x) :
    (jac (firstRow θ p) x).transpose=jac (firstRow θ p) x ∧
    (jac (secondRow θ p) x).transpose=jac (secondRow θ p) x := by
  let n:=normal θ; let t:=tangent θ
  have princ (i : Fin 3) : axisForm (angleForce θ x) (basisVector i)=angleForce θ x i := by simp [axisForm_apply,dot,basisVector]
  have rows (i j : Fin 3) :
      jac (firstRow θ p) x i j=Real.exp (p x)*(angleForce θ x j*n x i+partialD j θ x*t x i) ∧
      jac (secondRow θ p) x i j=Real.exp (-p x)*(-angleForce θ x j*t x i-partialD j θ x*n x i) := by
    have dn:=angle_frame_diff θ d
    have ed:=(angle_frame_derivatives θ d (fun _ => basisVector j))
    change fderiv ℝ n x (basisVector j)=partialD j θ x • t x ∧ fderiv ℝ t x (basisVector j)= -partialD j θ x • n x at ed
    have e1:=dp.exp.smul dn.1.hasFDerivAt; have e2:=dp.neg.exp.smul dn.2.hasFDerivAt
    constructor
    · change fderiv ℝ (fun z => Real.exp (p z) • normal θ z) x _ _=_
      rw [e1.fderiv]; simp [ContinuousLinearMap.smulRight_apply,ed.1,princ,n,t,smul_eq_mul]; ring
    · change fderiv ℝ (fun z => Real.exp (-p z) • tangent θ z) x _ _=_
      rw [e2.fderiv]; simp [ContinuousLinearMap.smulRight_apply,ed.2,princ,n,t,smul_eq_mul]; ring
  have r₁ (i j : Fin 3) := (rows i j).1
  have r₂ (i j : Fin 3) := (rows i j).2
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [transpose_apply,r₁,r₂,n,t,Tilt.normal,tangent,angleForce,axial] <;>
    first
    | ring_nf; done
    | linear_combination (Real.cos (θ x)*partialD 0 θ x+Real.sin (θ x)*partialD 1 θ x)*(Real.sin_sq_add_cos_sq (θ x))
    | linear_combination -(Real.cos (θ x)*partialD 0 θ x+Real.sin (θ x)*partialD 1 θ x)*(Real.sin_sq_add_cos_sq (θ x))
    | linear_combination (Real.cos (θ x)*partialD 1 θ x-Real.sin (θ x)*partialD 0 θ x)*(Real.sin_sq_add_cos_sq (θ x))
    | linear_combination -(Real.cos (θ x)*partialD 1 θ x-Real.sin (θ x)*partialD 0 θ x)*(Real.sin_sq_add_cos_sq (θ x))

/-- The two actual coordinate functions have the measured first and second coframe rows as differentials. -/
theorem integrate_principal_coframe {c : Chart} (h : PrincipalAngle c) :
    ∃ X Y : V → ℝ,∀ᶠ z in 𝓝 h.origin,ContDiffAt ℝ ∞ X z ∧ ContDiffAt ℝ ∞ Y z ∧
      HasFDerivAt X (axisForm (firstRow h.θ h.p z)) z ∧ HasFDerivAt Y (axisForm (secondRow h.θ h.p z)) z := by
  have hp := h.data.mono fun z h => h.2.2.2
  have both := ((eventually_eventually_nhds.mpr hp).and h.data).mono fun z hs => by
    have f : ContDiffAt ℝ ∞ (fun z => axisForm (angleForce h.θ z)) z := by
      simpa only [Function.comp_apply,lower_apply] using lower.contDiff.contDiffAt.comp z (angle_force_smooth hs.2.1)
    exact And.intro (smooth_of_measured_derivative hs.1 f) hs.2
  have s := both.mono fun z hz => by
    have hn : ContDiffAt ℝ ∞ (normal h.θ) z := contDiffAt_pi.mpr fun i => by fin_cases i; exact hz.2.1.cos; exact hz.2.1.sin; exact contDiffAt_const
    have ht : ContDiffAt ℝ ∞ (tangent h.θ) z := contDiffAt_pi.mpr fun i => by fin_cases i; exact hz.2.1.sin.neg; exact hz.2.1.cos; exact contDiffAt_const
    have two:=principal_coframe_closed (hz.2.1.differentiableAt (by simp)) hz.2.2.1 hz.2.2.2.2
    exact And.intro (And.intro (hz.1.exp.smul hn) two.1) (And.intro (hz.1.neg.exp.smul ht) two.2)
  obtain ⟨X,dx⟩:=coordinate_of_closed_vector (firstRow h.θ h.p) h.origin (s.mono fun _ e => e.1)
  obtain ⟨Y,dy⟩:=coordinate_of_closed_vector (secondRow h.θ h.p) h.origin (s.mono fun _ e => e.2)
  exact ⟨X,Y,(dx.and dy).mono fun _ e => ⟨e.1.1,e.2.1,e.1.2,e.2.2⟩⟩

end
end Ericksen.Plane
