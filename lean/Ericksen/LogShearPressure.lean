import Ericksen.RotationPressureAlternative
import Ericksen.Sufficiency
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

namespace Ericksen.Plane.Meridian
open Set Filter Topology Local Phase Frame RadialLift Cartesian Matrix
noncomputable section

/-- A logarithmic quotient phase in angular-time units. -/
def affineLogPhase (s t : ℝ) (z : P) := s*Real.log (z 0)+t

private theorem phase_derivative (s t : ℝ) {z : P} (hz : 0<z 0) (i : Fin 2) :
    fderiv ℝ (affineLogPhase s t) z (basisVector i)=if i=0 then s/(z 0) else 0 := by
  have h := ((((Real.hasDerivAt_log hz.ne').comp_hasFDerivAt z
    (ContinuousLinearMap.proj (0:Fin 2) : P →L[ℝ] ℝ).hasFDerivAt).const_mul s).add_const t).fderiv
  rw [show fderiv ℝ (affineLogPhase s t) z=_ from h]
  fin_cases i <;> simp [basisVector,div_eq_mul_inv]

/-- At positive radius only the radial column of the mobility enters the
current of a logarithmic phase. Constancy of that column is needed only
as a germ at the evaluation point. -/
theorem log_phase_weighted_divergence {M : P → Fin 2 → Fin 2 → ℝ} {d : ℝ}
    (s t : ℝ) {y : P} (hy : 0<y 0)
    (col : ∀ᶠ z in 𝓝 y, M z 0 0=d ∧ M z 1 0=0) :
    weightedFluxDivergence M (affineLogPhase s t) y=2*d*s*y 0 := by
  let F := fun i (z : P) => (z 0)^3*quotientFlux M (affineLogPhase s t) i z
  have row (i : Fin 2) : F i =ᶠ[𝓝 y] fun z => if i=0 then (d*s)*(z 0)^2 else 0 := by
    filter_upwards [(continuous_apply (0:Fin 2)).continuousAt.eventually (lt_mem_nhds hy),col] with z hz c
    fin_cases i <;> simp [F,quotientFlux,Fin.sum_univ_two,phase_derivative s t hz,c.1,c.2]
    field_simp; ring
  change (∑ i : Fin 2,fderiv ℝ (F i) y (basisVector i))=_
  rw [Fin.sum_univ_two,(row 0).fderiv_eq,(row 1).fderiv_eq]
  simp only [↓reduceIte,show (1 : Fin 2)≠0 by decide,fderiv_const,Pi.zero_apply,ContinuousLinearMap.zero_apply,add_zero]
  have h := ((hasDerivAt_pow 2 (y 0)).const_mul (d*s)).comp_hasFDerivAt y
    (ContinuousLinearMap.proj (0:Fin 2) : P →L[ℝ] ℝ).hasFDerivAt
  rw [show fderiv ℝ (fun z : P => (d*s)*(z 0)^2) y=_ from h.fderiv]
  simp [basisVector]; ring

/-- Forward and inverse normalized source densities for affine meridian
coordinates. All rates and both meridian scale factors can be signed. -/
theorem log_shear_source_densities (a b h v s t : ℝ) {y : P} (hy : 0<y 0) :
    let R := fun z : P => a*z 0
    let Z := fun z : P => b*z 1+h
    let A := scalarQuotientMobility (fun z : P => v^2*(R z)^2/(z 0)^2)
    weightedFluxDivergence A (affineLogPhase s t) y=2*(v^2*a^2)*s*y 0 ∧
    weightedFluxDivergence (inverseRotationMobility R Z v) (affineLogPhase s t) y=
      2*(v^2*a^2*b^2)*s*y 0 := by
  dsimp only
  constructor <;> apply log_phase_weighted_divergence _ _ hy <;>
    filter_upwards [(continuous_apply (0:Fin 2)).continuousAt.eventually (lt_mem_nhds hy)] with z hz
  · simp [scalarQuotientMobility,mul_pow,hz.ne',mul_assoc]; field_simp; ring
  · have dr := ((ContinuousLinearMap.proj (0:Fin 2) : P →L[ℝ] ℝ).hasFDerivAt (x:=z)).const_mul a
    have dz := (((ContinuousLinearMap.proj (1:Fin 2) : P →L[ℝ] ℝ).hasFDerivAt (x:=z)).const_mul b).add_const h
    have derR : fderiv ℝ (fun z : P => a*z 0) z=_ := dr.fderiv
    have derZ : fderiv ℝ (fun z : P => b*z 1+h) z=_ := dz.fderiv
    simp only [inverseRotationMobility,meridianGram,adjugate_fin_two,partial₂,derR,derZ]
    simp [basisVector,hz.ne',mul_pow,mul_assoc,pow_two]; field_simp; ring

/-- The signed pressure contractions at the actual material and spatial
marks of an F5 logarithmic shear. Local formula agreement and signed
unit volume supply incompressible equilibrium by family sufficiency. -/
theorem marked_log_shear_slopes {c : Chart} {q : V} {a κ σ b δ h : ℝ} (w : ℝ)
    (hr : 0<q 0) (mark : F3.source q=c.base.coords) (ha : 0<a)
    (vol : a^2*κ*b=1)
    (agree : placed c ∘ F3.source =ᶠ[𝓝 q] cylinderProfile a κ σ b δ (fun _ => h)) :
    let plus := forceSlope (placed c) (axisRotation w) c.base.coords
    let minus := forceSlope (inverseCoord c) (axisRotation (κ*w)) (placed c c.base.coords)
    plus=2*w*a^2*κ*σ ∧ minus= -(b^2*plus) ∧ (w≠0 → σ≠0 → -minus/plus=b^2) := by
  let R := fun z : P => a*z 0
  let Z := fun z : P => b*z 1+h
  let ψ := affineLogPhase (σ/κ) (δ/κ)
  have hk : κ≠0 := by rintro rfl; simp at vol
  have rr : AnalyticOnNhd ℝ R {y | 0<y 0} := fun y _ => analyticAt_const.mul
    ((ContinuousLinearMap.proj (0:Fin 2) : P →L[ℝ] ℝ).analyticAt y)
  have rz : AnalyticOnNhd ℝ Z {y | 0<y 0} := fun y _ => (analyticAt_const.mul
    ((ContinuousLinearMap.proj (1:Fin 2) : P →L[ℝ] ℝ).analyticAt y)).add analyticAt_const
  have rp : AnalyticOnNhd ℝ ψ {y | 0<y 0} := fun y hy => (analyticAt_const.mul
    ((analyticAt_log hy).comp (f:=fun z : P => z 0) ((ContinuousLinearMap.proj (0:Fin 2) : P →L[ℝ] ℝ).analyticAt y))).add analyticAt_const
  have placement : placed c ∘ F3.source =ᶠ[𝓝 q] quotientPlacement R Z ψ κ κ := by
    filter_upwards [agree] with z eq
    rw [eq]; unfold cylinderProfile quotientPlacement
    apply congrArg (fun angle => cyl (a*z 0) angle (b*z 2+h))
    change κ*z 1+σ*Real.log (z 0)+δ=κ*z 1+κ*(σ/κ*Real.log (z 0)+δ/κ)
    field_simp; ring
  have listed := listed_log_profile ha (show κ*a^2*b=1 by linear_combination vol) hr mark agree
  have inc := sufficiency_proved c ((listed_iff_exists_family c).mpr ⟨_,listed⟩)
  have f := (forward_source_from_incompressible inc hr mark hk hk rr rz rp placement (κ^2)).self_of_nhds
  have i := inverse_rotation_equation (w:=1) (v:=κ) inc hr mark one_ne_zero rr rz rp
    (by simpa using placement) (radiusHeight q) hr
  obtain ⟨f',i'⟩ := log_shear_source_densities a b h κ (σ/κ) (δ/κ) (y:=radiusHeight q) hr
  have hz : radiusHeight q 0≠0 := ne_of_gt hr
  have fval : forceSlope (placed c) (axisRotation 1) c.base.coords=2*a^2*κ*σ := by
    rw [f'] at f
    have e := mul_right_cancel₀ hz f
    change 2*(κ^2*a^2)*(σ/κ)=κ^2/(κ*κ)*_ at e
    field_simp [hk] at e
    apply mul_left_cancel₀ (pow_ne_zero 3 hk)
    linear_combination -e
  have ival : forceSlope (inverseCoord c) (axisRotation κ) (placed c c.base.coords)= -(b^2*(2*a^2*κ*σ)) := by
    rw [i'] at i
    have e := mul_right_cancel₀ hz i
    field_simp [hk] at e
    apply mul_left_cancel₀ hk
    linear_combination e
  have scale : forceSlope (inverseCoord c) (axisRotation (κ*w)) (placed c c.base.coords)=
      w*forceSlope (inverseCoord c) (axisRotation κ) (placed c c.base.coords) := by
    rw [rotation_pressure_rate _ _ (κ*w),rotation_pressure_rate _ _ κ]; ring
  dsimp only
  rw [scale,ival,rotation_pressure_rate _ _ w,fval]
  refine ⟨by ring,by ring,?_⟩
  intro hw hs
  field_simp [hw,ha.ne',hk,hs]
  ring

end
end Ericksen.Plane.Meridian
