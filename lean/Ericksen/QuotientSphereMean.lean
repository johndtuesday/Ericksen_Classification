import Ericksen.QuotientSphereFlux

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes MeasureTheory

/-- Round area integral over one unwrapped turn of the physical unit sphere. -/
def roundAreaIntegral (f : ℝ×ℝ→ℝ) := ∫ z in sphereWorkDomain,Real.sin z.1*f z

/-- Continuous densities are integrable against round area on the closed rectangle. -/
theorem round_area_integrable {f : ℝ×ℝ→ℝ} (ct : Continuous f) :
    IntegrableOn (fun z : ℝ×ℝ=>Real.sin z.1*f z) sphereWorkDomain :=
  ((Real.continuous_sin.comp continuous_fst).mul ct).continuousOn.integrableOn_compact isCompact_Icc

/-- The round integral respects subtraction and multiplication by any real constant. -/
theorem round_area_linear (f g : ℝ×ℝ→ℝ) (c : ℝ) (cf : Continuous f) (cg : Continuous g) :
    roundAreaIntegral (fun z=>f z-g z)=roundAreaIntegral f-roundAreaIntegral g ∧
    roundAreaIntegral (fun z=>c*f z)=c*roundAreaIntegral f := by
  unfold roundAreaIntegral;simp only [mul_sub]
  refine ⟨integral_sub (round_area_integrable cf) (round_area_integrable cg),?_⟩
  simp only [mul_left_comm (Real.sin _) c];rw [integral_const_mul]

/-- Pairing the physical radius vector with a continuous angular field is continuous. -/
theorem radial_pairing_continuous (q : V) (U : Mat) (w : ℝ×ℝ→V) (cw : Continuous w) :
    Continuous (fun z=>dot (regularShellMark q U z-q) (w z)) := by
  have n:=(regular_shell_mark_smooth q U).continuous.sub (continuous_const (y:=q))
  exact continuous_finset_sum _ fun i _=>((continuous_apply i |>.comp n).mul (continuous_apply i |>.comp cw))

/-- Continuous differentiability of a physical vector field makes its
Cartesian divergence continuous at each point of the unit section. -/
theorem divergence_at_regular_shell (A : V→V) (q : V) (U : Mat) (reg : ∀ z,ContDiffAt ℝ 1 A (regularShellMark q U z)) :
    Continuous (fun z=>vectorDiv A (regularShellMark q U z)) := by
  apply continuous_iff_continuousAt.mpr;intro z
  apply ContinuousAt.comp (g:=vectorDiv A) _ (regular_shell_mark_smooth q U).continuous.continuousAt
  apply ContDiffAt.continuousAt (𝕜:=ℝ) (n:=0)
  change ContDiffAt ℝ 0 (fun x=>∑ i,partialD i (fun y=>A y i) x) _
  exact ContDiffAt.sum fun i _=>((contDiffAt_pi.mp (reg z) i).fderiv_right (m:=0) (by decide)).clm_apply contDiffAt_const

/-- Round mean of the co-rotating divergence law for an arbitrary C¹ physical
field. W is its additive transport defect along the common homothety. -/
theorem regular_quotient_flux_mean (A : V→V) (Y : Generator 1) (q : V) (U : Mat) (ω : ℝ)
    (cy : Y.field q=0) (ort : U.transpose*U=1) (det : U.det=1) (spin : Y.spin=ω • U.mulVec (basisVector 2))
    (reg : ∀ z,ContDiffAt ℝ 1 A (regularShellMark q U z)) (W : ℝ×ℝ→V) (cw : Continuous W)
    (law : ∀ z,let x:=regularShellMark q U z; fderiv ℝ A x (Y.field x)=A x+Y.rotation (A x)+W z) :
    let X:=regularShellMark q U
    roundAreaIntegral (fun z=>vectorDiv A (X z))=3*roundAreaIntegral (fun z=>dot (X z-q) (A (X z)))+
      roundAreaIntegral (fun z=>dot (X z-q) (W z)) := by
  intro X
  let f:=fun z=>vectorDiv A (X z);let g:=fun z=>dot (X z-q) (A (X z));let b:=fun z=>dot (X z-q) (W z)
  have ca : Continuous (fun z=>A (X z)):=continuous_iff_continuousAt.mpr fun z=>(reg z).continuousAt.comp (regular_shell_mark_smooth q U).continuous.continuousAt
  have cf : Continuous f:=divergence_at_regular_shell A q U reg
  have cg : Continuous g:=radial_pairing_continuous q U _ ca
  have cb : Continuous b:=radial_pairing_continuous q U _ cw
  have ce : Continuous (fun z=>f z-3*g z):=cf.sub (continuous_const.mul cg)
  obtain ⟨cj,period,ends⟩:=angular_quotient_flux_edges A q U ω reg
  have total:=sphere_rectangle_cancellation _ _ cj ((Real.continuous_sin.comp continuous_fst).mul (ce.sub cb))
    (fun z _ _=>angular_quotient_divergence A Y q U ω cy ort det spin z (W z) (reg z) (law z)) period ends
  change roundAreaIntegral (fun z=>f z-3*g z-b z)=0 at total
  rw [(round_area_linear _ b 1 ce cb).1,(round_area_linear f _ 1 cf (continuous_const.mul cg)).1,
    (round_area_linear g g 3 cg cg).2] at total
  change roundAreaIntegral f=3*roundAreaIntegral g+roundAreaIntegral b;linarith

end
end Ericksen.Plane.Dilation
