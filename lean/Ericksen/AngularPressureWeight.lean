import Ericksen.InverseRadiusSpin

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes MeasureTheory

/-- The signed derivative in the target spin direction in an axis ruler. -/
def azimuthDerivative (ω : ℝ) (h : ℝ×ℝ→ℝ) (z : ℝ×ℝ) := ω*fderiv ℝ h z (0,1)

/-- Restriction to the actual fixed-colatitude path reads the longitude row
of the joint derivative, including at the edges of the angular rectangle. -/
theorem longitude_profile_jet (h : ℝ×ℝ→ℝ) (z : ℝ×ℝ) (d : DifferentiableAt ℝ h z) :
    HasDerivAt (fun b=>h (z.1,b)) (fderiv ℝ h z (0,1)) z.2 :=
  d.hasFDerivAt.comp_hasDerivAt _ ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2))

/-- A C¹ profile has continuous signed azimuthal derivative. -/
theorem azimuth_derivative_continuous (ω : ℝ) (h : ℝ×ℝ→ℝ) (reg : ContDiff ℝ 1 h) :
    Continuous (azimuthDerivative ω h) :=
  continuous_const.mul ((reg.continuous_fderiv le_rfl).clm_apply continuous_const)

/-- On a full round sphere the integral of a signed azimuthal derivative is
zero when the values of its primitive agree at the two longitude edges. -/
theorem round_azimuth_derivative_zero (ω : ℝ) (h : ℝ×ℝ→ℝ) (reg : ContDiff ℝ 1 h)
    (seam : ∀ s,h (s,2*Real.pi)=h (s,0)) : roundAreaIntegral (azimuthDerivative ω h)=0 := by
  let J:=fun z : ℝ×ℝ=>((0:ℝ),Real.sin z.1*(ω*h z))
  have cj : ContDiff ℝ 1 J:=contDiff_const.prodMk ((Real.contDiff_sin.comp contDiff_fst).mul (contDiff_const.mul reg))
  apply sphere_rectangle_cancellation J _ cj ((Real.continuous_sin.comp continuous_fst).mul (azimuth_derivative_continuous ω h reg)) _ _ (by simp [J])
  · intro z _ _
    have d:=(longitude_profile_jet h z (reg.differentiable le_rfl z)).const_mul ω
    have p:=d.const_mul (Real.sin z.1)
    have j:=longitude_profile_jet (fun u=>(J u).2) z ((contDiff_snd.comp cj).differentiable le_rfl z)
    simp [J,azimuthDerivative]
    simpa [J,azimuthDerivative] using j.unique p
  · intro s;simp only [J,seam s]

/-- Integration by parts with the inverse quotient density exp(-3u).
The primitive (h-k(u+1/3))exp(-3u) absorbs the whole constant pressure
slope. Joint C¹ regularity and agreement of endpoint values suffice. -/
theorem weighted_angular_pressure_parts (ω k : ℝ) (u h : ℝ×ℝ→ℝ)
    (ru : ContDiff ℝ 1 u) (rh : ContDiff ℝ 1 h)
    (su : ∀ s,u (s,2*Real.pi)=u (s,0)) (sh : ∀ s,h (s,2*Real.pi)=h (s,0)) :
    roundAreaIntegral (fun z=>(h z-k*u z)*azimuthDerivative ω u z*Real.exp (-3*u z))=
      (1/3)*roundAreaIntegral (fun z=>Real.exp (-3*u z)*azimuthDerivative ω h z) := by
  let E:=fun z=>Real.exp (-3*u z);let B:=fun z=>h z-k*(u z+1/3)
  let a:=fun z=>E z*azimuthDerivative ω h z
  let b:=fun z=>(h z-k*u z)*azimuthDerivative ω u z*E z
  have re : ContDiff ℝ 1 E:=Real.contDiff_exp.comp (contDiff_const.mul ru)
  have rb : ContDiff ℝ 1 B:=rh.sub (contDiff_const.mul (ru.add contDiff_const))
  have cf : ContDiff ℝ 1 (fun z=>B z*E z):=rb.mul re
  have point (z) : azimuthDerivative ω (fun z=>B z*E z) z=a z-3*b z:=by
    have du:=longitude_profile_jet u z (ru.differentiable le_rfl z)
    have dh:=longitude_profile_jet h z (rh.differentiable le_rfl z)
    have d:=(dh.sub ((du.add_const (1/3:ℝ)).const_mul k)).mul (du.const_mul (-3)).exp
    have j:=longitude_profile_jet (fun z=>B z*E z) z (cf.differentiable le_rfl z)
    unfold azimuthDerivative;rw [j.unique d];dsimp [a,b,azimuthDerivative,E];ring
  have zero:=round_azimuth_derivative_zero ω _ cf (fun s=>by simp [B,E,sh s,su s])
  have ca : Continuous a:=re.continuous.mul (azimuth_derivative_continuous ω h rh)
  have cb : Continuous b:=((rh.continuous.sub (continuous_const.mul ru.continuous)).mul (azimuth_derivative_continuous ω u ru)).mul re.continuous
  rw [funext point,(round_area_linear a _ 1 ca (continuous_const.mul cb)).1,(round_area_linear b b 3 cb cb).2] at zero
  change roundAreaIntegral b=(1/3)*roundAreaIntegral a;linarith

/-- The constant pressure gauge contributes zero and the constant pressure
slope contributes zero, for any signed speed and any C¹ single-valued radius profile. -/
theorem weighted_radius_null_moments (ω : ℝ) (u : ℝ×ℝ→ℝ) (ru : ContDiff ℝ 1 u)
    (su : ∀ s,u (s,2*Real.pi)=u (s,0)) :
    roundAreaIntegral (fun z=>azimuthDerivative ω u z*Real.exp (-3*u z))=0 ∧
    roundAreaIntegral (fun z=>u z*azimuthDerivative ω u z*Real.exp (-3*u z))=0 := by
  constructor
  · simpa [azimuthDerivative,roundAreaIntegral] using weighted_angular_pressure_parts ω 0 u (fun _=>1) ru contDiff_const su (fun _=>rfl)
  · simpa [azimuthDerivative,roundAreaIntegral] using weighted_angular_pressure_parts ω (-1) u (fun _=>0) ru contDiff_const su (fun _=>rfl)

end
end Ericksen.Plane.Dilation
