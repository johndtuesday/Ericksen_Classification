import Ericksen.SpiralMismatchWork
import Mathlib.Analysis.SpecialFunctions.Integrals

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix MeasureTheory

/-- For a latitude-dependent reading, remove the null poles and seam and integrate the
round density. The value of the supplied reading on these exceptional labels is arbitrary. -/
theorem round_latitude_work (f : ℝ×ℝ→ℝ) (g : ℝ→ℝ)
    (law : ∀ b∈openAngularRectangle,f b=g b.1) :
    roundAreaIntegral f=(∫ t in (0:ℝ)..Real.pi,Real.sin t*g t)*(2*Real.pi) := by
  unfold roundAreaIntegral
  have swap : (∫ b in sphereWorkDomain,Real.sin b.1*f b)=
      ∫ b in sphereWorkDomain,Real.sin b.1*g b.1:=by
    rw [←setIntegral_congr_set (f:=fun b=>Real.sin b.1*f b) open_angular_conull,
        ←setIntegral_congr_set (f:=fun b=>Real.sin b.1*g b.1) open_angular_conull]
    apply setIntegral_congr_fun angular_rectangle_open.1.measurableSet;intro b hb
    exact congrArg (Real.sin b.1 * ·) (law b hb)
  rw [swap]
  have prod:=setIntegral_prod_mul (μ:=(volume : Measure ℝ)) (ν:=(volume : Measure ℝ))
    (fun t=>Real.sin t*g t) (fun _=>(1:ℝ)) (Icc 0 Real.pi) (Icc 0 (2*Real.pi))
  simp only [mul_one,Icc_prod_Icc] at prod
  change (∫ b in Icc ((0,0):ℝ×ℝ) (Real.pi,2*Real.pi),Real.sin b.1*g b.1 ∂volume.prod volume)=_
  rw [prod,integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le Real.pi_pos.le,
    integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by positivity : (0:ℝ)≤2*Real.pi),
    intervalIntegral.integral_const];simp

/-- Round source sphere integrals of the constant and planar-radius-squared readings with
arbitrary values on the removed edges. These give the two normalizations in §I.4.4. -/
theorem round_constant_and_sine_square (f g : ℝ×ℝ→ℝ) (A B : ℝ)
    (hf : ∀ b∈openAngularRectangle,f b=A) (hg : ∀ b∈openAngularRectangle,g b=B*Real.sin b.1^2) :
    roundAreaIntegral f=4*Real.pi*A ∧ roundAreaIntegral g=8*Real.pi*B/3 := by
  constructor
  · rw [round_latitude_work f (fun _=>A) hf,intervalIntegral.integral_mul_const,integral_sin]
    simp only [Real.cos_zero,Real.cos_pi];ring
  · rw [round_latitude_work g (fun t=>B*Real.sin t^2) hg]
    have eq (t : ℝ) : Real.sin t*(B*Real.sin t^2)=B*Real.sin t^3:=by ring
    simp only [eq,intervalIntegral.integral_const_mul,integral_sin_pow_three,Real.cos_zero,Real.cos_pi];ring

/-- The worked punctured cylinder gives the pressure work 8πa²s² and the squared
pushed mismatch integral 8πa²s²/3. No regular extension across a pole enters the calculation. -/
theorem spiral_punctured_sphere_work (a b s d : ℝ) (vol : a^2*b=1) :
    let F:=spiralCylinder a b s d;let Z:=eulerMismatchField F 0 0;let X:=regularShellMark 0 1
    roundAreaIntegral (fun t=>dot (divergence (pullMetric F) (X t)) (Z (X t)))=8*Real.pi*a^2*s^2 ∧
    roundAreaIntegral (fun t=>let v:=fderiv ℝ F (X t) (Z (X t));dot v v)=8*Real.pi*a^2*s^2/3 := by
  intro F Z X
  have mark (t : ℝ×ℝ) : X t=cyl (Real.sin t.1) t.2 (Real.cos t.1):=by
    simp [X,regularShellMark,shellPoint,polarDirections,cyl];rfl
  have pt (t : ℝ×ℝ) (ht : t∈openAngularRectangle) := spiral_pointwise_work a b s d vol
    (Real.sin t.1) t.2 (Real.cos t.1) (Real.sin_pos_of_pos_of_lt_pi ht.1.1 ht.1.2)
  have h:=round_constant_and_sine_square
    (fun t=>dot (divergence (pullMetric F) (X t)) (Z (X t)))
    (fun t=>let v:=fderiv ℝ F (X t) (Z (X t));dot v v)
    (2*a^2*s^2) (a^2*s^2)
    (fun t ht=>by dsimp only;rw [mark];exact (pt t ht).1) (fun t ht=>by dsimp only;rw [mark];exact (pt t ht).2.1)
  exact ⟨h.1.trans (by ring),h.2.trans (by ring)⟩

end
end Ericksen.Plane.Dilation
