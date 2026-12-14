import Ericksen.AngularVelocityCoordinates
import Ericksen.StereoVelocityCoordinates

namespace Ericksen.Plane.Dilation
noncomputable section
open Local Set Filter Topology Matrix Phase Frame Cartesian Compatibility
open private Ericksen.Plane.radius_square from Ericksen.SphericalNormLaplacian

/-- Read the ambient Cartesian point in the rotated stereographic chart. -/
def sphereDiskRead (U : Mat) (s : Bool) (x : V) := stereoCoord s (U.transpose.mulVec x)

/-- The actual change from equator-centered angular displacement to a
stereographic plane, with independently chosen rulers. -/
def angularToStereo (Q U : Mat) (s : Bool) := sphereDiskRead U s ∘ angularMark Q

/-- The physical angular parametrization is smooth and its differential
is injective at the center of the equatorial chart. -/
theorem angular_mark_immersion (Q : Mat) (o : Q.transpose*Q=1) :
    ContDiff ℝ 1 (angularMark Q) ∧ Function.Injective (fderiv ℝ (angularMark Q) 0) := by
  have lab : ContDiff ℝ 1 angularLabel:=Complex.equivRealProdCLM.contDiff.add contDiff_const
  have smooth:=((regular_shell_mark_smooth 0 Q).of_le (show (1:WithTop ℕ∞)≤2 by decide)).comp lab
  refine ⟨smooth,?_⟩
  have der : HasFDerivAt angularLabel Complex.equivRealProdCLM.toContinuousLinearMap 0:=
    Complex.equivRealProdCLM.hasFDerivAt.add_const _
  have d:=((regular_shell_mark_smooth 0 Q).differentiable (by decide) (angularLabel 0)).hasFDerivAt.comp 0 der
  have ok : Real.sin (angularLabel 0).1≠0:=by simp [angularLabel]
  change Function.Injective (fderiv ℝ (regularShellMark 0 Q ∘ angularLabel) 0)
  rw [d.fderiv]
  exact (shell_differential_injective Q o _ ok).comp Complex.equivRealProdCLM.injective

/-- Every angular displacement parametrizes a physical unit point. -/
theorem angular_mark_unit (Q : Mat) (o : Q.transpose*Q=1) (z : ℂ) :
    dot (angularMark Q z) (angularMark Q z)=1 := by
  rw [←Ericksen.Plane.radius_square]
  rw [show normRadius (angularMark Q z)=1 from (director_shell_radial_read id Q o (angularLabel z)).1]
  norm_num

/-- At positive signed height the forward transition is C¹ and nonsingular.
Differentiating the actual inverse stereographic parametrization recovers
the injective angular differential. -/
theorem angular_stereo_nonsingular (Q U : Mat) (s : Bool)
    (oq : Q.transpose*Q=1) (ou : U.transpose*U=1)
    (side : 0<stereoHeight s (U.transpose.mulVec (angularMark Q 0))) :
    ContDiffAt ℝ 1 (angularToStereo Q U s) 0 ∧
      Function.Injective (fderiv ℝ (angularToStereo Q U s) 0) := by
  let X:=angularMark Q
  let φ:=angularToStereo Q U s
  let back:=fun z=>U.mulVec (stereoMark s z)
  have ⟨cx,inj⟩:=angular_mark_immersion Q oq
  have cr : ContDiffAt ℝ 1 (sphereDiskRead U s) (X 0):=
    (stereo_coord_smooth_at s _ (by dsimp [X];linarith)).comp _ (Cartesian.linear U.transpose).contDiff.contDiffAt
  have cp : ContDiffAt ℝ 1 φ 0:=cr.comp _ cx.contDiffAt
  have cb : ContDiff ℝ 1 back:=(Cartesian.linear U).contDiff.comp (stereo_mark_smooth s)
  have height : Continuous (fun z=>stereoHeight s (U.transpose.mulVec (X z))):=
    (continuous_apply 2).comp ((stereo_turn_smooth s).continuous.comp ((Cartesian.linear U.transpose).continuous.comp cx.continuous))
  have near:=height.continuousAt (x:=0) |>.eventually (lt_mem_nhds side)
  have same : back ∘ φ =ᶠ[𝓝 0] X:=near.mono fun z hz=>(rotated_stereo_inverses U ou s).2 (X z) (angular_mark_unit Q oq z) hz.le
  have d : (fderiv ℝ back (φ 0)).comp (fderiv ℝ φ 0)=fderiv ℝ X 0:=by
    rw [←fderiv_comp 0 (cb.differentiable (by decide) _) (cp.differentiableAt le_rfl),same.fderiv_eq]
  refine ⟨cp,fun a b eq=>inj ?_⟩
  change fderiv ℝ X 0 a=fderiv ℝ X 0 b;rw [←d];exact congrArg (fderiv ℝ back (φ 0)) eq

/-- On the sphere germ the derivative of the actual chart transition
sends the paper's angular velocity to the stereographic velocity. -/
theorem angular_stereo_velocity_germ (Q U : Mat) (s : Bool) (A : V → V)
    (oq : Q.transpose*Q=1) (ou : U.transpose*U=1)
    (side : 0<stereoHeight s (U.transpose.mulVec (angularMark Q 0)))
    (tan : ∀ᶠ y in 𝓝 (angularMark Q 0),dot y y=1 → dot y (A y)=0) :
    ∀ᶠ z in 𝓝 (0:ℂ),stereoVelocity s (sphereFieldInRuler U A) (angularToStereo Q U s z)=
      fderiv ℝ (angularToStereo Q U s) z (angularVelocity Q A z) := by
  let X:=angularMark Q
  let φ:=angularToStereo Q U s
  have cx:=(angular_mark_immersion Q oq).1
  have height : Continuous (fun z=>stereoHeight s (U.transpose.mulVec (X z))):=
    (continuous_apply 2).comp ((stereo_turn_smooth s).continuous.comp ((Cartesian.linear U.transpose).continuous.comp cx.continuous))
  have hs:=height.continuousAt (x:=0) |>.eventually (lt_mem_nhds side)
  have sn : Continuous (fun z=>Real.sin (angularLabel z).1):=Real.continuous_sin.comp (continuous_fst.comp
    (Complex.equivRealProdCLM.continuous.add continuous_const))
  have pole:=sn.continuousAt (x:=0) |>.eventually_ne (show Real.sin (angularLabel 0).1≠0 by simp [angularLabel])
  filter_upwards [hs,pole,cx.continuous.continuousAt.eventually tan] with z good np ty
  have hit : U.mulVec (stereoMark s (φ z))=X z:=(rotated_stereo_inverses U ou s).2 _ (angular_mark_unit Q oq z) good.le
  have reg : ContDiffAt ℝ 1 (sphereDiskRead U s) (X z):=
    (stereo_coord_smooth_at s _ (by linarith)).comp _ (Cartesian.linear U.transpose).contDiff.contDiffAt
  have pushed:=rotated_stereo_velocity_derivative s U ou A (φ z)
  change fderiv ℝ (sphereDiskRead U s) _ (A _)=_ at pushed
  rw [hit] at pushed
  change _=fderiv ℝ (sphereDiskRead U s ∘ X) z _
  rw [fderiv_comp z (reg.differentiableAt le_rfl) (cx.differentiable (by decide) z),ContinuousLinearMap.comp_apply]
  rw [show fderiv ℝ X z (angularVelocity Q A z)=A (X z) from angular_velocity_push_at Q oq A z np (ty (angular_mark_unit Q oq z))]
  exact pushed.symm

end
end Ericksen.Plane.Dilation
