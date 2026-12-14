import Ericksen.PressureDilationGerm

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes MeasureTheory

/-- Under physical unit determinant the mismatch field vanishes exactly
when the two centered pure dilations match at the mark. -/
theorem mismatch_zero_iff_radial_match (F : V→V) (q p x : V) (df : DifferentiableAt ℝ F x) (vol : (chartJac F x).det=1) :
    eulerMismatchField F q p x=0 ↔ fderiv ℝ F x (x-q)=F x-p := by
  have push:=euler_mismatch_push F q p x df vol
  have inj : Function.Injective (fderiv ℝ F x):=by
    have j : (jac F x).det=1:=chartJac_eq df ▸ vol
    rw [show (fderiv ℝ F x : V→V)=(jac F x).mulVec from (funext fun w=>mat_action F x w).symm]
    exact Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr (j.symm ▸ isUnit_one))
  constructor
  · intro e;rw [e,map_zero] at push;exact sub_eq_zero.mp push.symm
  · intro e;apply inj;rw [push,e,sub_self,map_zero]

/-- Nonpositive opposite-ruler correlation forces Euler matching on the
entire unit section and in a Cartesian neighborhood at every interior
label. No sign or magnitude constraint on the constant pressure slope enters. -/
theorem nonpositive_correlation_dilation_germ (F G : V→V) (P : V→ℝ) (Y D : Generator 1) (q p : V) (U T : Mat)
    (g c k : ℝ) (M : ℝ×ℝ→ℝ×ℝ) (B : Set (ℝ×ℝ))
    (cy : Y.field q=0) (cd : D.field p=0) (ou : U.transpose*U=1) (du : U.det=1)
    (ot : T.transpose*T=1) (dt : T.det=1) (sg : Y.spin=g • U.mulVec (basisVector 2)) (sc : D.spin=c • T.mulVec (basisVector 2))
    (reg : ∀ z,ContDiffAt ℝ 2 F (regularShellMark q U z) ∧ ContDiffAt ℝ 1 P (regularShellMark q U z))
    (law : ∀ z,∀ᶠ v in 𝓝 (regularShellMark q U z),(chartJac F v).det=1 ∧
      fderiv ℝ F v (Y.field v)=D.field (F v) ∧ fderiv ℝ P v (Y.field v)=k)
    (data : ∀ z∈sphereWorkDomain,let x:=regularShellMark q U z
      (∃ K,gramEnergy F =ᶠ[𝓝 x] fun _=>K) ∧ pressureBalances (pullMetric F) P x)
    (chart : regularInverseQuotient F G P Y D q p U T g c k M B) :
    let u:=inverseRadiusProfile G q p T;let h:=inversePressureProfile G P p T
    (roundAreaIntegral (fun b=>h b*azimuthDerivative c u b*Real.exp (-3*u b))≤0 ∨
     roundAreaIntegral (fun b=>Real.exp (-3*u b)*azimuthDerivative c h b)≤0) →
    (∀ z∈sphereWorkDomain,let x:=regularShellMark q U z;fderiv ℝ F x (x-q)=F x-p) ∧
    ∀ z : ℝ×ℝ,z.1∈Ioo 0 Real.pi → z.2∈Ioo 0 (2*Real.pi) →
      ∀ᶠ x in 𝓝 (regularShellMark q U z),fderiv ℝ F x (x-q)=F x-p := by
  intro u h sign
  let Z:=eulerMismatchField F q p
  let m:=fun z : ℝ×ℝ=>angularMismatch D g (vectorShellProfile F q p U) z.1 z.2
  have corr:=regular_sphere_target_energy F G P Y D q p U T g c k M B cy cd ou du ot dt sg sc reg law data chart
  have small : roundAreaIntegral (fun z=>dot (m z) (m z))≤0:=by
    rcases sign with a|b
    · exact corr.1.trans_le a
    · exact corr.2.trans_le (mul_nonpos_of_nonneg_of_nonpos (by norm_num) b)
  have zero:=sphere_square_rigidity m (regular_mismatch_continuous F D q p U g fun z=>(reg z).1) small
  have matched (z) (hz : z∈sphereWorkDomain) := sub_eq_zero.mp ((physical_euler_mismatch F Y D q p U g z.1 z.2 cy cd ou du sg
    ((reg z).1.differentiableAt (by decide)) (law z).self_of_nhds.2.1).trans (zero z hz))
  refine ⟨matched,?_⟩
  intro z hs ht
  have here : ∀ᶠ a in 𝓝 z,Z (regularShellMark q U a)=0:=by
    filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds (show z∈(Ioo 0 Real.pi) ×ˢ (Ioo 0 (2*Real.pi)) from ⟨hs,ht⟩)] with a ha
    apply (mismatch_zero_iff_radial_match F q p _ ((reg a).1.differentiableAt (by decide)) (law a).self_of_nhds.1).2
    exact matched a ⟨⟨ha.1.1.le,ha.2.1.le⟩,⟨ha.1.2.le,ha.2.2.le⟩⟩
  have germs:=eventually_eventually_nhds.mpr (law z)
  have near:=((reg z).1.eventually (by norm_num))
  have vanish:=commuting_zero_angular_germ Z Y q U g z cy ou du sg (Real.sin_pos_of_pos_of_lt_pi hs.1 hs.2).ne' here (by
    filter_upwards [germs,near] with y e d
    exact ⟨(euler_mismatch_regular F q p y d).differentiableAt le_rfl,
      euler_mismatch_transport F Y D q p y cy cd d (e.mono fun _ b=>b.1) (e.mono fun _ b=>b.2.1)⟩)
  filter_upwards [vanish,law z,near] with y v w d
  exact (mismatch_zero_iff_radial_match F q p y (d.differentiableAt (by decide)) w.1).1 v

end
end Ericksen.Plane.Dilation
