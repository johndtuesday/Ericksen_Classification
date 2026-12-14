import Ericksen.PhysicalSphericalReturn
import Ericksen.RepeatedPlaneNormal
import Ericksen.PlaneFamily

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame Ericksen.Phase.KillingFlow Ericksen.Plane.Dilation
open scoped ContDiff
noncomputable section

/-- The usual spherical parametrization is smooth and factors into its radius
and a unit direction vector in the Euclidean Cartesian metric. -/
theorem spherical_parameters_measure :
    ContDiff ℝ ∞ F4.source ∧ ∀ r θ φ : ℝ,
    spherical r θ φ=r • spherical 1 θ φ ∧ dot (spherical r θ φ) (spherical r θ φ)=r^2 := by
  constructor
  · apply contDiff_pi.mpr
    let p (i : Fin 3) := (ContinuousLinearMap.proj i : V →L[ℝ] ℝ)
    intro i;fin_cases i
    · exact (((p 0).contDiff.mul (p 1).contDiff.sin).mul (p 2).contDiff.cos)
    · exact (((p 0).contDiff.mul (p 1).contDiff.sin).mul (p 2).contDiff.sin)
    · exact ((p 0).contDiff.mul (p 1).contDiff.cos)
  intro r θ φ
  constructor
  · ext i;fin_cases i <;> simp [spherical] <;> ring
  · simp [spherical,dot,Fin.sum_univ_three]
    linear_combination r^2*(Real.sin θ)^2*(Real.sin_sq_add_cos_sq φ)+r^2*(Real.sin_sq_add_cos_sq θ)

/-- A fixed proper rotation makes any marked nonzero material radius an
equatorial point in a regular spherical chart. This also covers Cartesian poles. -/
theorem marked_equatorial_frame {v : V} (nz : v≠0) :
    ∃ S : Mat,S.transpose*S=1 ∧ S.det=1 ∧
      S.mulVec (spherical (normRadius v) (Real.pi/2) (Real.pi/2))=v := by
  let R:=normRadius v;let u:=R⁻¹ • v
  have pr : 0<R:=(radial_length_square v).2.2 nz
  have unit : dotProduct u u=1:=by
    change dotProduct (R⁻¹ • v) (R⁻¹ • v)=1
    rw [smul_dotProduct,dotProduct_smul,show dotProduct v v=R^2 from (radial_length_square v).2.1.symm]
    simp only [smul_eq_mul];field_simp [pr.ne'];ring
  obtain ⟨w,ww,wu,_⟩:=Ericksen.Repeated.common_unit_normal u 0
  obtain ⟨S,orth,det,b,_⟩:=rotation_frame_of_pair u w unit ww ((dotProduct_comm u w).trans wu)
  have e : spherical R (Real.pi/2) (Real.pi/2)=R • (basisVector 1 : V) := by
    ext i;fin_cases i <;> simp (config:={decide:=true}) [spherical,basisVector]
  exact ⟨S,orth,det,by rw [e,mulVec_smul,b,show u=R⁻¹ • v from rfl,smul_smul,mul_inv_cancel₀ pr.ne',one_smul]⟩

/-- The positive-radius Cartesian Family 4 formula gives the project's full
listed-family predicate. The regular connected parameter neighborhood contains
the material mark after a fixed choice of spherical axes. -/
theorem listed_spherical_forward {c : Chart} {C D : V} {P : Mat} {K : ℝ}
    (orth : P.transpose*P=1) (form : ∀ᶠ X in 𝓝 c.base.coords,
      let R:=normRadius (X-D);0<R ∧ 0<P.det*R^3+K ∧
      placed c X=C+(F4.radius P.det K R/R) • P.mulVec (X-D)) :
    ∃ (Q : Mat) (oq : Q.transpose*Q=1),listedFamily c (.sphereSphere Q K oq) := by
  let v:=c.base.coords-D
  let R:=normRadius v
  have pos : 0<R:=form.self_of_nhds.1
  have nz : v≠0:=by intro zero;change 0<normRadius v at pos;simpa [zero,normRadius,dot] using pos
  obtain ⟨S,os,ds,mark⟩:=marked_equatorial_frame nz
  let Q:=P*S
  have oq : Q.transpose*Q=1:=by simp [Q,transpose_mul,Matrix.mul_assoc,←Matrix.mul_assoc P.transpose P,orth,os]
  have dq : Q.det=P.det:=by simp [Q,det_mul,ds]
  let f:=Family.sphereSphere Q K oq
  let g : Motion:=⟨S,os,D⟩
  let h : Motion:=⟨1,by simp,C⟩
  let t:V:=![R,Real.pi/2,Real.pi/2]
  have base : g.act (f.source t)=c.base.coords:=by
    change S.mulVec (spherical (normRadius v) (Real.pi/2) (Real.pi/2))+D=_
    rw [mark];exact sub_add_cancel ..
  have sf : ContDiffAt ℝ 2 F4.source t:=spherical_parameters_measure.1.contDiffAt.of_le (by decide)
  have smooth : ContDiffAt ℝ 2 (g.act ∘ f.source) t := by
    have sg : ContDiff ℝ 2 g.act:=by simpa only [Motion.act,←Cartesian.linear_apply] using (Cartesian.linear S).contDiff.add (contDiff_const (c:=D))
    exact sg.contDiffAt.comp t sf
  have jacU := F4.source_unit t pos (by change Real.sin (Real.pi/2)≠0;rw [Real.sin_pi_div_two];norm_num)
  have det : (jac (g.act ∘ f.source) t).det≠0:=by
    change (jac (g.act ∘ F4.source) t).det ≠ 0
    rw [jac_comp _ _ _ (g.act_deriv _).differentiableAt (sf.differentiableAt (by decide)),g.jac_act,det_mul,show g.Q.det=1 from ds,one_mul]
    exact isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp jacU)
  have lim : Tendsto (g.act ∘ f.source) (𝓝 t) (𝓝 c.base.coords):=by rw [←base];exact smooth.continuousAt.tendsto
  have pr : ∀ᶠ q : V in 𝓝 t,0<q 0:=(continuous_apply (0:Fin 3)).continuousAt.tendsto.eventually (eventually_gt_nhds pos)
  have sn : ∀ᶠ q : V in 𝓝 t,Real.sin (q 1)≠0:=(Real.continuous_sin.comp (continuous_apply (1:Fin 3))).continuousAt.eventually_ne (by change Real.sin (Real.pi/2)≠0;rw [Real.sin_pi_div_two];norm_num)
  have data : ∀ᶠ q in 𝓝 t,f.regular q ∧ placed c (g.act (f.source q))=h.act (f.current q) := by
    filter_upwards [lim.eventually form,pr,sn] with q law qr qs
    let u:=spherical 1 (q 1) (q 2)
    have src : f.source q=q 0 • u:=(spherical_parameters_measure.2 ..).1
    have disp : g.act (f.source q)-D=S.mulVec (f.source q):=add_sub_cancel_right _ _
    have sq : dot (g.act (f.source q)-D) (g.act (f.source q)-D)=(q 0)^2:=by
      rw [disp,motion_column_pair g];exact (spherical_parameters_measure.2 ..).2
    have len : normRadius (g.act (f.source q)-D)=q 0 := by rw [normRadius,sq,Real.sqrt_sq qr.le]
    simp only [Function.comp_apply] at law
    rw [len] at law
    refine ⟨⟨qr,by rw [dq];exact law.2.1,qs⟩,?_⟩
    rw [law.2.2,disp,src,mulVec_smul,mulVec_smul,smul_smul,div_mul_cancel₀ _ qr.ne']
    change _=(1:Mat).mulVec (Q.mulVec (spherical (F4.radius Q.det K (q 0)) (q 1) (q 2)))+C
    rw [one_mulVec,(spherical_parameters_measure.2 ..).1,mulVec_smul,dq,show Q=P*S from rfl,←mulVec_mulVec,add_comm]
  exact ⟨Q,oq,listed_of_parameter_germ c f g h t base smooth det (data.mono fun _ h=>h.1) (data.mono fun _ h=>h.2)⟩

/-- The spherical correspondence of Proposition B.5, in the original
isochoric chart and the project's actual based Family 4 predicate. -/
theorem physical_spherical_listed {c : Chart} {C : V} (iso : isochoric c) (off : placed c c.base.coords≠C)
    (action : inverseRulerAction c (placed c c.base.coords) (fun φ => φ.Q.det=1 ∧ φ.act C=C)) :
    ∃ (Q : Mat) (K : ℝ) (oq : Q.transpose*Q=1),listedFamily c (.sphereSphere Q K oq) := by
  obtain ⟨D,P,K,orth,h⟩:=based_spherical_forward_form iso off action
  obtain ⟨Q,oq,listed⟩:=listed_spherical_forward (C:=C) (D:=D) orth h
  exact ⟨Q,K,oq,listed⟩
end
end Ericksen.Variable
