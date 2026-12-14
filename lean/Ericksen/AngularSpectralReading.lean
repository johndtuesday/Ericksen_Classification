import Ericksen.RotationMobilityBounds
import Ericksen.FiniteSpectralRoots

namespace Ericksen.Plane.Meridian
open Set Filter Topology Local Phase Frame Cartesian Matrix
noncomputable section

/-- Unit-direction meridional block with a separate circumferential column. -/
def meridianBlock (R Z : P → ℝ) (κ : ℝ) (y : P) : Mat :=
  !![partial₂ 0 R y,0,partial₂ 1 R y;0,κ*R y/y 0,0;partial₂ 0 Z y,0,partial₂ 1 Z y]

/-- With locally constant phase the angular entry in the physical unit-direction
gradient is κR/r. Both polar rotations are retained in Cartesian coordinates. -/
theorem constant_phase_jac {f : V → V} {R Z ψ : P → ℝ} {q : V} (κ u θ : ℝ)
    (hr : 0<q 0) (df : DifferentiableAt ℝ f (F3.source q))
    (dR : DifferentiableAt ℝ R (radiusHeight q)) (dZ : DifferentiableAt ℝ Z (radiusHeight q))
    (flat : ψ =ᶠ[𝓝 (radiusHeight q)] fun _ => θ)
    (agree : f ∘ F3.source =ᶠ[𝓝 q] quotientPlacement R Z ψ κ u) :
    jac f (F3.source q) = F3.rotation (κ*q 1+u*θ)*meridianBlock R Z κ (radiusHeight q)*(F3.rotation (q 1)).transpose := by
  have replacePhase : f ∘ F3.source =ᶠ[𝓝 q] quotientPlacement R Z (fun _ => θ) κ u := by
    filter_upwards [agree,radiusHeight.continuous.continuousAt.eventually flat] with p eq h
    rw [show radiusHeight p=![p 0,p 2] by ext i; fin_cases i <;> rfl] at h
    rw [eq]; simp only [quotientPlacement,h]
  have chain : jac f (F3.source q)*jac F3.source q=jac (quotientPlacement R Z (fun _ => θ) κ u) q := by
    rw [←jac_comp _ _ _ df ((F3.source_smooth q).differentiableAt le_rfl)]
    ext i j; exact congrArg (fun L : V →L[ℝ] V => L (basisVector j) i) replacePhase.fderiv_eq
  have cancel : F3.scaleColumns (q 0)*F3.scaleColumns ((q 0)⁻¹)=1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [F3.scaleColumns,mul_apply,Fin.sum_univ_three,one_apply,hr.ne']
  rw [F3.source_jac,quotient_placement_jac κ u dR dZ (differentiableAt_const θ)] at chain
  have normed := congrArg (fun A : Mat => A*F3.scaleColumns ((q 0)⁻¹)) chain
  simp only [Matrix.mul_assoc,cancel,mul_one] at normed
  have factor : jac f (F3.source q)*F3.rotation (q 1)=F3.rotation (κ*q 1+u*θ)*meridianBlock R Z κ (radiusHeight q) := by
    rw [normed]; apply congrArg (fun A : Mat => F3.rotation (κ*q 1+u*θ)*A)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [meridianBlock,F3.scaleColumns,mul_apply,Fin.sum_univ_three,
      partial₂,radiusHeight,div_eq_mul_inv,hr.ne']
    ring
  rw [←factor,Matrix.mul_assoc,mul_eq_one_comm.mp (F3.rotation_transpose_mul _),mul_one]

theorem conjugate_pencil_det (Q K : Mat) (orth : Q.transpose*Q=1) (μ : ℝ) :
    (BlockStress.conjugate Q K-μ • (1:Mat)).det=(K-μ • (1:Mat)).det := by
  have unit := mul_eq_one_comm.mp orth
  have eq : BlockStress.conjugate Q K-μ • (1:Mat)=Q*(K-μ • 1)*Q.transpose := by
    simp [BlockStress.conjugate,mul_sub,sub_mul,Matrix.mul_smul,Matrix.smul_mul,unit]
  rw [eq,det_mul,det_mul,det_transpose]
  linear_combination (K-μ • (1:Mat)).det*BlockStress.det_square Q orth

/-- The block's spatial characteristic determinant vanishes at (κR/r)². -/
theorem meridian_angular_root (R Z : P → ℝ) (κ : ℝ) (y : P) :
    let L := meridianBlock R Z κ y
    (L*L.transpose-(κ*R y/y 0)^2 • (1:Mat)).det=0 := by
  simp [meridianBlock,det_fin_three,mul_apply,Fin.sum_univ_three,one_apply,pow_two,transpose_apply,Matrix.vecHead,Matrix.vecTail]

/-- Read the angular principal stretch from the actual fixed spatial spectrum
at one point of a locally phase-flat quotient. -/
theorem angular_value_mem_spectrum {c : Chart} {U : Mat} {d : Vec 3} {R Z ψ : P → ℝ} {q : V} (κ u θ : ℝ)
    (hr : 0<q 0) (mem : F3.source q ∈ c.source) (orth : U.transpose*U=1)
    (spec : spatialB c (placed c (F3.source q))=BlockStress.conjugate U (diagonal d))
    (dR : DifferentiableAt ℝ R (radiusHeight q)) (dZ : DifferentiableAt ℝ Z (radiusHeight q))
    (flat : ψ =ᶠ[𝓝 (radiusHeight q)] fun _ => θ)
    (agree : placed c ∘ F3.source =ᶠ[𝓝 q] quotientPlacement R Z ψ κ u) :
    ∃ i, d i=(κ*R (radiusHeight q)/q 0)^2 := by
  let x := F3.source q
  let J := jac (placed c) x
  let L := meridianBlock R Z κ (radiusHeight q)
  let μ := (κ*R (radiusHeight q)/q 0)^2
  have grad := constant_phase_jac κ u θ hr
    ((c.smooth.contDiffAt (c.openSource.mem_nhds mem)).differentiableAt (by simp)) dR dZ flat agree
  have spatial : spatialB c (placed c x)=J*J.transpose := by
    change (let F := gradient c.place (c.inverse (c.place ⟨x⟩)).coords; F*F.transpose)=_
    rw [c.leftInv _ mem]; rfl
  have root : (spatialB c (placed c x)-μ • (1:Mat)).det=0 := by
    rw [spatial,show J=_ from grad,BlockStress.gram_right _ _ (F3.rotation_transpose_mul _),
      BlockStress.gram_left,conjugate_pencil_det _ _ (F3.rotation_transpose_mul _)]
    exact meridian_angular_root R Z κ (radiusHeight q)
  change (spatialB c (placed c (F3.source q))-μ • (1:Mat)).det=0 at root
  rw [spec,frame_pencil_det U d orth] at root
  obtain ⟨i,_,h⟩ := Finset.prod_eq_zero_iff.mp root
  exact ⟨i,sub_eq_zero.mp h⟩

/-- Restricting a regular parameter germ to the marked-angle section retains
a genuine two-dimensional neighborhood of its radius and height. -/
theorem radius_height_germ {q : V} {A : P → Prop} (h : ∀ᶠ p in 𝓝 q,A (radiusHeight p)) :
    ∀ᶠ y in 𝓝 (radiusHeight q),A y := by
  let sec := fun y : P => (![y 0,q 1,y 1] : V)
  have c : Continuous sec := by apply continuous_pi; intro i; fin_cases i <;> first | exact continuous_apply _ | exact continuous_const
  have base : sec (radiusHeight q)=q := by ext i; fin_cases i <;> rfl
  have proj (y : P) : radiusHeight (sec y)=y := by ext i; fin_cases i <;> rfl
  have h' := (c.continuousAt (x:=radiusHeight q)).eventually (base ▸ h)
  exact h'.mono fun y hy => proj y ▸ hy

/-- A continuous reading locally taking values among three fixed stretches
has a constant germ, even when eigenvalues coincide. -/
theorem locally_fixed_spectral_value {f : P → ℝ} {x : P} {d : Vec 3} (ct : ContinuousAt f x)
    (values : ∀ᶠ y in 𝓝 x,∃ i,d i=f y) : ∃ i, f =ᶠ[𝓝 x] fun _ => d i := by
  obtain ⟨i,hi⟩ := values.self_of_nhds
  have avoid (j) : ∀ᶠ y in 𝓝 x, d j ≠ d i → f y ≠ d j := by
    by_cases eq : d j=d i
    · exact Filter.Eventually.of_forall fun _ h => False.elim (h eq)
    · have n : f x≠d j := by rw [←hi]; exact Ne.symm eq
      exact (ct.eventually (compl_singleton_mem_nhds n)).mono fun _ h _ => h
  refine ⟨i,?_⟩
  filter_upwards [Filter.eventually_all.mpr avoid,values] with y sep val
  obtain ⟨j,hj⟩ := val
  by_contra h
  exact sep j (hj ▸ h) hj.symm
/-- Throughout a neighborhood of the physical mark, the positive radius
ratio is constant and its squared angular stretch is one fixed spectral entry. -/
theorem phase_flat_radius_germ {d : Vec 3} (s : BasedFrame d) {R Z ψ : P → ℝ} {q : V} {κ u θ : ℝ}
    (hr : 0<q 0) (mark : F3.source q=s.chart.base.coords) (hk : κ≠0) (pos : 0<R (radiusHeight q))
    (rR : ContDiffAt ℝ 1 R (radiusHeight q)) (rZ : ContDiffAt ℝ 1 Z (radiusHeight q))
    (flat : ψ =ᶠ[𝓝 (radiusHeight q)] fun _ => θ)
    (agree : placed s.chart ∘ F3.source =ᶠ[𝓝 q] quotientPlacement R Z ψ κ u) :
    ∃ (i : Fin 3) (a : ℝ), 0<a ∧ (κ*a)^2=d i ∧ R =ᶠ[𝓝 (radiusHeight q)] fun y => a*y 0 := by
  let x := radiusHeight q
  let F := fun y : P => (κ*R y/y 0)^2
  have hx : 0<x 0 := hr
  have pr := radiusHeight.continuous.continuousAt (x:=q)
  have sx : ∀ᶠ t in 𝓝 q,F3.source t∈s.chart.source :=
    (F3.source_smooth q).continuousAt.eventually (by rw [mark];exact s.chart.openSource.mem_nhds s.chart.hasBase)
  have ct : ContinuousAt (placed s.chart ∘ F3.source) q :=
    (s.chart.smooth.continuousOn.continuousAt (s.chart.openSource.mem_nhds (mark ▸ s.chart.hasBase))).comp
      (F3.source_smooth q).continuousAt
  have base : (placed s.chart ∘ F3.source) q=s.point := congrArg (placed s.chart) mark
  have tend : Tendsto (placed s.chart ∘ F3.source) (𝓝 q) (𝓝 s.point) := by simpa only [base] using ct.tendsto
  have spectrum := tend.eventually s.frame
  have finite : ∀ᶠ y in 𝓝 x,∃ i,d i=F y := by
    apply radius_height_germ (q:=q)
    filter_upwards [spectrum,sx,(continuous_apply (0:Fin 3)).continuousAt.eventually (lt_mem_nhds hr),
      pr.eventually (rR.eventually (by norm_num)),pr.eventually (rZ.eventually (by norm_num)),
      pr.eventually flat.eventuallyEq_nhds,agree.eventuallyEq_nhds] with p sp hs hp dr dz fl ag
    exact angular_value_mem_spectrum κ u θ hp hs sp.2.1 sp.2.2.1 (dr.differentiableAt le_rfl)
      (dz.differentiableAt le_rfl) fl ag
  have continuousF : ContinuousAt F x :=
    ((continuousAt_const.mul rR.continuousAt).div (continuous_apply _).continuousAt hx.ne').pow 2
  obtain ⟨i,same⟩ := locally_fixed_spectral_value continuousF finite
  let a := R x / x 0
  have ha : 0<a := div_pos pos hx
  have idx : (κ*a)^2=d i := by simpa [F,a,mul_div_assoc] using same.self_of_nhds
  refine ⟨i,a,ha,idx,?_⟩
  filter_upwards [same,(continuous_apply (0:Fin 2)).continuousAt.eventually (lt_mem_nhds hx),
    rR.continuousAt.eventually (lt_mem_nhds pos)] with y eq hy ry
  have sq : κ^2*(R y/y 0)^2=κ^2*a^2 := by
    simpa only [F,mul_div_assoc,mul_pow] using eq.trans idx.symm
  exact (div_eq_iff hy.ne').mp ((sq_eq_sq₀ (div_nonneg ry.le hy.le) ha.le).mp
    (mul_left_cancel₀ (pow_ne_zero 2 hk) sq))

end
end Ericksen.Plane.Meridian
