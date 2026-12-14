import Ericksen.CenteredMeridianDescent

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix Meridian

private theorem fd (q : V) : ContDiffAt ℝ 2 F3.source q := by
  have c (i : Fin 3) : ContDiffAt ℝ 2 (fun z : V => z i) q := (ContinuousLinearMap.proj i : V →L[ℝ] ℝ).contDiff.contDiffAt
  apply contDiffAt_pi.mpr; intro i; fin_cases i
  exact (c 0).mul (c 1).cos
  exact (c 0).mul (c 1).sin
  exact c 2

private theorem det_source (q : V) : (jac F3.source q).det=q 0 := by
  rw [F3.source_jac,det_mul,F3.rotation_det,one_mul]; simp [F3.scaleColumns,det_fin_three]

private theorem reg_target (x : V) (h : 0<(x 0)^2+(x 1)^2) : ∃ q : V,0<q 0 ∧ x=F3.source q := by
  obtain ⟨v,r,u,eq⟩ := off_axis_spherical_parameters x h
  have sq : 0<1-(v 2)^2 := by nlinarith only [mul_pos (sub_pos.mpr u.2) (show 0<1+v 2 by linarith only [u.1])]
  exact ⟨![v 0*Real.sqrt (1-(v 2)^2),v 1,v 0*v 2],mul_pos r (Real.sqrt_pos.mpr sq),eq⟩

private theorem angular_column_of_lift {H F : V → V} {z : V} {k : ℝ}
    (hr : 0<H z 0) (dH : DifferentiableAt ℝ H z) (dF : DifferentiableAt ℝ F (F3.source z))
    (eq : F ∘ F3.source =ᶠ[𝓝 z] F3.source ∘ H)
    (rot : fderiv ℝ F (F3.source z) ((axisRotation 1).field (F3.source z))=(axisRotation k).field (F (F3.source z))) :
    fderiv ℝ H z (basisVector 1)=k • basisVector 1 := by
  have det : (jac F3.source (H z)).det≠0 := by rw [det_source]; exact hr.ne'
  have mat : (jac F3.source (H z)).mulVec=fderiv ℝ F3.source (H z) := funext (mat_action _ _)
  have inj : Function.Injective (fderiv ℝ F3.source (H z)) := mat ▸ Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr det))
  have chain := DFunLike.congr_fun (eq.fderiv_eq (𝕜:=ℝ)) (basisVector 1)
  rw [fderiv_comp z dF ((fd z).differentiableAt (by norm_num)),fderiv_comp z ((fd _).differentiableAt (by norm_num)) dH] at chain
  apply inj
  rw [map_smul,cylindrical_longitude_column,axial_rate_smul,mul_one]
  simpa only [ContinuousLinearMap.comp_apply,cylindrical_longitude_column,rot,show F (F3.source z)=F3.source (H z) from eq.self_of_nhds] using chain.symm

/-- A normalized physical mark has a genuine local cylindrical phase.
The meridian map in the conclusion is the supplied G. Its regularity
and the longitude function are obtained from the physical placement. -/
theorem realized_cylindrical_phase {d : V} {G : P → P} {k : ℝ} {p : P}
    (m : RealizedMeridianMark d G k p) :
    ContDiffAt ℝ 2 G p ∧ 0<G p 0 ∧ ∃ ψ : P → ℝ,ContDiffAt ℝ 2 ψ p ∧
      placed m.frame.chart ∘ F3.source =ᶠ[𝓝 (meridianEmbedding p)]
        quotientPlacement (fun u => G u 0) (fun u => G u 1) ψ k 1 := by
  let o := meridianEmbedding p
  let F := placed m.frame.chart
  have sm : ContDiffAt ℝ 2 F (F3.source o) := by
    rw [source_meridian_section,←m.mark]
    exact (m.frame.chart.smooth.contDiffAt (m.frame.chart.openSource.mem_nhds m.frame.chart.hasBase)).of_le (by decide)
  obtain ⟨v,hv,val⟩ := reg_target (F o) m.offAxis
  obtain ⟨e,coe,ev,inv⟩ := regular_parameters (fd v) (by rw [det_source]; exact hv.ne')
  let H := e.symm ∘ F ∘ F3.source
  have base : (F ∘ F3.source) o=F3.source v := by change F (F3.source o)=_; rw [source_meridian_section]; exact val
  have atH : H o=v := by change e.symm ((F ∘ F3.source) o)=v; rw [base,←coe,e.left_inv ev]
  have cs := sm.comp o (fd o)
  have reg : ContDiffAt ℝ 2 H o := (base.symm ▸ inv : ContDiffAt ℝ 2 e.symm ((F ∘ F3.source) o)).comp o cs
  have mem : (F ∘ F3.source) o∈e.target := base.symm ▸ coe ▸ e.map_source ev
  have eq : F ∘ F3.source =ᶠ[𝓝 o] F3.source ∘ H := by
    filter_upwards [cs.continuousAt.eventually (e.open_target.mem_nhds mem)] with z hz
    exact ((congrFun coe (e.symm ((F ∘ F3.source) z))).symm.trans (e.right_inv hz)).symm
  have positive : ∀ᶠ z in 𝓝 o,0<H z 0 := ((continuous_apply 0).continuousAt.comp (f:=H) reg.continuousAt).eventually
    (lt_mem_nhds (show 0<H o 0 by rw [atH]; exact hv))
  have rot := m.rotation
  rw [m.mark,←source_meridian_section p] at rot
  let L := fun z : V => H z-k • z 1 • basisVector 1
  let A := fun u : P => H (meridianEmbedding u)
  let ψ := fun u => A u 1
  have cols : ∀ᶠ z in 𝓝 o,DifferentiableAt ℝ L z ∧ fderiv ℝ L z (basisVector 1)=0 := by
    filter_upwards [positive,reg.eventually (by norm_num),(fd o).continuousAt.eventually (sm.eventually (by norm_num)),
      eq.eventuallyEq_nhds,(fd o).continuousAt.eventually rot] with z hr sH sF eqz push
    have col := angular_column_of_lift hr (sH.differentiableAt (by norm_num)) (sF.differentiableAt (by norm_num)) eqz push
    let pr := (ContinuousLinearMap.proj 1 : V →L[ℝ] ℝ)
    have d := (sH.differentiableAt (by norm_num)).hasFDerivAt.sub ((pr.hasFDerivAt.smul_const (basisVector 1)).const_smul k)
    refine ⟨d.differentiableAt,?_⟩
    change fderiv ℝ L z _=0
    rw [show fderiv ℝ L z=_ from d.fderiv]
    simp [pr,col,basisVector]
  have desc := longitude_section_descent L cols
  have sectG : G =ᶠ[𝓝 p] radiusHeight ∘ A := by
    filter_upwards [m.agreement,meridianEmbedding.continuous.continuousAt.eventually eq,
      meridianEmbedding.continuous.continuousAt.eventually positive] with u h he ph
    change G u=cylindricalReading (F (meridianEmbedding u)) at h
    change F (F3.source (meridianEmbedding u))=F3.source (A u) at he
    rw [source_meridian_section] at he
    rw [h,he,cylindrical_source_reading (le_of_lt ph)]; rfl
  have sA : ContDiffAt ℝ 2 A p := ContDiffAt.comp (g:=H) (f:=(meridianEmbedding : P → V)) p reg meridianEmbedding.contDiff.contDiffAt
  have cp : 0<G p 0 := by rw [sectG.self_of_nhds]; change 0<H o 0; rw [atH]; exact hv
  refine ⟨(radiusHeight.contDiff.contDiffAt.comp p sA).congr_of_eventuallyEq sectG,cp,ψ,
    (ContinuousLinearMap.proj 1 : V →L[ℝ] ℝ).contDiff.contDiffAt.comp p sA,?_⟩
  have sect : radiusHeight o=p := by ext i; fin_cases i <;> rfl
  have pulled := radiusHeight.continuous.continuousAt (x:=o) |>.eventually (sect.symm ▸ sectG)
  filter_upwards [eq,desc,pulled] with z he hz hG
  change F (F3.source z)=F3.source (H z) at he
  have lift : H z=A (radiusHeight z)+k • z 1 • basisVector 1 := by
    apply sub_eq_iff_eq_add.mp
    change H z-k • z 1 • basisVector 1=A (radiusHeight z)-k • (meridianEmbedding (radiusHeight z) 1) • basisVector 1 at hz
    simpa [meridianEmbedding] using hz
  have c0 := congrFun lift 0; have c1 := congrFun lift 1; have c2 := congrFun lift 2
  change G (radiusHeight z)=radiusHeight (A (radiusHeight z)) at hG
  change F (F3.source z)=_
  rw [he]
  unfold F3.source quotientPlacement
  have param : (![z 0,z 2]:P)=radiusHeight z := by ext i; fin_cases i <;> rfl
  rw [param]
  dsimp only
  rw [hG]
  have b0 : H z 0=A (radiusHeight z) 0 := by simpa [basisVector] using c0
  have b1 : H z 1=k*z 1+ψ (radiusHeight z) := by simpa [ψ,basisVector,mul_comm,add_comm] using c1
  have b2 : H z 2=A (radiusHeight z) 2 := by simpa [basisVector] using c2
  rw [b0,b1,b2,one_mul]; rfl

end
end Ericksen.Plane
