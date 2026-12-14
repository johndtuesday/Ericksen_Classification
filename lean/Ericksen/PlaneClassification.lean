import Ericksen.PlaneStretchCoordinates
import Ericksen.PrincipalProduct

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Matrix Local Phase Frame Cartesian
open scoped ContDiff

/-- Agreement with the two affine parameter developments forces affine agreement of the physical placement at the mark. -/
theorem affine_of_affine_parameters (c : Chart) (F : V → V) (o : V) (mark : F o=c.base.coords)
    (s : V ≃L[ℝ] V) (d : V →L[ℝ] V) (b k : V) (src : ∀ᶠ z in 𝓝 o,F z=s z+b)
    (dst : ∀ᶠ z in 𝓝 o,placed c (F z)=d z+k) :
    ∃ L : V →L[ℝ] V,∃ h : V,placed c =ᶠ[𝓝 c.base.coords] fun z => L z+h := by
  let L:=d.comp (s.symm : V →L[ℝ] V)
  have base : s.symm (c.base.coords-b)=o := by rw [← mark,src.self_of_nhds,add_sub_cancel_right,s.symm_apply_apply]
  have tend : Tendsto (fun z => s.symm (z-b)) (𝓝 c.base.coords) (𝓝 o) := by
    have ct : Continuous (fun z : V => s.symm (z-b)) := s.symm.continuous.comp (continuous_id.sub continuous_const)
    simpa only [base] using ct.continuousAt (x:=c.base.coords) |>.tendsto
  refine ⟨L,k-L b,?_⟩
  filter_upwards [tend.eventually src,tend.eventually dst] with x hs hd
  rw [hs,s.apply_symm_apply,sub_add_cancel] at hd
  change placed c x=L (x-b)+k at hd
  rw [hd,map_sub]; abel

private theorem constant_model (H a b E : ℝ) (z : V) (hH : 0<H) :
    let D:=Matrix.diagonal (![Real.sqrt H*a,Real.sqrt H*b,E] : V)
    pullMetric (Cartesian.linear D) z=expMetric 0 0 H a b E z := by
  let D:=Matrix.diagonal (![Real.sqrt H*a,Real.sqrt H*b,E] : V)
  have eq : jac (Cartesian.linear D) z=D := by
    ext i j; simp [jac,(Cartesian.linear D).hasFDerivAt.fderiv,Cartesian.linear_apply,Matrix.mulVec,basisVector,dotProduct]
  change pullMetric (Cartesian.linear D) z=_
  rw [pullMetric,chartJac_eq (Cartesian.linear D).differentiableAt,eq]
  ext i j; fin_cases i <;> fin_cases j <;> simp [D,expMetric,mul_apply,Fin.sum_univ_three,Matrix.diagonal] <;>
    first | linear_combination a^2*(Real.sq_sqrt hH.le) | linear_combination b^2*(Real.sq_sqrt hH.le) | ring

/-- The zero-slope pair of constant plane metrics can occur only on an affine placement germ. -/
theorem affine_of_constant_plane_metrics (c : Chart) (F : V → V) (o : V) (mark : F o=c.base.coords)
    (sm : ContDiffAt ℝ 2 F o) (H a b E : ℝ) (hH : 0<H) (ha : 0<a) (hb : 0<b) (he : E≠0)
    (src : pullMetric F =ᶠ[𝓝 o] expMetric 0 0 H 1 1 1)
    (dst : pullMetric (placed c ∘ F) =ᶠ[𝓝 o] expMetric 0 0 H a b E) :
    ∃ L : V →L[ℝ] V,∃ h : V,placed c =ᶠ[𝓝 c.base.coords] fun z => L z+h := by
  let D (a b E : ℝ) := Matrix.diagonal (![Real.sqrt H*a,Real.sqrt H*b,E] : V)
  let S (a b E : ℝ) := Cartesian.linear (D a b E)
  have jacS (a b E : ℝ) : jac (S a b E) o=D a b E := by
    ext i j; simp [S,jac,(Cartesian.linear (D a b E)).hasFDerivAt.fderiv,Cartesian.linear_apply,Matrix.mulVec,basisVector,dotProduct]
  have det (a b E : ℝ) (a' : a≠0) (b' : b≠0) (e' : E≠0) : (jac (S a b E) o).det≠0 := by
    rw [jacS]; simp [D,det_fin_three,Matrix.diagonal,Real.sqrt_ne_zero'.mpr hH,a',b',e']
  have tsm : ContDiffAt ℝ 2 (placed c ∘ F) o := (show ContDiffAt ℝ 2 (placed c) (F o) by
    rw [mark]; exact (c.smooth.contDiffAt (c.openSource.mem_nhds c.hasBase)).of_le (by decide)).comp _ sm
  obtain ⟨g,gs⟩:=developments_rigid F (S 1 1 1) o sm (S 1 1 1).contDiff.contDiffAt (det _ _ _ one_ne_zero one_ne_zero one_ne_zero)
    (src.trans (Filter.Eventually.of_forall fun z => (constant_model H 1 1 1 z hH).symm))
  obtain ⟨h,hd⟩:=developments_rigid (placed c ∘ F) (S a b E) o tsm (S a b E).contDiff.contDiffAt (det _ _ _ ha.ne' hb.ne' he)
    (dst.trans (Filter.Eventually.of_forall fun z => (constant_model H a b E z hH).symm))
  let M:=g.Q*D 1 1 1
  have unit : IsUnit M := by
    apply (Matrix.isUnit_iff_isUnit_det _).mpr; rw [det_mul,isUnit_iff_ne_zero]
    have ug:=congrArg Matrix.det g.orthogonal; rw [det_mul,det_transpose,det_one] at ug
    apply mul_ne_zero (fun z => by rw [z,zero_mul] at ug; norm_num at ug)
    rw [←jacS]; exact det _ _ _ one_ne_zero one_ne_zero one_ne_zero
  let m:=Cartesian.linear M
  let e:=(LinearEquiv.ofBijective m.toLinearMap ⟨Matrix.mulVec_injective_iff_isUnit.mpr unit,Matrix.mulVec_surjective_iff_isUnit.mpr unit⟩).toContinuousLinearEquiv
  apply affine_of_affine_parameters c F o mark e ((Cartesian.linear h.Q).comp (S a b E)) g.offset h.offset _ hd
  filter_upwards [gs] with z eq
  change F z=M.mulVec z+g.offset
  simpa only [M,← mulVec_mulVec] using eq

/-- On a nonaffine physical germ the two reciprocal-flatness equations, in area-normalized principal coordinates, suffice for listed F5 agreement. -/
theorem axial_of_principal_rectangle (c : Chart) (F : V → V) (o : V) (mark : F o=c.base.coords)
    (sm : ContDiffAt ℝ 2 F o) (nonaff : ∀ L : V →L[ℝ] V,∀ k : V,¬placed c =ᶠ[𝓝 c.base.coords] fun x => L x+k)
    (w : ℝ → ℝ → ℝ) (a b E : ℝ) (pa : 0<a) (pb : 0<b) (volume : a*b*E=1)
    (src : pullMetric F =ᶠ[𝓝 o] principalMetric w 1 1 1)
    (dst : pullMetric (placed c ∘ F) =ᶠ[𝓝 o] principalMetric w a b E)
    {I J : Set ℝ} (oi : IsOpen I) (oj : IsOpen J) (ci : Convex ℝ I) (cj : Convex ℝ J)
    (xi : o 0∈I) (yj : o 1∈J) (pos : ∀ x∈I,∀ y∈J,0<w x y)
    (flatX : ∀ y∈J,∀ x∈I,let g:=fun t => w t y
      DifferentiableAt ℝ g x ∧ DifferentiableAt ℝ (deriv g) x ∧ deriv (deriv g) x=0)
    (flatY : ∀ x∈I,∀ y∈J,let g:=fun t => (w x t)⁻¹
      DifferentiableAt ℝ g y ∧ DifferentiableAt ℝ (deriv g) y ∧ deriv (deriv g) y=0) :
    AxialDevelopment c F o a b E := by
  obtain ⟨p,B,q,D,den,shape⟩:=reciprocal_flat_rectangle w oi oj ci cj xi yj pos flatX flatY
  let n:=p*o 0+B; let d:=q*o 1+D; let G:=integratedParameters o n d p q
  have pd : 0<d:=den _ yj
  have pn : 0<n := by
    have eq := (eq_div_iff pd.ne').mp (shape _ xi _ yj)
    change 0<p*o 0+B; rw [←eq]; exact mul_pos (pos _ xi _ yj) pd
  have xi' : ∀ᶠ z in 𝓝 o,z 0∈I := (continuous_apply (0 : Fin 3)).continuousAt.tendsto.eventually (oi.mem_nhds xi)
  have yj' : ∀ᶠ z in 𝓝 o,z 1∈J := (continuous_apply (1 : Fin 3)).continuousAt.tendsto.eventually (oj.mem_nhds yj)
  have data := (xi'.and yj').mono (fun z h => shape _ h.1 _ h.2)
  have sg : ContDiffAt ℝ 2 G 0:=integrated_smooth _ _ _ _ _ _
  have mg : F (G 0)=c.base.coords := (congrArg F (integrated_origin o n d p q)).trans mark
  have sf : ContDiffAt ℝ 2 (F ∘ G) 0 := (show ContDiffAt ℝ 2 F (G 0) by simpa only [G,integrated_origin] using sm).comp _ sg
  have tf : ContDiffAt ℝ 2 (placed c ∘ F) o := (show ContDiffAt ℝ 2 (placed c) (F o) by
    rw [mark]; exact (c.smooth.contDiffAt (c.openSource.mem_nhds c.hasBase)).of_le (by decide)).comp _ sm
  have s:=integrate_separated_metric F o w 1 1 1 p B q D sm pn pd data src
  have t:=integrate_separated_metric (placed c ∘ F) o w a b E p B q D tf pn pd data dst
  by_cases nz : 0<(p/2)^2+(q/2)^2
  · obtain ⟨m,em,ds,dt,ang⟩:=axial_of_exponential_metrics c (F ∘ G) 0 mg sf _ _ _ a b E nz (mul_pos pn pd) pa pb volume s t
    have axis : fderiv ℝ G 0 (basisVector 2)=basisVector 2 := by
      rw [←mat_action,show jac G 0=_ from integrated_jac _ _ _ _ _ _]
      funext i; fin_cases i <;> simp [Matrix.mulVec,Matrix.diagonal,Fin.sum_univ_three,dotProduct,basisVector]
    have same (H : V → V) (dH : DifferentiableAt ℝ H o) :
        fderiv ℝ (H ∘ G) 0 (basisVector 2)=fderiv ℝ H o (basisVector 2) := by
      have back : G 0=o:=integrated_origin _ _ _ _ _
      rw [fderiv_comp 0 (back.symm ▸ dH) (sg.differentiableAt (by norm_num)),ContinuousLinearMap.comp_apply,axis,back]
    refine ⟨m,em,(same F (sm.differentiableAt (by norm_num))).symm.trans ds,?_,ang⟩
    exact (same (placed c ∘ F) (tf.differentiableAt (by norm_num))).symm.trans dt
  · have pz : p=0 := by by_contra h; nlinarith [sq_pos_of_ne_zero h,sq_nonneg q] 
    have qz : q=0 := by by_contra h; nlinarith [sq_pos_of_ne_zero h,sq_nonneg p]
    have he : E≠0 := by intro z; simp [z] at volume
    obtain ⟨L,k,eq⟩:=affine_of_constant_plane_metrics c (F ∘ G) 0 mg sf (n*d) a b E (mul_pos pn pd) pa pb he
      (by simpa only [G,n,d,pz,qz,zero_div] using s) (by simpa only [G,n,d,pz,qz,zero_div] using t)
    exact (nonaff L k eq).elim

theorem listed_of_principal_rectangle (c : Chart) (F : V → V) (o : V) (mark : F o=c.base.coords)
    (sm : ContDiffAt ℝ 2 F o) (nonaff : ∀ L : V →L[ℝ] V,∀ k : V,¬placed c =ᶠ[𝓝 c.base.coords] fun x => L x+k)
    (w : ℝ → ℝ → ℝ) (a b E : ℝ) (pa : 0<a) (pb : 0<b) (volume : a*b*E=1)
    (src : pullMetric F =ᶠ[𝓝 o] principalMetric w 1 1 1)
    (dst : pullMetric (placed c ∘ F) =ᶠ[𝓝 o] principalMetric w a b E)
    {I J : Set ℝ} (oi : IsOpen I) (oj : IsOpen J) (ci : Convex ℝ I) (cj : Convex ℝ J)
    (xi : o 0∈I) (yj : o 1∈J) (pos : ∀ x∈I,∀ y∈J,0<w x y)
    (flatX : ∀ y∈J,∀ x∈I,let g:=fun t => w t y
      DifferentiableAt ℝ g x ∧ DifferentiableAt ℝ (deriv g) x ∧ deriv (deriv g) x=0)
    (flatY : ∀ x∈I,∀ y∈J,let g:=fun t => (w x t)⁻¹
      DifferentiableAt ℝ g y ∧ DifferentiableAt ℝ (deriv g) y ∧ deriv (deriv g) y=0) :
    ∃ (A M K E' R₀ : ℝ) (hA : 0<A) (hR : 0<R₀) (vol : A^2*M*E'=1),
      listedFamily c (.logCylinder A M K E' R₀ hA hR vol) :=
  listed_of_axial (axial_of_principal_rectangle c F o mark sm nonaff w a b E pa pb volume src dst oi oj ci cj xi yj pos flatX flatY)

end
end Ericksen.Plane
