import Ericksen.PlanePrincipalChart
import Ericksen.PlaneCoframe

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Matrix Local Phase Frame Cartesian OrbitPair Tilt
open scoped ContDiff

private def rowMatrix (θ r : ℝ) : Mat :=
  Matrix.diagonal (![r,r⁻¹,1] : V)*(F3.rotation θ).transpose

private def dualMatrix (θ r : ℝ) : Mat :=
  F3.rotation θ*Matrix.diagonal (![r⁻¹,r,1] : V)

private theorem row_det (θ r : ℝ) (hr : 0<r) : (rowMatrix θ r).det=1 := by
  rw [rowMatrix,det_mul,det_transpose,F3.rotation_det,mul_one,det_diagonal]
  simp [Fin.prod_univ_three,hr.ne']

private theorem dual_row (θ r : ℝ) (hr : 0<r) : dualMatrix θ r*rowMatrix θ r=1 := by
  have dd : Matrix.diagonal (![r⁻¹,r,1] : V)*Matrix.diagonal (![r,r⁻¹,1] : V)=1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_three,Matrix.diagonal,Matrix.one_apply,hr.ne']
  rw [dualMatrix,rowMatrix,Matrix.mul_assoc,← Matrix.mul_assoc (Matrix.diagonal _),dd,one_mul]
  exact mul_eq_one_comm.mp (F3.rotation_transpose_mul θ)

private theorem angle_factor (l m k : ℝ) (θ : V → ℝ) (x : V) : angleMetric l m k θ x=
    F3.rotation (θ x)*Matrix.diagonal (![l,m,k] : V)*(F3.rotation (θ x)).transpose := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [angleMetric,blockMatrix,F3.rotation,Matrix.mul_apply,
    Fin.sum_univ_three,Matrix.diagonal,Matrix.vecHead,Matrix.vecTail] <;> first | ring_nf; done | linear_combination -m*(Real.sin_sq_add_cos_sq (θ x))

private theorem dual_pull (θ r l m k : ℝ) :
    let U:=F3.rotation θ; let D:=dualMatrix θ r
    D.transpose*(U*Matrix.diagonal (![l,m,k] : V)*U.transpose)*D=
      Matrix.diagonal (![l/(r^2),m*r^2,k] : V) := by
  let U:=F3.rotation θ; let B:=Matrix.diagonal (![r⁻¹,r,1] : V); let S:=Matrix.diagonal (![l,m,k] : V)
  have unit : U.transpose*U=1:=F3.rotation_transpose_mul _
  change (U*B).transpose*(U*S*U.transpose)*(U*B)=_
  rw [transpose_mul]
  calc
    _ = B.transpose*(U.transpose*U)*S*(U.transpose*U)*B := by simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [unit,mul_one,mul_one]
      ext i j; fin_cases i <;> fin_cases j <;> simp [B,S,Matrix.mul_apply,Fin.sum_univ_three,Matrix.diagonal] <;>
        ring

private theorem dual_gram (θ r : ℝ) :
    (dualMatrix θ r).transpose*dualMatrix θ r=Matrix.diagonal (![1/r^2,r^2,1] : V) := by
  have iden : Matrix.diagonal (![1,1,1] : V)=(1:Mat) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal,Matrix.one_apply]
  have eq:=dual_pull θ r 1 1 1
  dsimp only at eq
  simpa only [iden,mul_one,mul_eq_one_comm.mp (F3.rotation_transpose_mul θ),one_mul] using eq

private theorem dual_axis (θ r : ℝ) : (dualMatrix θ r).mulVec (basisVector 2)=basisVector 2 := by
  funext i; fin_cases i <;> simp [dualMatrix,Matrix.mul_apply,Matrix.mulVec,F3.rotation,Matrix.diagonal,
    Fin.sum_univ_three,basisVector,dotProduct]

/-- A scalar with zero axial derivative on a germ factors through its two transverse coordinates on a neighborhood. -/
theorem transverse_scalar {f : V → ℝ} {o : V}
    (hyp : ∀ᶠ x in 𝓝 o,DifferentiableAt ℝ f x ∧ partialD 2 f x=0) :
    ∃ w : ℝ → ℝ → ℝ,f =ᶠ[𝓝 o] planeValue w := by
  obtain ⟨r,hr,ball⟩:=Metric.mem_nhds_iff.mp hyp
  refine ⟨fun x y => f ![x,y,o 2],?_⟩
  filter_upwards [Metric.ball_mem_nhds o hr] with x hx
  have inside:= (dist_pi_lt_iff hr).mp (Metric.mem_ball.mp hx)
  let L (s : ℝ) : V:=![x 0,x 1,s]
  have mem {s} (hs : s∈Metric.ball (o 2) r) : L s∈Metric.ball o r := by
    rw [Metric.mem_ball,dist_pi_lt_iff hr]; intro i; fin_cases i; exact inside 0; exact inside 1; exact hs
  have dL (s) : HasDerivAt L (basisVector 2) s := by
    apply hasDerivAt_pi.mpr; intro i; fin_cases i <;> simp [L,basisVector] <;> first | exact hasDerivAt_id' s | exact hasDerivAt_const s _
  have d {s} (hs : s∈Metric.ball (o 2) r) : HasDerivAt (f ∘ L) 0 s := by
    have h:=ball (mem hs)
    exact h.2 ▸ h.1.hasFDerivAt.comp_hasDerivAt s (dL s)
  have eq:=Metric.isOpen_ball.is_const_of_deriv_eq_zero (𝕜:=ℝ) (convex_ball (o 2) r).isPreconnected
    (f:=f ∘ L) (fun s hs => (d hs).differentiableAt.differentiableWithinAt) (fun {s} hs => (d hs).deriv)
    (inside 2) (Metric.mem_ball_self hr)
  change f (L (x 2))=f (L (o 2)) at eq
  have same : L (x 2)=x := by funext i; fin_cases i <;> rfl
  rw [same] at eq
  exact eq

private theorem pull_change (F G : V → V) {z : V} (df : DifferentiableAt ℝ F (G z)) (dg : DifferentiableAt ℝ G z) :
    pullMetric (F ∘ G) z=(jac G z).transpose*pullMetric F (G z)*jac G z := by
  simp only [pullMetric,chartJac_eq (df.comp z dg),jac_comp _ _ _ df dg,chartJac_eq df,transpose_mul,Matrix.mul_assoc]

set_option maxHeartbeats 600000 in
/-- Inverting the integrated coframe produces a common unit-area principal parameter chart for the two physical Gram tensors. -/
theorem coordinates_of_principal_angle_axis {c : Chart} (h : PrincipalAngle c) :
    ∃ p : PrincipalCoordinates c,fderiv ℝ p.params p.mark (basisVector 2)=h.pose.Q.mulVec (basisVector 2) := by
  obtain ⟨X,Y,dXY⟩:=integrate_principal_coframe h
  let chart (x : V) : V:=![X x,Y x,x 2]
  let o:=h.origin; let t:=chart o; let R:=fun x => Real.exp (h.p x)
  have pos (x) : 0<R x:=Real.exp_pos _
  have jacs : ∀ᶠ x in 𝓝 o,ContDiffAt ℝ ∞ chart x ∧ jac chart x=rowMatrix (h.θ x) (R x) := by
    filter_upwards [dXY] with x d
    have dz:=(ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 3 => ℝ) 2).hasFDerivAt (x:=x)
    have whole : HasFDerivAt chart (ContinuousLinearMap.pi (![_,_,_] : Fin 3 → V →L[ℝ] ℝ)) x :=
      hasFDerivAt_pi.mpr (fun i => by fin_cases i; exact d.2.2.1; exact d.2.2.2; exact dz)
    refine ⟨contDiffAt_pi.mpr (fun i => by fin_cases i; exact d.1; exact d.2.1; exact (ContinuousLinearMap.proj 2 : V →L[ℝ] ℝ).contDiff.contDiffAt),?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [jac,whole.fderiv,rowMatrix,R,firstRow,secondRow,Tilt.normal,tangent,
      F3.rotation,Matrix.mul_apply,Matrix.diagonal,Fin.sum_univ_three,basisVector,axisForm_apply,dot,Real.exp_neg]
  have j0:=jacs.self_of_nhds
  obtain ⟨e,coe,eo,si⟩:=regular_parameters (j0.1.of_le (by decide)) (show (jac chart o).det≠0 by rw [j0.2,row_det _ _ (pos o)]; norm_num)
  let G : V → V:=e.symm
  have base : G t=o := by change e.symm (chart o)=o; rw [←coe]; exact e.left_inv eo
  have et : t∈e.target := by change chart o∈e.target; rw [←coe]; exact e.map_source eo
  have tend : Tendsto G (𝓝 t) (𝓝 o) := by simpa only [base] using (show ContDiffAt ℝ 2 G t from si).continuousAt.tendsto
  have inv : ∀ᶠ z in 𝓝 t,ContDiffAt ℝ ∞ G z ∧ jac G z=dualMatrix (h.θ (G z)) (R (G z)) := by
    filter_upwards [e.open_target.mem_nhds et,tend.eventually jacs] with z hz d
    have unit : (jac chart (G z)).det≠0 := by rw [d.2,row_det _ _ (pos _)]; norm_num
    have sg : ContDiffAt ℝ ∞ G z:=inverse_parameter_smooth e hz (coe ▸ d.1) (coe ▸ unit)
    have prod:=jac_mul_of_inverse_germ chart G (d.1.differentiableAt (by simp)) (sg.differentiableAt (by simp))
      (Filter.mem_of_superset (e.open_target.mem_nhds hz) (fun y hy => coe ▸ e.right_inv hy))
    rw [d.2] at prod
    have law:=congrArg (fun M : Mat => dualMatrix (h.θ (G z)) (R (G z))*M) prod
    change dualMatrix _ _ * (rowMatrix _ _ * jac G z)=dualMatrix _ _ * 1 at law
    rw [← Matrix.mul_assoc,dual_row _ _ (pos _),one_mul,mul_one] at law
    exact ⟨sg,law⟩
  let W (z : V):=(R (G z))^2
  have hp := h.data.mono fun z d => d.2.2.2
  have ps : ∀ᶠ x in 𝓝 o,ContDiffAt ℝ ∞ h.p x := by
    filter_upwards [eventually_eventually_nhds.mpr hp,h.data] with x law d
    apply smooth_of_measured_derivative law
    simpa only [Function.comp_apply,lower_apply] using lower.contDiff.contDiffAt.comp x (angle_force_smooth d.1)
  have regular := (inv.and (tend.eventually ps)).mono fun z d => ((d.2.exp.comp z d.1.1).pow 2 : ContDiffAt ℝ ∞ W z)
  have vertical : ∀ᶠ z in 𝓝 t,DifferentiableAt ℝ W z ∧ partialD 2 W z=0 := by
    filter_upwards [inv,tend.eventually hp,regular] with z iq dh sw
    refine ⟨sw.differentiableAt (by simp),?_⟩
    have direction : fderiv ℝ G z (basisVector 2)=basisVector 2 := by rw [←mat_action,iq.2,dual_axis]
    have d:=(dh.comp z (iq.1.differentiableAt (by simp)).hasFDerivAt).exp
    change fderiv ℝ (fun z => Real.exp (h.p (G z))^2) z (basisVector 2)=0
    have der := (d.mul d).fderiv
    simp only [Function.comp_apply] at der
    simp only [pow_two]; rw [der]
    simp [direction,axisForm_apply,angleForce,dot,basisVector]
  obtain ⟨w,sep⟩:=transverse_scalar vertical
  let F:=h.pose.act ∘ G
  have smoothAct : ContDiff ℝ ∞ h.pose.act := (SourcePose.linear h.pose.Q).contDiff.add contDiff_const
  have mg : F t=c.base.coords := (congrArg h.pose.act base).trans h.mark
  let a:=Real.sqrt h.l; let b:=Real.sqrt h.m; let E:=Real.sqrt h.k
  have a2 : a^2=h.l:=Real.sq_sqrt h.pl.le; have b2 : b^2=h.m:=Real.sq_sqrt h.pm.le; have e2 : E^2=h.k:=Real.sq_sqrt h.pk.le
  have pa : 0<a:=Real.sqrt_pos.mpr h.pl; have pb : 0<b:=Real.sqrt_pos.mpr h.pm; have pe : 0<E:=Real.sqrt_pos.mpr h.pk
  have vol : a*b*E=1 := by
    have sq : (a*b*E)^2=1 := by rw [mul_pow,mul_pow,a2,b2,e2,h.volume]
    nlinarith only [sq,mul_pos (mul_pos pa pb) pe,sq_nonneg (a*b*E-1)]
  refine ⟨⟨F,t,mg,w,a,b,E,pa,pb,(fun bad => h.gap (a2.symm.trans ((congrArg (fun x : ℝ => x^2) bad).trans b2))),vol,?_,?_,?_⟩,?_⟩
  · filter_upwards [inv,regular,eventually_eventually_nhds.mpr sep] with z iq sw eq
    have ez : W =ᶠ[𝓝 z] planeValue w := eq
    exact ⟨smoothAct.contDiffAt.comp z iq.1,sw.congr_of_eventuallyEq ez.symm,ez.self_of_nhds ▸ sq_pos_of_pos (pos _)⟩
  · filter_upwards [inv,sep] with z iq wz
    rw [show pullMetric F z=_ from pull_change h.pose.act G (smoothAct.contDiffAt.differentiableAt (by simp)) (iq.1.differentiableAt (by simp))]
    have d : jac h.pose.act (G z)=h.pose.Q := by
      let m : Motion:=⟨h.pose.Q,h.pose.unit,h.pose.shift⟩
      exact Motion.jac_act m _
    rw [pullMetric,chartJac_eq (smoothAct.contDiffAt.differentiableAt (by simp)),d,h.pose.unit,mul_one,iq.2,dual_gram _ _]
    change (R (G z))^2=w (z 0) (z 1) at wz
    rw [wz]; ext i j; fin_cases i <;> fin_cases j <;> simp [principalMetric,Matrix.diagonal]
  · have act : Continuous h.pose.act:=smoothAct.continuous
    have source : ∀ᶠ x in 𝓝 o,h.pose.act x∈c.source := act.continuousAt.tendsto.eventually (h.mark.symm ▸ c.openSource.mem_nhds c.hasBase)
    filter_upwards [inv,sep,tend.eventually h.data,tend.eventually source] with z iq wz d hx
    have sf : DifferentiableAt ℝ (placed c ∘ h.pose.act) (G z) :=
      ((c.smooth.contDiffAt (c.openSource.mem_nhds hx)).differentiableAt (by simp)).comp _ (smoothAct.contDiffAt.differentiableAt (by simp))
    change pullMetric ((placed c ∘ h.pose.act) ∘ G) z=_
    rw [pull_change _ _ sf (iq.1.differentiableAt (by simp)),d.2.2.1,angle_factor,iq.2,dual_pull _ _ _ _ _]
    change (R (G z))^2=w (z 0) (z 1) at wz
    rw [wz]; ext i j; fin_cases i <;> fin_cases j <;> simp [principalMetric,Matrix.diagonal,a2,b2,e2]
  · have ig:=inv.self_of_nhds
    change fderiv ℝ (h.pose.act ∘ G) t (basisVector 2)=_
    rw [fderiv_comp t (smoothAct.contDiffAt.differentiableAt (by simp)) (ig.1.differentiableAt (by simp)),ContinuousLinearMap.comp_apply]
    have dir : fderiv ℝ G t (basisVector 2)=basisVector 2 := by rw [←mat_action,ig.2,dual_axis]
    rw [dir]
    let m : Motion:=⟨h.pose.Q,h.pose.unit,h.pose.shift⟩
    change fderiv ℝ m.act (G t) (basisVector 2)=_
    rw [(m.act_deriv _).fderiv,Cartesian.linear_apply]


theorem coordinates_of_principal_angle {c : Chart} (h : PrincipalAngle c) : Nonempty (PrincipalCoordinates c) := by
  obtain ⟨p,_⟩:=coordinates_of_principal_angle_axis h
  exact ⟨p⟩

end
end Ericksen.Plane
