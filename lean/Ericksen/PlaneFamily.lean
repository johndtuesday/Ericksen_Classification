import Ericksen.PlaneExponential
import Ericksen.ListedAffine

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Matrix Local Phase Frame Cartesian
open scoped ContDiff

/-- Germ agreement in regular parameters supplies the connected open sets, density and injectivity required by the project's family predicate. -/
theorem listed_of_parameter_germ (c : Chart) (f : Family) (g h : Motion) (t : V)
    (mark : g.act (f.source t)=c.base.coords)
    (sm : ContDiffAt ℝ 2 (g.act ∘ f.source) t) (det : (jac (g.act ∘ f.source) t).det≠0)
    (reg : ∀ᶠ z in 𝓝 t,f.regular z) (row : ∀ᶠ z in 𝓝 t,placed c (g.act (f.source z))=h.act (f.current z)) :
    listedFamily c f := by
  obtain ⟨e,coe,ht,_⟩:=regular_parameters sm det
  have base : e t=c.base.coords := by rw [show e t=(g.act ∘ f.source) t from congrFun coe t]; exact mark
  have src : ∀ᶠ z in 𝓝 t,e z∈c.source := (e.continuousAt ht).tendsto.eventually (base.symm ▸ c.openSource.mem_nhds c.hasBase)
  have dom : ∀ᶠ z in 𝓝 t,z∈e.source := e.open_source.mem_nhds ht
  have hood:=Filter.Eventually.and (Filter.Eventually.and dom src) (reg.and row)
  obtain ⟨r,pr,H⟩:=Metric.mem_nhds_iff.mp hood
  let B:=Metric.ball t r; let N:=e '' B
  have sub : B⊆e.source := fun z hz => (H hz).1.1
  have conn : IsConnected B := ⟨⟨t,Metric.mem_ball_self pr⟩,(convex_ball t r).isPreconnected⟩
  have openN : IsOpen N := (e.isOpen_image_iff_of_subset_source sub).2 Metric.isOpen_ball
  have eq : (fun z => g.act (f.source z))=(e : V → V) := coe.symm
  refine ⟨g,h,N,B,openN,base ▸ ⟨t,Metric.mem_ball_self pr,rfl⟩,?_,
    conn.image _ (e.continuousOn.mono sub),Metric.isOpen_ball,conn,fun z hz => (H hz).2.1,?_,?_,?_,fun z hz => (H hz).2.2⟩
  · rintro _ ⟨z,hz,rfl⟩; exact (H hz).1.2
  · rw [eq]; exact e.injOn.mono sub
  · rw [eq]
  · rw [eq]; exact subset_closure

/-- Diagonal unit-area exponential metric with independent horizontal and axial stretch factors. -/
def expMetric (P Q H a b E : ℝ) (z : V) : Mat :=
  let W:=H*(Real.exp (P*z 0+Q*z 1))^2
  !![W*a^2,0,0;0,W*b^2,0;0,0,E^2]

/-- The two explicit exponential developments realize the prescribed pair of metrics in the same coordinates. -/
theorem exponential_pair_metrics {P Q H a b E : ℝ} (slope : 0<P^2+Q^2) (pH : 0<H) (pa : 0<a) (pb : 0<b) (z : V) :
    let l:=b/a; let R:=Real.sqrt (H/(P^2+Q^2)); let A:=Real.sqrt (a*b/angleMultiplier P Q l)
    pullMetric (expDevelopment P Q (-Q) P 1 R) z=expMetric P Q H 1 1 1 z ∧
    pullMetric (expDevelopment P Q (-Q/l) (P*l) E (A*R)) z=expMetric P Q H a b E z := by
  let l:=b/a; let R:=Real.sqrt (H/(P^2+Q^2)); let A:=Real.sqrt (a*b/angleMultiplier P Q l)
  have pl : 0<l:=div_pos pb pa
  have ⟨_,_,one,two⟩:=spiral_scales (P:=P) (Q:=Q) slope pa pb
  change A^2*(P^2+(Q/l)^2)=_ at one; change A^2*(Q^2+(P*l)^2)=_ at two
  have rad : R^2*(P^2+Q^2)=H := by rw [show R^2=H/(P^2+Q^2) from Real.sq_sqrt (div_pos pH slope).le,div_mul_cancel₀ _ slope.ne']
  have mix : P*Q+(-Q/l)*(P*l)=0 := by field_simp [pl.ne']; ring
  constructor
  · change pullMetric (expDevelopment P Q (-Q) P 1 R) z=_
    rw [development_gram]; have zero : P*Q+ -Q*P=0 := by ring
    ext i j; fin_cases i <;> fin_cases j <;> simp [expMetric,zero,mul_comm Q P] <;>
      linear_combination (Real.exp (P*z 0+Q*z 1))^2*rad
  · change pullMetric (expDevelopment P Q (-Q/l) (P*l) E (A*R)) z=_
    rw [development_gram]
    have entry₁ : (A*R)^2*(P^2+(-Q/l)^2)=H*a^2 := by linear_combination R^2*one+a^2*rad
    have entry₂ : (A*R)^2*(Q^2+(P*l)^2)=H*b^2 := by linear_combination R^2*two+b^2*rad
    ext i j; fin_cases i <;> fin_cases j <;> simp [expMetric,mix] <;>
      first | linear_combination (Real.exp (P*z 0+Q*z 1))^2*entry₁ | linear_combination (Real.exp (P*z 0+Q*z 1))^2*entry₂

/-- An F5 model with its two rigid motions, a regular marked parameter, and
agreement of the actual placement on a germ at that parameter. -/
structure MarkedCylinder (c : Chart) where
  A : ℝ
  M : ℝ
  K : ℝ
  E : ℝ
  R : ℝ
  positive : 0<A
  radius : 0<R
  volume : A^2*M*E=1
  g : Motion
  h : Motion
  o : V
  regular : 0<o 0
  mark : g.act (cyl (o 0) (o 1) (o 2))=c.base.coords
  row : ∀ᶠ z in 𝓝 o,placed c (g.act (cyl (z 0) (z 1) (z 2)))=
    h.act (cyl (A*z 0) (M*z 1+K*Real.log (z 0/R)) (E*z 2))

/-- A regular marked cylinder gives the existing listed-family conclusion. -/
theorem MarkedCylinder.listed {c : Chart} (m : MarkedCylinder c) :
    listedFamily c (.logCylinder m.A m.M m.K m.E m.R m.positive m.radius m.volume) := by
  apply listed_of_parameter_germ c (.logCylinder m.A m.M m.K m.E m.R m.positive m.radius m.volume) m.g m.h m.o m.mark _ _ _ m.row
  · exact ((Cartesian.linear m.g.Q).contDiff.add contDiff_const).contDiffAt.comp _ (cylinder_smooth _)
  · change (jac (m.g.act ∘ F3.source) m.o).det≠0
    rw [jac_comp _ _ _ (Motion.act_deriv _ _).differentiableAt ((cylinder_smooth _).differentiableAt (by norm_num)),
      Motion.jac_act,F3.source_jac,det_mul,det_mul,F3.rotation_det,one_mul]
    have oq:=congrArg Matrix.det m.g.orthogonal; rw [det_mul,det_transpose,det_one] at oq
    apply mul_ne_zero (fun z => by rw [z,zero_mul] at oq; norm_num at oq)
    simpa [F3.scaleColumns,det_fin_three] using m.regular.ne'
  · exact (continuous_apply (0 : Fin 3)).continuousAt.eventually (lt_mem_nhds m.regular)

/-- The measured axial columns of the two developments, in the very motions
of the marked F5 row. Distinct planar stretches force nonaffine angular data. -/
def AxialDevelopment (c : Chart) (F : V → V) (o : V) (a b E : ℝ) : Prop :=
  ∃ m : MarkedCylinder c,m.E=E ∧ fderiv ℝ F o (basisVector 2)=m.g.Q.mulVec (basisVector 2) ∧
    fderiv ℝ (placed c ∘ F) o (basisVector 2)=m.E • m.h.Q.mulVec (basisVector 2) ∧
    (a≠b → m.K≠0 ∨ m.M^2≠1)

theorem listed_of_axial {c F o a b E} (h : AxialDevelopment c F o a b E) :
    ∃ (A M K E' R₀ : ℝ) (hA : 0<A) (hR : 0<R₀) (vol : A^2*M*E'=1),
      listedFamily c (.logCylinder A M K E' R₀ hA hR vol) := by
  obtain ⟨m,_⟩:=h
  exact ⟨_,_,_,_,_,_,_,_,m.listed⟩

/-- At unequal positive stretch ratio a nonconstant exponential has logarithmic
shear or angular multiplier different in absolute value from one. -/
theorem angular_parameters_nonaffine {P Q l : ℝ} (slope : 0<P^2+Q^2) (pos : 0<l) (neq : l≠1) :
    angleShear P Q l≠0 ∨ (angleMultiplier P Q l)^2≠1 := by
  by_contra! bad
  have pm:=multiplier_positive slope pos
  have m : angleMultiplier P Q l=1 := by nlinarith only [pm,bad.2,sq_nonneg (angleMultiplier P Q l-1)]
  have freq:=angle_elimination (P:=P) (Q:=Q) slope.ne' pos.ne'
  have x:=freq 1 0; have y:=freq 0 1
  rw [m,bad.1] at x y
  simp at x y
  by_cases p : P=0
  · have q : Q≠0 := by intro z; rw [p,z] at slope; norm_num at slope
    have h : Q*l=Q := by have eq:=(eq_div_iff pos.ne').mp x; linarith only [eq]
    exact neq (by apply mul_left_cancel₀ q; simpa using h)
  · exact neq (by apply mul_left_cancel₀ p; simpa using y.symm)

private theorem development_axis {F : V → V} (g : Motion) {P Q S T E R : ℝ} {o : V}
    (same : F =ᶠ[𝓝 o] g.act ∘ expDevelopment P Q S T E R) :
    fderiv ℝ F o (basisVector 2)=E • g.Q.mulVec (basisVector 2) := by
  have sm:=(cylinder_smooth _).comp o (parameters_smooth P Q S T E R o)
  have dif : DifferentiableAt ℝ (expDevelopment P Q S T E R) o:=sm.differentiableAt (by norm_num)
  rw [same.fderiv_eq,fderiv_comp o (g.act_deriv _).differentiableAt dif,ContinuousLinearMap.comp_apply]
  have axis : fderiv ℝ (expDevelopment P Q S T E R) o (basisVector 2)=E • basisVector 2 := by
    rw [←mat_action,development_jac,←mulVec_mulVec]
    funext i; fin_cases i <;> simp [F3.rotation,mulVec,Fin.sum_univ_three,dotProduct,basisVector]
  rw [axis,map_smul,(g.act_deriv _).fderiv,Cartesian.linear_apply]

/-- The exponential developments give a marked F5 row and both actual axial derivatives. -/
theorem axial_of_exponential_metrics (c : Chart) (F : V → V) (o : V)
    (mark : F o=c.base.coords) (sm : ContDiffAt ℝ 2 F o)
    (P Q H a b E : ℝ) (slope : 0<P^2+Q^2) (pH : 0<H) (pa : 0<a) (pb : 0<b) (volume : a*b*E=1)
    (source : pullMetric F =ᶠ[𝓝 o] expMetric P Q H 1 1 1)
    (target : pullMetric (placed c ∘ F) =ᶠ[𝓝 o] expMetric P Q H a b E) :
    AxialDevelopment c F o a b E := by
  let l:=b/a; let R:=Real.sqrt (H/(P^2+Q^2)); let M:=angleMultiplier P Q l; let K:=angleShear P Q l
  let A:=Real.sqrt (a*b/M)
  let params:=expParameters P Q (-Q) P 1 R
  let S:=expDevelopment P Q (-Q) P 1 R
  let D:=expDevelopment P Q (-Q/l) (P*l) E (A*R)
  have hp : 0<l:=div_pos pb pa
  have hr : 0<R:=Real.sqrt_pos.mpr (div_pos pH slope)
  obtain ⟨ha,vv,_,_⟩:=spiral_scales (P:=P) (Q:=Q) slope pa pb
  change 0<A at ha; change A^2*M=a*b at vv
  have vol : A^2*M*E=1 := vv ▸ volume
  let fam:=Family.logCylinder A M K E R ha hr vol
  have devS : ContDiffAt ℝ 2 S o := (cylinder_smooth _).comp _ (parameters_smooth _ _ _ _ _ _ _)
  have devD : ContDiffAt ℝ 2 D o := (cylinder_smooth _).comp _ (parameters_smooth _ _ _ _ _ _ _)
  have nondeg (f : V → V) (sf : ContDiffAt ℝ 2 f o) (a b E : ℝ) (ne : a*b*E≠0)
      (eq : pullMetric f o=expMetric P Q H a b E o) : (jac f o).det≠0 := by
    intro bad; have rd:=congrArg Matrix.det eq
    rw [pullMetric,chartJac_eq (sf.differentiableAt (by norm_num)),det_mul,det_transpose,bad,zero_mul] at rd
    simp [expMetric,det_fin_three] at rd
    exact (by rcases rd with h|h|h|h|h <;> simp_all [Real.exp_ne_zero] : False)
  have mets z:=exponential_pair_metrics (E:=E) slope pH pa pb z
  have nz₁:=nondeg S devS 1 1 1 (by norm_num) (mets o).1
  have nz₂:=nondeg D devD a b E (by rw [volume]; norm_num) (mets o).2
  obtain ⟨g,gs⟩:=developments_rigid F S o sm devS nz₁ (source.trans (Filter.Eventually.of_forall fun z => (mets z).1.symm))
  have df : ContDiffAt ℝ 2 (placed c ∘ F) o := (show ContDiffAt ℝ 2 (placed c) (F o) by
    rw [mark]; exact (c.smooth.contDiffAt (c.openSource.mem_nhds c.hasBase)).of_le (by decide)).comp _ sm
  obtain ⟨h,ht⟩:=developments_rigid (placed c ∘ F) D o df devD nz₂ (target.trans (Filter.Eventually.of_forall fun z => (mets z).2.symm))
  have srcEq (z) : fam.source (params z)=S z := rfl
  have rad (z) : 0<params z 0 := mul_pos hr (Real.exp_pos _)
  have dstEq (z) : fam.current (params z)=D z := by
    have logR : Real.log (R*Real.exp (P*z 0+Q*z 1)/R)=P*z 0+Q*z 1 := by rw [mul_div_cancel_left₀ _ hr.ne',Real.log_exp]
    change cyl (A*(R*_)) (M*(-Q*z 0+P*z 1)+K*Real.log (R*_/R)) (E*(1*z 2))=cyl _ _ _
    rw [logR,show M*(-Q*z 0+P*z 1)+K*(P*z 0+Q*z 1)=_ from angle_elimination slope.ne' hp.ne' _ _,one_mul]
    simp [expParameters,mul_assoc]
  have params_reg : (jac params o).det≠0 := by
    change (jac (expParameters P Q (-Q) P 1 R) o).det≠0
    rw [parameters_jac]; simp [det_fin_three]
    have rpos:=rad o
    change 0<R*Real.exp (P*o 0+Q*o 1) at rpos
    nlinarith only [mul_pos rpos slope]
  obtain ⟨k,coe,mem,_⟩:=regular_parameters (parameters_smooth _ _ _ _ _ _ _) params_reg
  have out : ∀ᶠ t in 𝓝 (params o),fam.regular t ∧ placed c (g.act (fam.source t))=h.act (fam.current t) := by
    have eq : Filter.map params (𝓝 o)=𝓝 (params o) := by simpa only [coe] using k.map_nhds_eq mem
    rw [← eq,Filter.eventually_map]; filter_upwards [gs,ht] with z iz jz
    exact ⟨rad z,by rw [srcEq,← iz,dstEq]; exact jz⟩
  let model : MarkedCylinder c:=⟨A,M,K,E,R,ha,hr,vol,g,h,params o,rad o,
    gs.self_of_nhds.symm.trans mark,out.mono fun _ h => h.2⟩
  refine ⟨model,rfl,?_,?_,?_⟩
  · simpa only [one_smul] using (development_axis g (P:=P) (Q:=Q) (S:=-Q) (T:=P) (E:=1) (R:=R) gs)
  · exact development_axis h (P:=P) (Q:=Q) (S:=-Q/l) (T:=P*l) (E:=E) (R:=A*R) ht
  · intro neq
    apply angular_parameters_nonaffine slope hp
    intro eq; exact neq (by have z:=(div_eq_iff pa.ne').mp eq; simpa [eq_comm] using z)

/-- Matching the two physical Gram matrices to the exponential metrics on a marked parameter germ gives actual F5 agreement, with the motions and all local chart data. -/
theorem listed_of_exponential_metrics (c : Chart) (F : V → V) (o : V)
    (mark : F o=c.base.coords) (sm : ContDiffAt ℝ 2 F o)
    (P Q H a b E : ℝ) (slope : 0<P^2+Q^2) (pH : 0<H) (pa : 0<a) (pb : 0<b) (volume : a*b*E=1)
    (source : pullMetric F =ᶠ[𝓝 o] expMetric P Q H 1 1 1)
    (target : pullMetric (placed c ∘ F) =ᶠ[𝓝 o] expMetric P Q H a b E) :
    ∃ (A M K E' R₀ : ℝ) (hA : 0<A) (hR : 0<R₀) (vol : A^2*M*E'=1),
      listedFamily c (.logCylinder A M K E' R₀ hA hR vol) :=
  listed_of_axial (axial_of_exponential_metrics c F o mark sm P Q H a b E slope pH pa pb volume source target)

end
end Ericksen.Plane
