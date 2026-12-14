import Ericksen.TranslationPolar

namespace Ericksen.OrbitPair
noncomputable section
open Set Filter Topology Matrix Local Cartesian Phase Frame Compatibility Tilt

private theorem unit_pair (x y : ℝ) : ∃ r a b : ℝ,0≤r ∧ a^2+b^2=1 ∧ x=r*a ∧ y=r*b := by
  let r := Real.sqrt (x^2+y^2)
  have pos : 0≤x^2+y^2 := by positivity
  have sq : r^2=x^2+y^2 := Real.sq_sqrt pos
  by_cases z : r=0
  · refine ⟨0,1,0,le_rfl,by norm_num,?_,?_⟩ <;> rw [z] at sq <;> nlinarith only [sq,sq_nonneg x,sq_nonneg y]
  · refine ⟨r,x/r,y/r,Real.sqrt_nonneg _,?_,?_,?_⟩
    · field_simp [z]; nlinarith only [sq]
    · field_simp [z]
    · field_simp [z]

/-- Align any nonzero material translation by an orientation-preserving
Cartesian rotation. The conversion of translation speed is strictly positive. -/
theorem align_source_axis (u : V) (nu : u≠0) : ∃ p : SourcePose,∃ n : ℝ,0<n ∧ n • p.Q.mulVec (basisVector 2)=u := by
  obtain ⟨h,a,b,_,unit,hx,hy⟩ := unit_pair (u 0) (u 1)
  obtain ⟨n,c,s,np,cs,hz,hs⟩ := unit_pair (u 2) h
  have pn : 0<n := by
    by_contra! z
    have e := le_antisymm z np
    rw [e,zero_mul] at hs hz
    rw [hs,zero_mul] at hx hy
    apply nu; funext i; fin_cases i <;> assumption
  let A := horizontalMatrix (-b) a
  let B : Mat := !![c,0,s;0,1,0;-s,0,c]
  have ua : A.transpose*A=1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [A,horizontalMatrix,mul_apply,Fin.sum_univ_three] <;> nlinarith only [unit]
  have ub : B.transpose*B=1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [B,mul_apply,Fin.sum_univ_three] <;> nlinarith only [cs]
  have da : A.det=1 := by simp [A,horizontalMatrix,det_fin_three]; nlinarith only [unit]
  have db : B.det=1 := by simp [B,det_fin_three]; nlinarith only [cs]
  let p : SourcePose := ⟨A*B,by rw [transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc A.transpose A,ua,one_mul,ub],
    by rw [det_mul,da,db,mul_one],0⟩
  refine ⟨p,n,pn,?_⟩
  change n • (A*B).mulVec (basisVector 2)=_
  rw [← mulVec_mulVec]; rw [hs] at hx hy
  funext i; fin_cases i <;> simp [A,B,horizontalMatrix,mulVec,dotProduct,basisVector,Fin.sum_univ_three] <;> nlinarith

/-- Principality of the aligned source axis pulls back to the specified
material vector, retaining the same eigenvalue. -/
theorem principal_transport {c : Chart} {p : SourcePose} {o u : V} {n : ℝ} {mark : p.act o=c.base.coords}
    (axis : n • p.Q.mulVec (basisVector 2)=u)
    (pr : principalSource (p.chart c o mark) o (basisVector 2)) : principalSource c c.base.coords u := by
  have hx : p.act o∈c.source := mark ▸ c.hasBase
  have read (k : Chart) (x v w : V) : pulledMetric k ⟨x⟩ v w=dot (fderiv ℝ (placed k) x v) (fderiv ℝ (placed k) x w) := by
    change dot ((jac (placed k) x).mulVec v) ((jac (placed k) x).mulVec w)=_; rw [mat_action,mat_action]
  have ortho (v w : V) : dot (p.Q.mulVec v) (p.Q.mulVec w)=dot v w := by
    change dotProduct _ _=_; rw [dotProduct_mulVec,← mulVec_transpose,mulVec_mulVec,p.unit,one_mulVec]; rfl
  obtain ⟨m,pw⟩ := pr; refine ⟨m,fun w => ?_⟩
  let y := p.Q.transpose.mulVec w
  have fy : p.Q.mulVec y=w := by change p.Q.mulVec (p.Q.transpose.mulVec w)=_; rw [mulVec_mulVec,mul_eq_one_comm.mp p.unit,one_mulVec]
  have eq := pw y; rw [read,SourcePose.chart_derivative hx,SourcePose.chart_derivative hx,mark,← ortho (basisVector 2) y,fy] at eq
  rw [read,← axis,map_smul]
  change dotProduct (n • _) _=m*dotProduct (n • _) _
  rw [smul_dotProduct,smul_dotProduct]; change n*dot _ _=m*(n*dot _ _)
  rw [eq]; ring

/-- Appendix H, Nonprincipal translation (H.S3). For a matched nonzero pair
of translations and a fixed material trace pair, nonprincipality at the mark
forces positive affine agreement on a neighborhood of the mark. -/
theorem nonprincipal_translation_affine (c : Chart) (inc : incompressible c) (u v : V) (L B : ℝ)
    (nu : u≠0) (nv : v≠0)
    (push : ∀ᶠ x in 𝓝 c.base.coords,fderiv ℝ (placed c) x u=v)
    (fixed : ∀ᶠ x in 𝓝 c.base.coords,tracePair (pullMetric (placed c) x)=![L,B])
    (nonprincipal : ¬principalSource c c.base.coords u) : affinePositive c := by
  obtain ⟨p,n,pn,axis⟩ := align_source_axis u nu
  let o := p.back c.base.coords
  have mark : p.act o=c.base.coords := p.act_back _
  let k := p.chart c o mark
  have tend : Tendsto p.act (𝓝 o) (𝓝 c.base.coords) := by
    have ct : Continuous p.act := (SourcePose.linear p.Q).continuous.add continuous_const
    simpa only [mark] using ct.continuousAt (x := o) |>.tendsto
  have src := tend.eventually (c.openSource.mem_nhds c.hasBase)
  have pair : ∀ᶠ x in 𝓝 o,tracePair (pullMetric (placed k) x)=![L,B] := by
    filter_upwards [src,tend.eventually fixed] with x hx eq
    have unit : p.Q.transpose.transpose*p.Q.transpose=1 := by simpa using mul_eq_one_comm.mp p.unit
    have e := BlockStress.pair_conj p.Q.transpose (pullMetric (placed c) (p.act x)) unit
    rw [show pullMetric (placed k) x=_ from SourcePose.chart_metric hx]
    simpa only [BlockStress.conjugate,transpose_transpose] using e.trans eq
  let v' := n⁻¹ • v
  have axial : ∀ᶠ x in 𝓝 o,fderiv ℝ (placed k) x (basisVector 2)=v' := by
    filter_upwards [src,tend.eventually push] with x hx e
    rw [show fderiv ℝ (placed k) x (basisVector 2)=_ from SourcePose.chart_derivative hx _]
    rw [← axis,map_smul] at e; change _=n⁻¹ • v
    rw [← e,smul_smul,inv_mul_cancel₀ pn.ne',one_smul]
  have vv : dot v' v'≠0 := by
    intro eq
    have z : v'=0 := dotProduct_self_eq_zero.mp eq
    exact nv ((smul_eq_zero.mp z).resolve_left (inv_ne_zero pn.ne'))
  apply SourcePose.chart_affine_back (p := p) (mark := mark)
  exact aligned_nonprincipal_affine k (SourcePose.chart_incompressible inc) v' L B vv axial pair
    (fun h => nonprincipal (principal_transport axis h))

/-- The material trace pair of a physical translation tangent equals that of its fixed diagonal spectrum on a neighborhood. -/
theorem tangent_material_pair {d T U u v y} (a : TranslationChartAt d T U u v y) :
    let c:=a.frame.chart; let k:=tracePair (diagonal d)
    ∀ᶠ x in 𝓝 c.base.coords,tracePair (pullMetric (placed c) x)=![k 0,k 1] := by
  let c:=a.frame.chart; let f:=placed c; let o:=c.base.coords; let k:=tracePair (diagonal d)
  have cf : ContinuousAt f o := (c.smooth.contDiffAt (c.openSource.mem_nhds c.hasBase)).continuousAt
  filter_upwards [cf.tendsto.eventually a.frame.frame,c.openSource.mem_nhds c.hasBase] with x e hx
  have df : DifferentiableAt ℝ f x := (c.smooth.contDiffAt (c.openSource.mem_nhds hx)).differentiableAt (by simp)
  have eq : inverseCoord c (f x)=x := congrArg Material.coords (c.leftInv x hx)
  have read : tracePair (pullMetric f x)=tracePair (spatialB c (f x)) := by
    change tracePair ((chartJac f x).transpose*chartJac f x)=tracePair (gradient c.place (inverseCoord c (f x))*(gradient c.place (inverseCoord c (f x))).transpose)
    rw [eq,chartJac_eq df]; exact gram_pair_swap _
  rw [read]; change tracePair (spatialB a.frame.chart (f x))=_
  rw [e.2.2.1,BlockStress.pair_conj _ _ e.2.1]
  change k=![k 0,k 1]; funext i; fin_cases i <;> rfl

/-- The limiting physical translation tangent has a fixed principal material
direction throughout a neighborhood, including at its marked point. -/
theorem tangent_principal_germ {d T U u v y} (a : TranslationChartAt d T U u v y) (nu : u≠0) :
    ∀ᶠ x in 𝓝 a.frame.chart.base.coords,principalSource a.frame.chart x u := by
  classical
  let c := a.frame.chart; let f := placed c; let o := c.base.coords
  let k := tracePair (diagonal d)
  have nv : v≠0 := by
    intro e
    have p := a.inverse_translation (f o) (c.mapsTo o c.hasBase)
    exact nu (p.symm.trans ((congrArg (fderiv ℝ (inverseCoord c) (f o)) e).trans (map_zero _)))
  have pair := tangent_material_pair a
  have trans : ∀ᶠ x in 𝓝 o,fderiv ℝ f x u=v := Filter.mem_of_superset (c.openSource.mem_nhds c.hasBase) a.forward_translation
  filter_upwards [rebase_incompressible c a.frame.inc pair,eventually_eventually_nhds.mpr pair,
    eventually_eventually_nhds.mpr trans,c.openSource.mem_nhds c.hasBase] with x ri fp ax hx
  by_contra bad
  obtain ⟨M,b,_,N,op,base,_,aff⟩ := nonprincipal_translation_affine (c.rebase x hx) (ri hx) u v (k 0) (k 1) nu nv ax fp bad
  apply a.nonaffine_forward x hx (Cartesian.linear M) b
  filter_upwards [op.mem_nhds base] with q hq
  simpa only [Cartesian.linear_apply] using aff q hq

end
end Ericksen.OrbitPair
