import Ericksen.TangentPlaneBlock
import Ericksen.PlaneMetricJets

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Matrix Local Phase Frame Cartesian OrbitPair
open scoped ContDiff

/-- Material metric with the two constant transverse eigenvalues, the measured angle and the constant axial eigenvalue. -/
def angleMetric (l m k : ℝ) (θ : V → ℝ) (x : V) :=
  blockMatrix (m+(l-m)*(Real.cos (θ x))^2) ((l-m)*Real.sin (θ x)*Real.cos (θ x))
    (m+(l-m)*(Real.sin (θ x))^2) k

/-- Cartesian components of the gradient of the scaled transverse pressure. -/
def angleForce (θ : V → ℝ) (x : V) : V :=
  let c:=Real.cos (θ x); let s:=Real.sin (θ x)
  let X:=partialD 0 θ x; let Y:=partialD 1 θ x
  ![-2*s*c*X+(c^2-s^2)*Y,(c^2-s^2)*X+2*s*c*Y,0]

/-- A smooth measured transverse eigenangle and scaled physical pressure in the aligned source Cartesian coordinates. -/
structure PrincipalAngle (c : Chart) where
  pose : SourcePose
  origin : V
  mark : pose.act origin=c.base.coords
  θ : V → ℝ
  p : V → ℝ
  l : ℝ
  m : ℝ
  k : ℝ
  pl : 0<l
  pm : 0<m
  pk : 0<k
  gap : l≠m
  volume : l*m*k=1
  data : ∀ᶠ x in 𝓝 origin,ContDiffAt ℝ ∞ θ x ∧ partialD 2 θ x=0 ∧
    pullMetric (placed c ∘ pose.act) x=angleMetric l m k θ x ∧
    HasFDerivAt p (axisForm (angleForce θ x)) x

private theorem force_reading {θ : V → ℝ} {x : V} (d : DifferentiableAt ℝ θ x) (l m k : ℝ) :
    divergence (angleMetric l m k θ) x=(l-m) • angleForce θ x := by
  have cs:=d.hasFDerivAt.cos; have sn:=d.hasFDerivAt.sin
  have da:=((((cs.mul cs).const_mul (l-m)).const_add m).fderiv)
  have db:=(((sn.const_mul (l-m)).mul cs).fderiv)
  have dd:=((((sn.mul sn).const_mul (l-m)).const_add m).fderiv)
  funext i; fin_cases i <;> simp [angleMetric,blockMatrix,divergence,Fin.sum_univ_three,angleForce,partialD,pow_two,
    da,db,dd,smul_eq_mul] <;> ring

private theorem pressure_germ {c : Chart} (h : TransverseBlock c) {θ : V → ℝ} {l m : ℝ} (ne : l≠m)
    (measure : ∀ᶠ x in 𝓝 h.origin,ContDiffAt ℝ ∞ θ x ∧
      blockMatrix (h.A x) (h.B x) (h.D x) h.k=angleMetric l m h.k θ x) :
    ∀ᶠ x in 𝓝 h.origin,HasFDerivAt (fun y => (l-m)⁻¹*h.pressure y) (axisForm (angleForce θ x)) x := by
  filter_upwards [h.balances,eventually_eventually_nhds.mpr measure] with x bal germ
  have div : divergence (fun y => blockMatrix (h.A y) (h.B y) (h.D y) h.k) x=divergence (angleMetric l m h.k θ) x := by
    funext i; unfold divergence; apply Finset.sum_congr rfl; intro j _
    have e : (fun y => blockMatrix (h.A y) (h.B y) (h.D y) h.k i j) =ᶠ[𝓝 x] fun y => angleMetric l m h.k θ y i j :=
      germ.mono fun y a => congrFun (congrFun a.2 i) j
    exact DFunLike.congr_fun (e.fderiv_eq (𝕜:=ℝ)) _
  rw [force_reading (germ.self_of_nhds.1.differentiableAt (by simp))] at div
  apply (bal.1.hasFDerivAt.const_mul (l-m)⁻¹).congr_fderiv
  apply ContinuousLinearMap.ext; intro w
  conv_lhs => rw [← Cartesian.basis_sum w]
  simp only [map_sum,map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul,←bal.2,div,Pi.smul_apply]
  rw [axisForm_apply]
  unfold dot; apply Finset.sum_congr rfl; intro i _
  field_simp [sub_ne_zero.mpr ne]; ring

/-- The physical simple block supplies a smooth eigenangle, including where its off-diagonal vanishes. Its divergence supplies the exact scaled pressure gradient. -/
theorem angle_of_transverse_block_pose {c : Chart} (h : TransverseBlock c) :
    ∃ h' : PrincipalAngle c,h'.pose=h.pose := by
  classical
  let a:=fun x => h.A x-h.D x; let b:=fun x => 2*h.B x; let o:=h.origin
  have prep : ∀ᶠ x in 𝓝 o,ContDiffAt ℝ ∞ a x ∧ ContDiffAt ℝ ∞ b x := h.measured.mono fun x s => And.intro (s.2.2.2.2.2.2.1.sub s.2.2.2.2.2.2.2.2.1) (contDiffAt_const.mul s.2.2.2.2.2.2.2.1)
  have nz : a o≠0 ∨ b o≠0 := by
    by_contra! z; have gap:=h.measured.self_of_nhds.2.2.2.1; change (a o)^2+4*(h.B o)^2=h.gapSq at gap
    have bz : h.B o=0 := by have eq : 2*h.B o=0:=z.2; linarith
    rw [z.1,bz] at gap; nlinarith [h.positive_gap]
  obtain ⟨φ,τ,nt,polar⟩:=local_polar_of_order (n:=∞) a b o prep nz
  let t:=τ o; let l:=(h.trace+t)/2; let m:=(h.trace-t)/2; let θ:=fun x => φ x/2
  have diff : l-m=t := by dsimp [l,m]; ring
  have sum : l+m=h.trace := by dsimp [l,m]; ring
  have ne : l≠m := sub_ne_zero.mp (diff ▸ nt)
  have squares : ∀ᶠ x in 𝓝 o,(τ x)^2=h.gapSq := by
    filter_upwards [polar,h.measured] with x p s
    have g:=s.2.2.2.1
    change (a x)^2+4*(h.B x)^2=_ at g
    have e : (b x)^2=4*(h.B x)^2 := by dsimp [b]; ring
    rw [←e,p.2.2.1,p.2.2.2] at g
    nlinarith only [g,congrArg (fun r : ℝ => τ x^2*r) (Real.sin_sq_add_cos_sq (φ x))]
  have t0:=squares.self_of_nhds
  have nn : t+t≠0 := by intro z; apply nt; change t=0; linarith
  have sign := (polar.self_of_nhds.2.1.continuousAt.add continuousAt_const).eventually_ne nn
  have same : ∀ᶠ x in 𝓝 o,τ x=t := by
    filter_upwards [squares,sign] with x e h
    apply sub_eq_zero.mp; apply (mul_eq_zero.mp (show (τ x-t)*(τ x+t)=0 by nlinarith only [e,t0])).resolve_right h
  have shape : ∀ᶠ x in 𝓝 o,ContDiffAt ℝ ∞ θ x ∧ a x=t*Real.cos (2*θ x) ∧ b x=t*Real.sin (2*θ x) ∧
      blockMatrix (h.A x) (h.B x) (h.D x) h.k=angleMetric l m h.k θ x := by
    filter_upwards [polar,same,h.measured] with x p e s
    have two : 2*θ x=φ x := by dsimp [θ]; ring
    have ax : a x=t*Real.cos (2*θ x) := by rw [two,←e]; exact p.2.2.1
    have by' : b x=t*Real.sin (2*θ x) := by rw [two,←e]; exact p.2.2.2
    refine ⟨p.1.div_const _,ax,by',?_⟩
    dsimp only [a] at ax; dsimp only [b] at by'
    rw [Real.cos_two_mul] at ax; rw [Real.sin_two_mul] at by'
    have uk:=congrArg (fun r : ℝ => t*r) (Real.sin_sq_add_cos_sq (θ x))
    have aa : h.A x=m+t*Real.cos (θ x)^2 := by linear_combination (s.2.1+ax-sum+diff)/2
    have bb : h.B x=t*Real.sin (θ x)*Real.cos (θ x) := by linear_combination by'/2
    have dd : h.D x=m+t*Real.sin (θ x)^2 := by linear_combination (s.2.1-ax-sum+diff)/2-uk
    unfold angleMetric; rw [diff,aa,bb,dd]
  have det : l*m*h.k=1 := by
    have s:=h.measured.self_of_nhds; have e:=shape.self_of_nhds
    have h₁ : h.A o+h.D o=h.trace := s.2.1
    have h₂ := s.2.2.1
    have h₃ := s.2.2.2.1
    change t^2=_ at t0
    dsimp only [l,m]
    linear_combination h₂ + h.k/4*((h.trace+h.A o+h.D o)*(-h₁)+h₃-t0)
  have pos : 0<l ∧ 0<m := by
    have p : 0<l*m := by rw [show l*m=1/h.k from (eq_div_iff h.positive_k.ne').mpr det]; exact one_div_pos.mpr h.positive_k
    have ps : 0<l+m := by have s:=h.measured.self_of_nhds; linarith [s.2.1,s.2.2.2.2.1,s.2.2.2.2.2.1]
    rcases mul_pos_iff.mp p with good|bad; exact good; linarith [bad.1,bad.2]
  have pressure:=pressure_germ h ne (shape.mono fun _ s => ⟨s.1,s.2.2.2⟩)
  refine ⟨⟨h.pose,o,h.mark,θ,fun x => (l-m)⁻¹*h.pressure x,l,m,h.k,pos.1,pos.2,h.positive_k,ne,det,?_⟩,rfl⟩
  filter_upwards [eventually_eventually_nhds.mpr shape,h.measured,pressure] with x germ s p
  refine ⟨germ.self_of_nhds.1,?_,s.1.trans germ.self_of_nhds.2.2.2,p⟩
  have dt:=germ.self_of_nhds.1.differentiableAt (by simp)
  have ac : a =ᶠ[𝓝 x] fun z => t*Real.cos (2*θ z) := germ.mono fun z g => g.2.1
  have bc : b =ᶠ[𝓝 x] fun z => t*Real.sin (2*θ z) := germ.mono fun z g => g.2.2.1
  have ca:=DFunLike.congr_fun (ac.fderiv_eq (𝕜:=ℝ)) (basisVector 2)
  have cb:=DFunLike.congr_fun (bc.fderiv_eq (𝕜:=ℝ)) (basisVector 2)
  have ha:=s.2.2.2.2.2.2.1.differentiableAt (by simp); have hb:=s.2.2.2.2.2.2.2.1.differentiableAt (by simp)
  have hd:=s.2.2.2.2.2.2.2.2.1.differentiableAt (by simp)
  have der:=(dt.hasFDerivAt.const_mul 2)
  simp only [a,b,fderiv_sub ha hd,fderiv_const_mul hb,(der.cos.const_mul t).fderiv,(der.sin.const_mul t).fderiv,
    ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,smul_eq_mul] at ca cb
  have vv:=s.2.2.2.2.2.2.2.2.2
  change partialD 2 h.A x-partialD 2 h.D x=t*(-Real.sin (2*θ x)*(2*partialD 2 θ x)) at ca
  change 2*partialD 2 h.B x=t*(Real.cos (2*θ x)*(2*partialD 2 θ x)) at cb
  rw [vv.1,vv.2.2] at ca; rw [vv.2.1] at cb
  by_contra z
  have sin0 : Real.sin (2*θ x)=0 := by rcases mul_eq_zero.mp (show t*(Real.sin (2*θ x)*(2*partialD 2 θ x))=0 by linarith) with h|h; exact (nt h).elim; rcases mul_eq_zero.mp h with h|h; exact h; exact (z (by linarith)).elim
  have cos0 : Real.cos (2*θ x)=0 := by rcases mul_eq_zero.mp (show t*(Real.cos (2*θ x)*(2*partialD 2 θ x))=0 by linarith) with h|h; exact (nt h).elim; rcases mul_eq_zero.mp h with h|h; exact h; exact (z (by linarith)).elim
  have unit:=Real.sin_sq_add_cos_sq (2*θ x); rw [sin0,cos0] at unit; norm_num at unit


theorem angle_of_transverse_block {c : Chart} (h : TransverseBlock c) : Nonempty (PrincipalAngle c) := by
  obtain ⟨a,_⟩:=angle_of_transverse_block_pose h
  exact ⟨a⟩

end
end Ericksen.Plane
