import Ericksen.FixedLevelRestrictions
import Ericksen.MeasuredCylinderAxis
namespace Ericksen.Variable
open Set Filter Topology Metric Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame Ericksen.Repeated
noncomputable section

/-- Tangential partials of a differentiable function which is constant on
one nearby level vanish, even when its transverse derivative is nonzero. -/
theorem constant_slice_partials {F : V → ℝ} {z : V} {c : ℝ} (df : DifferentiableAt ℝ F z)
    (flat : ∀ᶠ y in 𝓝 z,y 2=z 2 → F y=c) : pd 0 F z=0 ∧ pd 1 F z=0 := by
  have pt : (![z 0,z 1,z 2] : V)=z:=by ext i;fin_cases i <;> rfl
  have ds:=fixed_level_partials (s:=z 0) (t:=z 1) (u:=z 2) (pt.symm ▸ df)
  obtain ⟨r,pr,sub⟩:=Metric.mem_nhds_iff.mp flat
  have line (s t : ℝ) (hs : s∈ball (z 0) r) (ht : t∈ball (z 1) r) : F ![s,t,z 2]=c := by
    apply sub (a:=(![s,t,z 2] : V)) _ rfl;apply (dist_pi_lt_iff pr).mpr;intro i;fin_cases i
    exact hs
    exact ht
    simpa using pr
  constructor
  · simpa only [pt] using ds.1.unique ((hasDerivAt_const _ c).congr_of_eventuallyEq (by
      filter_upwards [ball_mem_nhds (z 0) pr] with s hs;exact line s _ hs (mem_ball_self pr)))
  · simpa only [pt] using ds.2.unique ((hasDerivAt_const _ c).congr_of_eventuallyEq (by
      filter_upwards [ball_mem_nhds (z 1) pr] with t ht;exact line _ t (mem_ball_self pr) ht))

/-- Constant measured first and second forms on a single level give the
full Cartesian Gauss and Weingarten derivative vectors on that level. -/
theorem constant_level_frame_jets {X N : V → V} {z : V} {G p b h : ℝ} (pg : 0<G)
    (sx : ContDiffAt ℝ 2 X z) (dn : DifferentiableAt ℝ N z)
    (forms : scaledLeafForms X N (fun _=>G) (fun _=>p) (fun _=>b) (fun _=>h) 1 1 z) :
    let S:=pd 0 X;let T:=pd 1 X
    pd 0 S z=p • N z ∧ pd 1 S z=(G*b) • N z ∧ pd 0 T z=(G*b) • N z ∧ pd 1 T z=(G^2*h) • N z ∧
      pd 0 N z=(-p) • S z-(b/G) • T z ∧ pd 1 N z=(-G*b) • S z-h • T z := by
  intro S T
  have data : ∀ᶠ y in 𝓝 z,y 2=z 2 → dot (S y) (S y)=1 ∧ dot (S y) (T y)=0 ∧ dot (T y) (T y)=G^2 ∧
      dot (S y) (N y)=0 ∧ dot (T y) (N y)=0 ∧ dot (N y) (N y)=1 ∧
      dot (pd 0 S y) (N y)=p ∧ dot (pd 0 T y) (N y)=G*b ∧ dot (pd 1 T y) (N y)=G^2*h := by
    filter_upwards [forms] with y f;intro eq;simpa only [S,T,one_mul,one_pow] using f eq
  obtain ⟨ss,st,tt,sn,tn,nn,an,bn,cn⟩:=data.self_of_nhds rfl
  have sw (a v : V) : dot a v=dot v a:=by simp only [dot,mul_comm]
  have ds (i : Fin 3) :=(normal_pd_regular (k:=1) sx i).differentiableAt (by decide)
  have key {F H : V → V} (df : DifferentiableAt ℝ F z) (dh : DifferentiableAt ℝ H z) {c : ℝ}
      (eq : ∀ᶠ y in 𝓝 z,y 2=z 2 → dot (F y) (H y)=c) :
      (dot (pd 0 F z) (H z)+dot (F z) (pd 0 H z)=0) ∧
      (dot (pd 1 F z) (H z)+dot (F z) (pd 1 H z)=0) := by
    have d : DifferentiableAt ℝ (fun y=>dot (F y) (H y)) z :=
      ((lower.differentiableAt.comp z df).clm_apply dh)
    simpa only [normal_pd_dot df dh] using constant_slice_partials d eq
  have jss:=key (F:=S) (H:=S) (ds 0) (ds 0) (data.mono fun _ k e=>(k e).1)
  have jtt:=key (F:=T) (H:=T) (ds 1) (ds 1) (data.mono fun _ k e=>(k e).2.2.1)
  have jst:=key (F:=S) (H:=T) (ds 0) (ds 1) (data.mono fun _ k e=>(k e).2.1)
  have jsn:=key (F:=S) (H:=N) (ds 0) dn (data.mono fun _ k e=>(k e).2.2.2.1)
  have jtn:=key (F:=T) (H:=N) (ds 1) dn (data.mono fun _ k e=>(k e).2.2.2.2.1)
  have jnn:=key dn dn (data.mono fun _ k e=>(k e).2.2.2.2.2.1)
  have mixed : pd 1 S z=pd 0 T z:=normal_pd_commute sx 1 0
  rw [mixed] at jss jsn jst
  rw [sw (S z) (pd 0 S z),sw (S z) (pd 0 T z)] at jss
  rw [sw (T z) (pd 0 T z),sw (T z) (pd 1 T z)] at jtt
  rw [sw (S z) (pd 0 T z),sw (S z) (pd 1 T z)] at jst
  rw [sw (N z) (pd 0 N z),sw (N z) (pd 1 N z)] at jnn
  rw [sw (S z) (pd 0 N z),sw (S z) (pd 1 N z),an,bn] at jsn
  rw [sw (T z) (pd 0 N z),sw (T z) (pd 1 N z),bn,cn] at jtn
  have frame : gram ![S z,T z,N z] (![1,G^2,1] : V) := by
    intro i j;fin_cases i <;> fin_cases j <;>
      first | exact ss | exact st | exact tt | exact sn | exact tn | exact nn |
        exact (sw _ _).trans st | exact (sw _ _).trans sn | exact (sw _ _).trans tn
  have de (w : V) : w=dot w (S z) • S z+(dot w (T z)/G^2) • T z+dot w (N z) • N z := by
    have e:=ruler_expansion _ _ frame (fun i=>by fin_cases i <;> simp [pg.ne']) w
    rw [Fin.sum_univ_three] at e
    change (dot w (S z)/1) • S z+(dot w (T z)/G^2) • T z+(dot w (N z)/1) • N z=w at e
    simpa only [div_one] using e.symm
  have aS : dot (pd 0 S z) (S z)=0:=by linarith [jss.1]
  have bS : dot (pd 0 T z) (S z)=0:=by linarith [jss.2]
  have bT : dot (pd 0 T z) (T z)=0:=by linarith [jtt.1]
  have cT : dot (pd 1 T z) (T z)=0:=by linarith [jtt.2]
  have aT : dot (pd 0 S z) (T z)=0:=by linarith [jst.1]
  have cS : dot (pd 1 T z) (S z)=0:=by linarith [jst.2]
  have nx:=de (pd 0 N z);have ny:=de (pd 1 N z)
  rw [show dot (pd 0 N z) (N z)=0 by linarith [jnn.1],show dot (pd 0 N z) (S z)= -p by linarith [jsn.1],
    show dot (pd 0 N z) (T z)= -(G*b) by linarith [jtn.1]] at nx
  rw [show dot (pd 1 N z) (N z)=0 by linarith [jnn.2],show dot (pd 1 N z) (S z)= -(G*b) by linarith [jsn.2],
    show dot (pd 1 N z) (T z)= -(G^2*h) by linarith [jtn.2]] at ny
  have n1 : -(G*b)/G^2= -(b/G):=by field_simp [pg.ne'];ring
  have n2 : -(G^2*h)/G^2= -h:=by field_simp [pg.ne'];ring
  have B : pd 0 T z=(G*b) • N z:=by simpa [bS,bT,bn] using de (pd 0 T z)
  exact ⟨by simpa [aS,aT,an] using de (pd 0 S z),mixed.trans B,B,by simpa [cS,cT,cn] using de (pd 1 T z),
    by simpa [n1,sub_eq_add_neg] using nx,by simpa [n2,sub_eq_add_neg] using ny⟩
end
end Ericksen.Variable
