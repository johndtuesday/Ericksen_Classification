import Ericksen.FixedMetric
namespace Ericksen.Frame
noncomputable section
open Set Filter Topology Matrix Local Phase Cartesian
def borderedMetric (a b c p k : ℝ) : Mat := !![a,b,p; b,c,0; p,0,k]

theorem bordered_invariants (a b c p k : ℝ) :
    let M := borderedMetric a b c p k
    tr M=a+c+k ∧ tr M.adjugate=a*c-b^2+k*(a+c)-p^2 ∧ M.det=k*(a*c-b^2)-c*p^2 := by
  simp [tr,borderedMetric,det_fin_three,adjugate_fin_three,Fin.sum_univ_three]
  constructor <;> ring

theorem bordered_fixed_fibre {a b c A B C p k : ℝ} (np : p≠0)
    (pair : tracePair (borderedMetric a b c p k)=tracePair (borderedMetric A B C p k))
    (det : (borderedMetric a b c p k).det=(borderedMetric A B C p k).det) :
    a=A ∧ c=C ∧ b^2=B^2 := by
  obtain ⟨x,y,z⟩ := bordered_invariants a b c p k
  obtain ⟨X,Y,Z⟩ := bordered_invariants A B C p k
  have t0 : tr (borderedMetric a b c p k)=tr (borderedMetric A B C p k) := congrFun pair 0
  have t1 : tr (borderedMetric a b c p k).adjugate=tr (borderedMetric A B C p k).adjugate := congrFun pair 1
  rw [x,X] at t0
  rw [y,Y] at t1
  rw [z,Z] at det
  have s : a+c=A+C := by linarith
  rw [s] at t1
  have m : a*c-b^2=A*C-B^2 := by linarith
  rw [m] at det
  have t : (c-C)*p^2=0 := by linarith
  have ec := sub_eq_zero.mp ((mul_eq_zero.mp t).resolve_right (pow_ne_zero _ np))
  subst C
  have ea : a=A := by linarith
  exact ⟨ea,rfl,by rw [ea] at m; linarith⟩

private theorem normalizeAxis (v : V) (nz : v≠0) :
    ∃ (l : ℝ) (e : V), 0<l ∧ v=l • e ∧ dotProduct e e=1 := by
  let l := Real.sqrt (dotProduct v v)
  have n : 0≤dotProduct v v := Finset.sum_nonneg (fun i _ => mul_self_nonneg (v i))
  have p : 0<l := Real.sqrt_pos.mpr (lt_of_le_of_ne n (Ne.symm (dotProduct_self_eq_zero.not.mpr nz)))
  refine ⟨l,l⁻¹ • v,p,by simp [smul_smul,p.ne'],?_⟩
  rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← Real.sq_sqrt n]
  change l⁻¹*(l⁻¹*l^2)=1
  field_simp [p.ne']
  ring

theorem fixed_nonprincipal_column {C : V → Mat} {x u h : V} {k : ℝ}
    (nu : u≠0) (nh : h≠0) (orth : dot h u=0) (cont : ContinuousAt C x)
    (data : ∀ᶠ y in 𝓝 x, (C y).transpose=C y ∧ (C y).mulVec u=h+k • u ∧
      tracePair (C y)=tracePair (C x) ∧ (C y).det=(C x).det) :
    C =ᶠ[𝓝 x] fun _ => C x := by
  obtain ⟨r,w,pr,uw,ww⟩ := normalizeAxis u nu
  obtain ⟨s,n,ps,hn,nn⟩ := normalizeAxis h nh
  let t := crossProduct n w
  change dotProduct h u=0 at orth
  rw [hn,uw,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul] at orth
  have nw : dotProduct n w=0 := (mul_eq_zero.mp ((mul_eq_zero.mp orth).resolve_left ps.ne')).resolve_left pr.ne'
  have wn := (dotProduct_comm w n).trans nw
  have nt : dotProduct n t=0 := dot_self_cross _ _
  have wt : dotProduct w t=0 := dot_cross_self _ _
  have tn := (dotProduct_comm t n).trans nt
  have tw := (dotProduct_comm t w).trans wt
  have tt : dotProduct t t=1 := by simp [t,cross_dot_cross,nn,ww,nw,wn]
  let Q : Mat := ![n,t,w]
  have qt : Q*Q.transpose=1 := by
    ext i j; change dotProduct (Q i) (Q j)=_
    fin_cases i <;> fin_cases j <;> simp [Q,nn,ww,tt,nw,wn,nt,tn,wt,tw,Matrix.one_apply]
  have tq : Q.transpose*Q=1 := mul_eq_one_comm.mp qt
  let D := fun y => Q*C y*Q.transpose
  let p := s/r
  have shape (y : V) (sym : (C y).transpose=C y) (col : (C y).mulVec u=h+k • u) :
      D y=borderedMetric (D y 0 0) (D y 0 1) (D y 1 1) p k := by
    have ds : (D y).transpose=D y := by simp [D,transpose_mul,sym,Matrix.mul_assoc]
    have cw : (C y).mulVec w=p • n+k • w := by
      rw [uw,hn,mulVec_smul] at col
      have eq := congrArg (fun v : V => r⁻¹ • v) col
      simpa [p,smul_add,smul_smul,pr.ne',div_eq_inv_mul,mul_left_comm,mul_comm,mul_assoc] using eq
    have last (i : Fin 3) : D y i 2 = p*dotProduct (Q i) n+k*dotProduct (Q i) w := by
      change ((Q*C y).mulVec w) i=_
      rw [← mulVec_mulVec,cw,mulVec_add,mulVec_smul,mulVec_smul]; rfl
    have a02 : D y 0 2=p := by simpa [Q,nn,nw] using last 0
    have a12 : D y 1 2=0 := by simpa [Q,tn,tw] using last 1
    have a22 : D y 2 2=k := by simpa [Q,wn,ww] using last 2
    have symm (i j) : D y j i=D y i j := congrFun (congrFun ds i) j
    ext i j; fin_cases i <;> fin_cases j
    all_goals first | rfl | exact a02 | exact a12 | exact a22 | exact symm _ _ | exact (symm _ _).trans a02 | exact (symm _ _).trans a12
  have here := data.self_of_nhds
  have base := shape x here.1 here.2.1
  have dc : ContinuousAt D x := (continuousAt_const.mul cont).mul continuousAt_const
  have bc : ContinuousAt (fun y => D y 0 1) x :=
    (continuous_apply 1).continuousAt.comp ((continuous_apply 0).continuousAt.comp dc)
  have sign : ∀ᶠ y in 𝓝 x, D x 0 1≠0 → D y 0 1+D x 0 1≠0 := by
    by_cases b : D x 0 1=0
    · exact Filter.Eventually.of_forall fun _ h => (h b).elim
    · exact ((bc.add continuousAt_const).eventually_ne (show D x 0 1+D x 0 1≠0 by intro e; apply b; linarith)).mono fun _ e _ => e
  filter_upwards [data,sign] with y hy sg
  have sy := shape y hy.1 hy.2.1
  have pair : tracePair (D y)=tracePair (D x) := (BlockStress.pair_conj _ _ tq).trans (hy.2.2.1.trans (BlockStress.pair_conj _ _ tq).symm)
  have det : (D y).det=(D x).det := by simp only [D,det_mul,hy.2.2.2]
  rw [sy,base] at pair det
  obtain ⟨ea,ec,eb⟩ := bordered_fixed_fibre (div_ne_zero ps.ne' pr.ne') pair det
  have b : D y 0 1=D x 0 1 := by
    by_cases z : D x 0 1=0
    · rw [z] at eb ⊢; nlinarith
    · apply sub_eq_zero.mp
      exact (mul_eq_zero.mp (show (D y 0 1-D x 0 1)*(D y 0 1+D x 0 1)=0 by nlinarith)).resolve_right (sg z)
  have de : D y=D x := sy.trans (by rw [ea,ec,b]; exact base.symm)
  have back (z : V) : Q.transpose*D z*Q=C z := by
    simp only [D,Matrix.mul_assoc,tq,mul_one]
    rw [← Matrix.mul_assoc,tq,one_mul]
  exact (back y).symm.trans ((congrArg (fun A : Mat => Q.transpose*A*Q) de).trans (back x))
end
end Ericksen.Frame
