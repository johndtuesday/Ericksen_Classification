import Ericksen.CircleThreshold
import Mathlib.Algebra.Field.Periodic
import Mathlib.Analysis.Convex.Deriv

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Metric Local Phase Frame

private theorem not_pos_second_at_max {F : ℝ → ℝ} {a : ℝ} (reg : ContDiffAt ℝ 2 F a)
    (mx : IsLocalMax F a) : ¬0<deriv (deriv F) a := by
  have one : ContDiffAt ℝ 1 (deriv F) a:=by
    change ContDiffAt ℝ 1 (fun x => fderiv ℝ F x (1:ℝ)) a
    exact (reg.fderiv_right (by norm_num)).clm_apply contDiffAt_const
  have ct : ContinuousAt (deriv (deriv F)) a:=by
    change ContinuousAt (fun x => fderiv ℝ (deriv F) x (1:ℝ)) a
    exact ((one.fderiv_right (m:=0) (by norm_num)).clm_apply contDiffAt_const).continuousAt
  intro h
  have ev:=((ct.eventually (lt_mem_nhds h)).and (reg.eventually (by norm_num))).and mx
  obtain ⟨ε,pe,sub⟩:=Metric.mem_nhds_iff.mp ev
  have cv : StrictConvexOn ℝ (ball a ε) F:=strictConvexOn_of_deriv2_pos (convex_ball _ _)
    (fun x hx => (sub hx).1.2.continuousAt.continuousWithinAt) (fun x hx => (sub (interior_subset hx)).1.1)
  have l : a-ε/2∈ball a ε:=by rw [mem_ball,Real.dist_eq,abs_lt]; constructor <;> linarith
  have r : a+ε/2∈ball a ε:=by rw [mem_ball,Real.dist_eq,abs_lt]; constructor <;> linarith
  have strict:=cv.2 l r (by linarith) (by norm_num : (0:ℝ)<1/2) (by norm_num : (0:ℝ)<1/2) (by norm_num)
  simp only [smul_eq_mul,show (1/2:ℝ)*(a-ε/2)+(1/2)*(a+ε/2)=a by ring] at strict
  linarith [(sub l).2,(sub r).2]

/-- A periodic pair of scalar readings obeying the high-bracket stationary
test has reciprocal at most sqrt L on the high-bracket set. Continuity of the
reciprocal is required only there. The maximizer may be at the period seam. -/
theorem periodic_high_set_maximum (B R : ℝ → ℝ) (T L : ℝ) (pt : 0<T)
    (period : Function.Periodic (fun x => (B x,R x)) T) (cb : Continuous B)
    (reg : ∀ x,L≤B x → ContDiffAt ℝ 2 (fun u => R (x+u)) 0)
    (edge : ∀ x,B x=L → R x≤Real.sqrt L)
    (sign : ∀ x,L<B x → deriv (fun u => R (x+u)) 0=0 →
      0<deriv (deriv (fun u => R (x+u))) 0) :
    ∀ x,L≤B x → R x≤Real.sqrt L := by
  classical
  let K:=Icc 0 T ∩ {x | L≤B x}
  have comp : IsCompact K:=isCompact_Icc.inter_right (isClosed_le continuous_const cb)
  have point (x) : ∃ y∈Icc 0 T,B x=B y ∧ R x=R y:=by
    obtain ⟨y,hy,eq⟩:=period.exists_mem_Ico₀ pt x
    exact ⟨y,⟨hy.1,hy.2.le⟩,congrArg Prod.fst eq,congrArg Prod.snd eq⟩
  have cont : ContinuousOn R K:=by
    intro x hx
    have shifted:=(reg x hx.2).continuousAt
    have back : ContinuousAt (fun y : ℝ => y-x) x:=continuousAt_id.sub continuousAt_const
    have eq : (fun u => R (x+u)) ∘ (fun y => y-x)=R:=by funext y; simp
    have atzero : ContinuousAt (fun u => R (x+u)) ((fun y : ℝ => y-x) x):=by simpa using shifted
    have result : ContinuousAt ((fun u => R (x+u)) ∘ (fun y : ℝ => y-x)) x:=ContinuousAt.comp (f:=fun y : ℝ => y-x) atzero back
    rw [eq] at result
    exact result.continuousWithinAt
  intro x high
  apply le_of_not_gt
  intro fail
  obtain ⟨x₀,xin,bx,rx⟩:=point x
  have inK : x₀∈K:=⟨xin,show L≤B x₀ from bx ▸ high⟩
  obtain ⟨a,ha,maxi⟩:=comp.exists_isMaxOn ⟨x₀,inK⟩ cont
  have above : Real.sqrt L<R a:=lt_of_lt_of_le (rx ▸ fail) (isMaxOn_iff.mp maxi x₀ inK)
  have inside : L<B a:=lt_of_le_of_ne ha.2 (fun eq => ((not_le_of_gt above) (edge a eq.symm)))
  have near : ∀ᶠ u in 𝓝 (0:ℝ),L<B (a+u):=by
    have z : Tendsto (fun u : ℝ => a+u) (𝓝 0) (𝓝 a):=by simpa using ((continuous_const.add continuous_id : Continuous (fun u : ℝ => a+u)).continuousAt (x:=(0:ℝ))).tendsto
    exact (cb.continuousAt.tendsto.comp z).eventually (lt_mem_nhds inside)
  have lm : IsLocalMax (fun u => R (a+u)) 0:=by
    filter_upwards [near] with u hu
    obtain ⟨v,hv,eb,er⟩:=point (a+u)
    change R (a+u)≤R (a+0)
    rw [er,add_zero]
    exact isMaxOn_iff.mp maxi v ⟨hv,show L≤B v from eb ▸ hu.le⟩
  exact not_pos_second_at_max (reg a ha.2) lm (sign a inside lm.deriv_eq_zero)

end
end Ericksen.Plane
