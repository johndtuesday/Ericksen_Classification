import Ericksen.WholeSphereWork
namespace Ericksen.OneTwist
open Set MeasureTheory
noncomputable section

/-- Integral of the divergence over a square of side R. A uniform component
bound M on the current bounds the absolute flux by its perimeter times M. -/
theorem square_divergence_bound (f g : ℝ × ℝ → ℝ) (cf : ContDiff ℝ 1 f) (cg : ContDiff ℝ 1 g)
    {M R : ℝ} (hr : 0≤R) (bd : ∀ p,|f p|≤M ∧ |g p|≤M) :
    |∫ p in Icc ((0,0) : ℝ × ℝ) (R,R),fderiv ℝ f p (1,0)+fderiv ℝ g p (0,1)|≤4*M*R := by
  let D:=fun p=>fderiv ℝ f p (1,0)+fderiv ℝ g p (0,1)
  have ct : Continuous D:=((cf.continuous_fderiv le_rfl).clm_apply continuous_const).add
    ((cg.continuous_fderiv le_rfl).clm_apply continuous_const)
  have h:=integral_divergence_prod_Icc_of_hasFDerivWithinAt_off_countable_of_le f g _ _
    (0,0) (R,R) ⟨hr,hr⟩ ∅ countable_empty cf.continuous.continuousOn cg.continuous.continuousOn
    (fun p _=>(cf.differentiable le_rfl p).hasFDerivAt) (fun p _=>(cg.differentiable le_rfl p).hasFDerivAt)
    (ct.continuousOn.integrableOn_compact isCompact_Icc)
  rw [h]
  let a:=∫ t in (0:ℝ)..R,g (t,R)
  let b:=∫ t in (0:ℝ)..R,g (t,0)
  let c:=∫ t in (0:ℝ)..R,f (R,t)
  let d:=∫ t in (0:ℝ)..R,f (0,t)
  have edge (u : ℝ → ℝ) (h : ∀ t,|u t|≤M) : |∫ t in (0:ℝ)..R,u t|≤M*R:=by
    simpa [Real.norm_eq_abs,abs_of_nonneg hr,mul_comm] using
      (intervalIntegral.norm_integral_le_of_norm_le_const (a:=(0:ℝ)) (b:=R) (f:=u) (fun t _=>h t))
  have ha : |a|≤M*R:=edge _ (fun t=>(bd (t,R)).2)
  have hb : |b|≤M*R:=edge _ (fun t=>(bd (t,0)).2)
  have hc : |c|≤M*R:=edge _ (fun t=>(bd (R,t)).1)
  have hd : |d|≤M*R:=edge _ (fun t=>(bd (0,t)).1)
  change |a-b+c-d|≤_
  linarith only [abs_sub (a-b+c) d,abs_add_le (a-b) c,abs_sub a b,ha,hb,hc,hd]

/-- A bounded C¹ current on the whole parameter plane cannot have divergence
of one sign separated from zero in absolute value. -/
theorem plane_divergence_obstruction (f g : ℝ × ℝ → ℝ) (cf : ContDiff ℝ 1 f) (cg : ContDiff ℝ 1 g)
    {M c : ℝ} (hc : 0<c) (bd : ∀ p,|f p|≤M ∧ |g p|≤M)
    (gap : ∀ p,c≤|fderiv ℝ f p (1,0)+fderiv ℝ g p (0,1)|) : False := by
  let D:=fun p=>fderiv ℝ f p (1,0)+fderiv ℝ g p (0,1)
  have ct : Continuous D:=((cf.continuous_fderiv le_rfl).clm_apply continuous_const).add
    ((cg.continuous_fderiv le_rfl).clm_apply continuous_const)
  have nz (p) : D p≠0:=abs_pos.mp (hc.trans_le (gap p))
  have sign : (∀ p,0≤D p) ∨ (∀ p,D p≤0):=by
    rcases le_total 0 (D 0) with pos|neg
    · left;intro p;by_contra! h
      obtain ⟨q,hq⟩:=intermediate_value_univ p 0 ct (show (0:ℝ)∈Icc (D p) (D 0) from ⟨h.le,pos⟩)
      exact nz q hq
    · right;intro p;by_contra! h
      obtain ⟨q,hq⟩:=intermediate_value_univ 0 p ct (show (0:ℝ)∈Icc (D 0) (D p) from ⟨neg,h.le⟩)
      exact nz q hq
  have hm:=(abs_nonneg (f 0)).trans (bd 0).1
  let R:=4*M/c+1
  have hr : 0<R:=by dsimp [R];positivity
  let Q:=Icc ((0,0):ℝ × ℝ) (R,R)
  have vol : volume.real Q=R*R:=by
    rw [show Q=Icc ((0,0):ℝ × ℝ) (R,R) from rfl,Icc_prod_eq,Measure.volume_eq_prod ℝ ℝ,measureReal_prod_prod]
    simp [Real.volume_real_Icc_of_le hr.le]
  have comp (v : ℝ × ℝ → ℝ) (cv : Continuous v) (lo : ∀ p,c≤v p) : R*R*c≤∫ p in Q,v p:=by
    have hd : IntegrableOn (fun _ : ℝ × ℝ=>c) Q:=continuous_const.continuousOn.integrableOn_compact isCompact_Icc
    have cmp:=setIntegral_mono_on hd (cv.continuousOn.integrableOn_compact isCompact_Icc) measurableSet_Icc (fun p _=>lo p)
    simpa [setIntegral_const,smul_eq_mul,vol] using cmp
  have low : R*R*c≤|∫ p in Q,D p|:=by
    rcases sign with pos|neg
    · exact (comp D ct (fun p=>by simpa only [abs_of_nonneg (pos p)] using (show c≤|D p| from gap p))).trans (le_abs_self _)
    · have k:=comp (fun p=> -D p) ct.neg (fun p=>by simpa only [abs_of_nonpos (neg p)] using (show c≤|D p| from gap p))
      rw [integral_neg] at k;exact k.trans (neg_le_abs _)
  have high:=square_divergence_bound f g cf cg hr.le bd
  have eq : R*c=4*M+c:=by dsimp [R];field_simp
  have h:=low.trans high
  rw [show R*R*c=R*(R*c) by ring,eq] at h
  nlinarith only [h,mul_pos hr hc]
end
end Ericksen.OneTwist
