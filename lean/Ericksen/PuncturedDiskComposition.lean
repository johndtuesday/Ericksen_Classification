import Ericksen.IsolatedDiskIndex

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology

/-- Reparametrizing a loop by a lifted angle with j turns multiplies
its winding by j, including zero and clockwise traversals. -/
theorem circle_index_resample {f : ℝ → ℂ} {k : ℤ} (h : hasCircleIndex f k)
    (B : ℝ → ℝ) (cB : Continuous B) (j : ℤ)
    (shift : ∀ t,B (t+2*Real.pi)=B t+2*Real.pi*j) :
    hasCircleIndex (f ∘ B) (j*k) := by
  obtain ⟨cf,pf,nz,C,cC,read,step⟩:=h
  let T:=2*Real.pi
  have residual : Function.Periodic (fun t=>C t-t*k) T:=by
    intro t;simp only [T,step];ring
  have adv (t : ℝ) : C (t+T*j)=C t+T*j*k:=by
    have eq:=residual.int_mul j t
    change C (t+j*T)-(t+j*T)*k=C t-t*k at eq
    rw [mul_comm (j:ℝ) T] at eq;linear_combination eq
  refine ⟨cf.comp cB,fun t=>?_,fun t=>nz _,C ∘ B,cC.comp cB,fun t=>read _,fun t=>?_⟩
  · simp only [Function.comp_apply,shift,mul_comm (2*Real.pi) (j:ℝ)]
    exact pf.int_mul j _
  · simp only [Function.comp_apply,shift,Int.cast_mul]
    change C (B t+T*j)=C (B t)+T*(j*k)
    rw [adv];ring

/-- Winding along any loop in a punctured disk is the winding of the
field on a small circle times the winding of the input loop about the
puncture. The input loop can self-intersect and turn in either direction. -/
theorem punctured_disk_loop_composition (F : ℂ → ℂ) (p : ℂ) (R : ℝ) (k : ℤ)
    (reg : ContinuousOn F (ball p R \ {p})) (nz : ∀ z∈ball p R,z≠p → F z≠0)
    (r : ℝ) (hr : 0<r) (small : r<R) (index : hasCircleIndex (fun t=>F (circleMap p r t)) k)
    (γ : ℝ → ℂ) (j : ℤ) (wind : hasCircleIndex (fun t=>γ t-p) j)
    (bound : ∀ t,‖γ t-p‖<R) : hasCircleIndex (F ∘ γ) (j*k) := by
  obtain ⟨cγ,per,nγ,B,cB,polar,shift⟩:=wind
  obtain ⟨D,cD,_,trace⟩:=extend_periodic_circle_trace _ cγ per 0 1 zero_lt_one
  let K:=sphere (0:ℂ) 1
  have rim (w : K) : ∃ t : ℝ,circleMap 0 1 t=w.val := by
    have mem : w.val∈range (circleMap 0 1):=by rw [range_circleMap,abs_one];exact w.property
    exact mem
  have samples (w : K) : D w.val≠0 ∧ ‖D w.val‖<R:=by
    obtain ⟨t,eq⟩:=rim w
    rw [←eq,trace];exact ⟨nγ t,bound t⟩
  let radius (q : unitInterval × K):=(1-q.1.val)*r+q.1.val*‖D q.2.val‖
  let P (q : unitInterval × K):=p+((radius q/‖D q.2.val‖:ℝ):ℂ)*D q.2.val
  have cd : Continuous (fun q : unitInterval × K=>D q.2.val):=cD.comp (continuous_subtype_val.comp continuous_snd)
  have time : Continuous (fun q : unitInterval × K=>q.1.val):=continuous_subtype_val.comp continuous_fst
  have cr : Continuous radius:=((continuous_const.sub time).mul continuous_const).add (time.mul cd.norm)
  have cp : Continuous P:=continuous_const.add ((Complex.continuous_ofReal.comp
    (cr.div cd.norm (fun q=>norm_ne_zero_iff.mpr (samples q.2).1))).mul cd)
  have pr (q : unitInterval × K) : 0<radius q ∧ radius q<R:=by
    have mag:=norm_pos_iff.mpr (samples q.2).1
    have frac:=q.1.property
    by_cases endZero : q.1.val=0
    · simpa [radius,endZero] using And.intro hr small
    · have pos := lt_of_le_of_ne frac.1 (Ne.symm endZero)
      constructor
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr frac.2) hr.le) (mul_pos pos mag)
      · dsimp [radius];nlinarith only [mul_nonneg (sub_nonneg.mpr frac.2) (sub_nonneg.mpr small.le),
          mul_pos pos (sub_pos.mpr (samples q.2).2)]
  have distance (q) : dist (P q) p=radius q:=by
    have n:=norm_ne_zero_iff.mpr (samples q.2).1
    simp [P,dist_eq_norm,norm_mul,abs_of_pos (div_pos (pr q).1 (norm_pos_iff.mpr (samples q.2).1)),n,(pr q).1.le]
  have live (q) : P q∈ball p R \ {p}:=⟨mem_ball.mpr ((distance q).trans_lt (pr q).2),
    dist_pos.mp ((distance q).symm ▸ (pr q).1)⟩
  have start (t) : P (0,windingMark t)=circleMap p r (B t) := by
    have d : radius (0,windingMark t)=r:=by simp [radius]
    change p+((radius (0,windingMark t)/‖D (circleMap 0 1 t)‖:ℝ):ℂ)*D (circleMap 0 1 t)=_
    rw [d,trace,circleMap]
    apply congrArg (p+·)
    have h : (‖γ t-p‖:ℂ)*Complex.exp ((B t:ℂ)*Complex.I)=γ t-p:=by
      simpa only [circleMap_zero] using polar t
    calc
      _ = ((r/‖γ t-p‖:ℝ):ℂ)*((‖γ t-p‖:ℂ)*Complex.exp ((B t:ℂ)*Complex.I)) := congrArg _ h.symm
      _ = _ := by rw [←mul_assoc,←Complex.ofReal_mul,div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (nγ t))]
  have finish (t) : P (1,windingMark t)=γ t := by
    simp [P,radius,windingMark,trace,norm_ne_zero_iff.mpr (nγ t)]
  have h:=circle_index_family (fun q=>F (P q)) (reg.comp_continuous cp live)
    (fun q=>nz _ (live q).1 (live q).2) 0 1 (j*k)
    (by simpa only [start,Function.comp_def] using circle_index_resample index B cB j shift)
  simpa only [finish,Function.comp_def] using h

end
end Ericksen.Plane.Dilation
