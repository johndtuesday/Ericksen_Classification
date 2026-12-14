import Ericksen.CylindricalBandContinuation

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame
open scoped ContDiff
noncomputable section

/-- The Cartesian pasting step in B.17 for every positive material radius,
including a material mark opposite to the original seed angle. The poses
and all six parameters are fixed throughout the continuation. -/
theorem cylinder_regular_mark {c : Chart} (g h : Motion) {A C k δ a b:ℝ}
    (vol : A*(k*b-δ*a)=1) {U : Set V} (cv : Convex ℝ U) (op : IsOpen U)
    {v w : V} (sv : F3.source v∈U) (pv : 0<v 0) (sw : w∈U) (off : 0<transverseSquare w)
    (mark : g.act w=c.base.coords) (an : ∀ x∈U,AnalyticAt ℝ (placed c) (g.act x))
    (regular : ∀ t:V,F3.source t∈U → 0<t 0 → 0<A*(t 0)^2+C)
    (seed : let f:=Family.cylinderCylinder A C k δ a b vol
      ∀ᶠ t in 𝓝 v,placed c (g.act (f.source t))=h.act (f.current t)) :
    listedFamily c (.cylinderCylinder A C k δ a b vol) := by
  let f:=Family.cylinderCylinder A C k δ a b vol
  let t:=halfspaceReading (v 1) w
  have wt : F3.source t=w:=(halfspace_reading_inverse _).1 w
  have pt : 0<t 0:=by
    have e:=cylindrical_source_square t;rw [wt] at e
    have p : 0≤t 0:=norm_nonneg _
    nlinarith
  have band : |t 1-v 1|≤Real.pi:=by
    change |v 1+(axisComplex (transverseFrame (v 1) w)).arg-v 1|≤_
    rw [add_sub_cancel_left];exact abs_le.mpr ⟨(Complex.neg_pi_lt_arg _).le,Complex.arg_le_pi _⟩
  have near:=Filter.Eventually.and ((F3.source_smooth v).continuousAt.eventually (op.mem_nhds sv))
    (Filter.Eventually.and ((continuous_apply 0).continuousAt (lt_mem_nhds pv)) (eventually_eventually_nhds.mpr seed))
  obtain ⟨u,m,⟨su,pu,eq⟩,bu,bt⟩:=seed_and_mark_halfspace near (t 1) band
  have move:=cylinder_halfspace_continuation g h vol cv regular an su pu bu eq
  have inside : ∀ᶠ q in 𝓝 t,F3.source q∈U:=(F3.source_smooth t).continuousAt.eventually (wt.symm ▸ op.mem_nhds sw)
  have positive : ∀ᶠ q in 𝓝 t,0<q 0:=(continuous_apply 0).continuousAt (lt_mem_nhds pt)
  have angle : ∀ᶠ q in 𝓝 t,|q 1-m|<Real.pi/2:=((continuous_apply 1).sub continuous_const).abs.continuousAt (gt_mem_nhds bt)
  have sm:=cylinder_smooth t
  have sg : ContDiff ℝ 2 g.act:=by simpa only [Motion.act,←Cartesian.linear_apply] using (Cartesian.linear g.Q).contDiff.add (contDiff_const (c:=g.offset))
  have ng : g.Q.det≠0:=by have e:=congrArg Matrix.det g.orthogonal;rw [det_mul,det_transpose,det_one] at e;intro zero;simp [zero] at e
  refine listed_of_parameter_germ c f g h t (by change g.act (F3.source t)=_;rw [wt,mark]) (sg.contDiffAt.comp t sm) ?_ ?_ ?_
  · change (jac (g.act ∘ F3.source) t).det≠0
    rw [jac_comp _ _ _ (g.act_deriv _).differentiableAt (sm.differentiableAt (by decide)),g.jac_act,det_mul,F3.source_jac,det_mul,F3.rotation_det]
    apply mul_ne_zero ng;simpa [F3.scaleColumns,det_fin_three] using pt.ne'
  · filter_upwards [inside,positive] with q h hp;exact ⟨hp,regular q h hp⟩
  · filter_upwards [inside,positive,angle] with q h hp ba;exact move q h hp ba
end
end Ericksen.Variable
