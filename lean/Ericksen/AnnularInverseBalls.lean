import Ericksen.AnnularInverseFields
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Frame Ericksen.Phase Ericksen.Plane Ericksen.Plane.CylinderModes Ericksen.Plane.Dilation Ericksen.Phase.KillingFlow
open scoped ContDiff
noncomputable section
open Metric
open scoped unitInterval

/-- A nonsingular analytic development missing q is a local homeomorphism
both in ambient coordinates and with the punctured target topology. -/
theorem development_local_homeomorph {G : V → V} (an : ∀ z,AnalyticAt ℝ G z)
    (rank : ∀ z,Function.Bijective (fderiv ℝ G z)) (q : V) (away : ∀ z,G z≠q) :
    IsLocalHomeomorph G ∧ IsLocalHomeomorph (centeredDevelopment G q away) := by
  have loc : IsLocalHomeomorph G:=by
    intro z
    let e:=(LinearEquiv.ofBijective (fderiv ℝ G z).toLinearMap (rank z)).toContinuousLinearEquiv
    have h : HasStrictFDerivAt G (e : V →L[ℝ] V) z:=(an z).hasStrictFDerivAt
    exact ⟨h.toPartialHomeomorph G,h.mem_toPartialHomeomorph_source,rfl⟩
  refine ⟨loc,?_⟩
  have op : IsOpen {y : V|y≠q}:=isOpen_ne
  exact IsLocalHomeomorph.of_comp (f:=centeredDevelopment G q away) (g:=Subtype.val) loc op.isOpenEmbedding_subtypeVal.isLocalHomeomorph
    (Continuous.subtype_mk (continuous_iff_continuousAt.mpr fun z=>(an z).continuousAt) _)

/-- All target segments of length less than r starting at G(e) lift from
the specified e when the ball of twice that radius misses the center.
The same r works on every sheet over G(e). -/
theorem annular_straight_lift {G : V → V} (an : ∀ z,AnalyticAt ℝ G z) (q : V)
    (rank : ∀ z,Function.Bijective (fderiv ℝ G z)) {c : ℝ} (hc : 0<c)
    (bound : ∀ z h,c*dot (G z-q) (G z-q)*dot h h≤dot (fderiv ℝ G z h) (fderiv ℝ G z h))
    (e y : V) {r : ℝ} (hr : 0<r) (far : 2*r<dist q (G e)) (near : y∈ball (G e) r) :
    ∃ L : C(I,V),L 0=e ∧ ∀ t : I,G (L t)=G e+(t:ℝ) • (y-G e) := by
  let v:=y-G e
  let b : ContDiffBump (G e):=⟨r,2*r,hr,by linarith⟩
  let B:=fun z=>b z • v
  have smooth : ContDiff ℝ ∞ B:=b.contDiff.smul contDiff_const
  have compact : HasCompactSupport B:=b.hasCompactSupport.smul_right
  have miss : q∉tsupport B:=by
    intro mem
    have sub : tsupport B⊆tsupport (b : V → ℝ):=tsupport_smul_subset_left _ _
    have out:=sub mem;rw [b.tsupport_eq,mem_closedBall] at out
    exact (not_le_of_gt far) out
  obtain ⟨sw,⟨M,bd⟩,push⟩:=annular_lifted_field an q rank hc bound B smooth compact miss
  obtain ⟨f,base,de⟩:=bounded_unit_solution _ sw bd e
  let T:=fun t : ℝ=>G e+t • v
  have eq (t) (ht : t∈Icc (0:ℝ) 1) : HasDerivAt (G ∘ f) (B (G (f t))) t :=by
    simpa only [push] using ((an (f t)).differentiableAt.hasFDerivAt.comp_hasDerivAt t (de t ht))
  have target (t) (ht : t∈Icc (0:ℝ) 1) : HasDerivAt T (B (T t)) t:=by
    have ib : T t∈closedBall (G e) b.rIn:=by
      rw [mem_closedBall,dist_eq_norm]
      change ‖G e+t • v-G e‖≤r
      rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (mem_ball_iff_norm.mp near).le
    simpa only [T,B,b.one_of_mem_closedBall ib,one_smul] using (((hasDerivAt_id t).smul_const v).const_add (G e))
  obtain ⟨K,lip⟩:=ContDiff.lipschitzWith_of_hasCompactSupport compact smooth (by simp)
  have same:=ODE_solution_unique (v:=fun _ : ℝ=>B) (fun _=>lip)
    (fun t ht=>(eq t ht).continuousAt.continuousWithinAt)
    (fun t ht=>(eq t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht=>(target t ht).continuousAt.continuousWithinAt)
    (fun t ht=>(target t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (by change G (f 0)=G e+(0:ℝ) • v;rw [base,zero_smul,add_zero])
  exact ⟨⟨fun t=>f t,continuousOn_iff_continuous_restrict.mp (fun t ht=>(de t ht).continuousAt.continuousWithinAt)⟩,
    base,fun t=>same t.2⟩

/-- Continuous inverse section on a whole target ball through the exact
specified inverse image. Continuity follows from continuation of the
family of straight lifts through a separated local homeomorphism. -/
theorem annular_inverse_ball {G : V → V} (loc : IsLocalHomeomorph G) (e : V) {r : ℝ} (hr : 0<r)
    (along : ∀ y∈ball (G e) r,∃ L : C(I,V),L 0=e ∧ ∀ t : I,G (L t)=G e+(t:ℝ) • (y-G e)) :
    ∃ s : V → V,ContinuousOn s (ball (G e) r) ∧ s (G e)=e ∧ ∀ y∈ball (G e) r,G (s y)=y := by
  classical
  let U:=ball (G e) r
  let sep:=T2Space.isSeparatedMap G
  choose L base track using fun y : U=>along y.val y.property
  let H : C(I × U,V):=⟨fun z=>G e+(z.1:ℝ) • (z.2.val-G e),
    continuous_const.add ((continuous_subtype_val.comp continuous_fst).smul
      ((continuous_subtype_val.comp continuous_snd).sub continuous_const))⟩
  let lift (z : I × U):=L z.2 z.1
  have ct : Continuous lift:=loc.continuous_lift sep H (funext fun z=>track _ _) (by
    change Continuous (fun y : U=>L y 0);simp_rw [base];exact continuous_const) (fun y=>(L y).continuous)
  let s (y : V):=if h : y∈U then L ⟨y,h⟩ 1 else e
  have cs : ContinuousOn s U:=by
    apply continuousOn_iff_continuous_restrict.mpr
    exact (ct.comp ((show Continuous (fun _ : U=>(1:I)) from continuous_const).prodMk continuous_id)).congr (fun y=>by simp [s,y.property,lift])
  let a : U:=⟨G e,mem_ball_self hr⟩
  have stationary : (L a : I → V)=fun _=>e:=sep.eq_of_comp_eq loc.isLocallyInjective (L a).continuous continuous_const
    (funext fun t=>by simpa [a] using track a t) 0 (base a)
  refine ⟨s,cs,?_,?_⟩
  · change s (G e)=e
    rw [show s (G e)=L a 1 from dif_pos (show G e∈U from mem_ball_self hr)]
    exact congrFun stationary 1
  · intro y hy
    change y∈U at hy
    rw [show s y=L ⟨y,hy⟩ 1 from dif_pos hy]
    simpa using track (⟨y,hy⟩ : U) 1
end
end Ericksen.OneTwist
