import Ericksen.RealStateSection

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Local Frame Phase Meridian Compatibility KillingFlow
open scoped ContDiff

/-- The full target Killing action depends smoothly on time and on the
initial Cartesian position, including at zero angle. -/
theorem state_killing_action_smooth (t : Generator 0) :
    ContDiff ℝ ∞ (fun q : V × ℝ => act t q.2 q.1) := by
  apply contDiff_infty.mpr
  intro n
  exact (((smooth t n).comp contDiff_snd).clm_apply
    (contDiff_fst.prodMk (contDiff_const (c:=(1:ℝ))))).fst

/-- A smooth reading whose differential annihilates the measured Killing
velocity throughout a germ is preserved by its joint local finite flow. -/
theorem state_killing_flow_invariance {n : ℕ} (F : V → Vec n) (t : Generator 0) (a : V)
    (law : ∀ᶠ z in 𝓝 a,DifferentiableAt ℝ F z ∧ fderiv ℝ F z (t.field z)=0) :
    ∀ᶠ q : V × ℝ in 𝓝 (a,0),F (act t q.2 q.1)=F q.1 := by
  have near : Tendsto (fun q : V × ℝ => act t q.2 q.1) (𝓝 (a,0)) (𝓝 a) := by
    simpa only [act_zero] using (state_killing_action_smooth t).continuous.continuousAt (x:=(a,0)) |>.tendsto
  obtain ⟨U,hU,T,hT,sub⟩ := mem_nhds_prod_iff.mp (near.eventually law)
  obtain ⟨r,hr,small⟩ := Metric.mem_nhds_iff.mp hT
  have zero : (0:ℝ)∈Metric.ball 0 r := Metric.mem_ball_self hr
  filter_upwards [prod_mem_nhds hU (Metric.isOpen_ball.mem_nhds zero)] with q hq
  obtain ⟨z,u⟩ := q
  have d (v : ℝ) (hv : v∈Metric.ball 0 r) : HasDerivAt (fun b => F (act t b z)) 0 v := by
    obtain ⟨df,k⟩ := sub (show (z,v)∈U ×ˢ T from ⟨hq.1,small hv⟩)
    exact k ▸ df.hasFDerivAt.comp_hasDerivAt v (act_time t v z)
  have eq := Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0:ℝ) r).isPreconnected
    (fun v hv => (d v hv).differentiableAt.differentiableWithinAt) (fun v hv => (d v hv).deriv) hq.2 zero
  simpa only [act_zero] using eq

/-- A local product chart for an actual real state. The two coordinates are
linear readings of the state; the third is time along the specified target
Killing field. Both forward and inverse identities hold on neighborhoods. -/
structure StateOrbitBox (F : V → Vec 17) (t : Generator 0) (a : V) where
  reading : Vec 17 →L[ℝ] P
  sectionMap : P → V
  clock : V → ℝ
  section_at : sectionMap (reading (F a))=a
  clock_at : clock a=0
  section_smooth : ContDiffAt ℝ ∞ sectionMap (reading (F a))
  clock_smooth : ContDiffAt ℝ ∞ clock a
  recover : ∀ᶠ z in 𝓝 a,act t (clock z) (sectionMap (reading (F z)))=z
  read_back : ∀ᶠ q : P × ℝ in 𝓝 (reading (F a),0),
    reading (F (act t q.2 (sectionMap q.1)))=q.1 ∧ clock (act t q.2 (sectionMap q.1))=q.2 ∧
      F (act t q.2 (sectionMap q.1))=F (sectionMap q.1)

set_option maxHeartbeats 1200000 in
/-- A rank-two Cartesian germ invariant under a nonstationary target
Killing flow has a smooth local product chart by state readings and flow time. -/
theorem real_state_orbit_box (F : V → Vec 17) (a : V) (t : Generator 0) (nz : t.field a≠0)
    (sm : ContDiffAt ℝ ∞ F a) (rank : Module.finrank ℝ (LinearMap.range (fderiv ℝ F a).toLinearMap)=2)
    (invar : ∀ᶠ q : V × ℝ in 𝓝 (a,0),F (act t q.2 q.1)=F q.1) : Nonempty (StateOrbitBox F t a) := by
  obtain ⟨L,σ,at0,ss,right⟩ := real_state_graph_section F a sm rank
  let b := L (F a)
  let o : P × ℝ := (b,0)
  let box := fun q : P × ℝ => act t q.2 (σ q.1)
  have box0 : box o=a := (act_zero t _).trans at0
  have pairSm : ContDiffAt ℝ ∞ (fun q : P × ℝ => (σ q.1,q.2)) o :=
    (ss.comp o contDiffAt_fst).prodMk contDiffAt_snd
  have ac : ContDiffAt ℝ ∞ (fun q : V × ℝ => act t q.2 q.1) ((σ o.1),o.2) :=
    (state_killing_action_smooth t).contDiffAt
  have bs := ac.comp (f:=fun q : P × ℝ => (σ q.1,q.2)) o pairSm
  change ContDiffAt ℝ ∞ box o at bs
  have keep : ∀ᶠ q : P × ℝ in 𝓝 o,F (box q)=F (σ q.1) := by
    have eq : (σ o.1,o.2)=(a,0) := Prod.ext at0 rfl
    exact pairSm.continuousAt.tendsto.eventually (eq.symm ▸ invar)
  have read : (fun q => L (F (box q))) =ᶠ[𝓝 o] Prod.fst := by
    filter_upwards [keep,(continuous_fst.continuousAt (x:=o)).tendsto.eventually right] with q h e
    rw [h]; exact e
  let D := fderiv ℝ box o
  have db : HasFDerivAt box D o := (bs.differentiableAt (by simp)).hasFDerivAt
  have ds : HasFDerivAt F (fderiv ℝ F a) (box o) := box0.symm ▸ (sm.differentiableAt (by simp)).hasFDerivAt
  have eff := (L.hasFDerivAt.comp o (ds.comp o db)).congr_of_eventuallyEq read.symm
  have identity := eff.unique (hasFDerivAt_fst (p:=o))
  have time : HasDerivAt (fun v => box (b,v)) (D (0,1)) 0 :=
    db.comp_hasDerivAt 0 ((hasDerivAt_const 0 b).prodMk (hasDerivAt_id' (0:ℝ)))
  have speed : D (0,1)=t.field a := by
    have s := time.unique (act_time t 0 (σ b))
    simpa only [act_zero,show σ b=a from at0] using s
  have inject : Function.Injective D := by
    apply (injective_iff_map_eq_zero D).mpr
    rintro ⟨u,v⟩ h
    have hh := DFunLike.congr_fun identity (u,v)
    change L (fderiv ℝ F a (D (u,v)))=u at hh
    rw [h,map_zero,map_zero] at hh
    subst u
    have eq : ((0:P),v)=v • ((0:P),(1:ℝ)) := by simp
    rw [eq,map_smul,speed,smul_eq_zero] at h
    simp [(h.resolve_right nz)]
  have surj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (show Module.finrank ℝ (P × ℝ)=Module.finrank ℝ V by simp [P,V,Vec])).mp (show Function.Injective D.toLinearMap from inject)
  let E := (LinearEquiv.ofBijective D.toLinearMap ⟨inject,surj⟩).toContinuousLinearEquiv
  have de : HasFDerivAt box E.toContinuousLinearMap o := db
  have one : (1:WithTop ℕ∞)≤∞ := by simp
  let g := bs.localInverse de one
  have g0 : g a=o := box0 ▸ bs.localInverse_apply_image de one
  have gs : ContDiffAt ℝ ∞ g a := box0 ▸ bs.to_localInverse de one
  have ri : ∀ᶠ z in 𝓝 a,box (g z)=z := box0 ▸ (bs.hasStrictFDerivAt' de one).eventually_right_inverse
  have le : ∀ᶠ q in 𝓝 o,g (box q)=q := (bs.hasStrictFDerivAt' de one).eventually_left_inverse
  refine ⟨⟨L,σ,fun z => (g z).2,at0,congrArg Prod.snd g0,ss,gs.snd,?_,?_⟩⟩
  · have lim : Tendsto g (𝓝 a) (𝓝 o) := g0 ▸ gs.continuousAt.tendsto
    filter_upwards [ri,lim.eventually read] with z rightInv lr
    change L (F (box (g z)))=(g z).1 at lr
    rw [rightInv] at lr
    rw [lr]; exact rightInv
  · filter_upwards [le,read,keep] with q h e k
    exact ⟨e,congrArg Prod.snd h,k⟩

end
end Ericksen.Plane
