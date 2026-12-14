import Ericksen.KillingCoverCoercivity
namespace Ericksen.OneTwist
open Set Filter Topology Metric Ericksen.Local Ericksen.Frame Ericksen.Phase
open Ericksen.Plane Ericksen.Plane.Dilation Ericksen.Plane.CylinderModes Ericksen.Phase.KillingFlow
open scoped unitInterval ContDiff
noncomputable section

/-- A globally coercive analytic development lifts every straight target
segment all the way, from any prescribed preimage of its starting point. -/
theorem coercive_straight_lift {G : V → V} (an : ∀ z,AnalyticAt ℝ G z)
    (rank : ∀ z,Function.Bijective (fderiv ℝ G z)) {c : ℝ} (hc : 0<c)
    (bound : ∀ z h,c*dot h h≤dot (fderiv ℝ G z h) (fderiv ℝ G z h)) (e y : V) :
    ∃ L : C(I,V),L 0=e ∧ ∀ t : I,G (L t)=G e+(t:ℝ) • (y-G e) := by
  let v:=y-G e
  let W:=fun z=>Ring.inverse (fderiv ℝ G z) v
  obtain ⟨inv,push⟩:=development_inverse_derivative an rank
  have smooth : ContDiff ℝ ∞ W := (contDiff_iff_contDiffAt.mpr fun z=>(inv z).contDiffAt).clm_apply contDiff_const
  have wd (z) : fderiv ℝ G z (W z)=v:=push z v
  have bd (z) : ‖W z‖≤Real.sqrt (dot v v/c) := by
    have h:=bound z (W z)
    rw [wd] at h
    apply Real.le_sqrt_of_sq_le
    apply (le_div_iff₀ hc).2
    exact (mul_le_mul_of_nonneg_right (sup_norm_sq_le_energy _) hc.le).trans ((mul_comm ..).le.trans h)
  obtain ⟨f,base,de⟩:=bounded_unit_solution W smooth bd e
  have eq (t) (ht : t∈Icc (0:ℝ) 1) : HasDerivAt (G ∘ f) v t:=by
    simpa only [wd] using ((an (f t)).differentiableAt.hasFDerivAt.comp_hasDerivAt t (de t ht))
  have target (t : ℝ) : HasDerivAt (fun s : ℝ=>G e+s • v) v t:=by
    simpa using (((hasDerivAt_id t).smul_const v).const_add (G e))
  have same:=ODE_solution_unique (v:=fun _ : ℝ=>fun _ : V=>v) (fun _=>show LipschitzWith 0 (fun _ : V=>v) from fun x y=>by simp)
    (fun t ht=>(eq t ht).continuousAt.continuousWithinAt)
    (fun t ht=>(eq t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t _=>(target t).continuousAt.continuousWithinAt)
    (fun t _=>(target t).hasDerivWithinAt)
    (by change G (f 0)=G e+(0:ℝ) • v;rw [base,zero_smul,add_zero])
  exact ⟨⟨fun t=>f t,continuousOn_iff_continuous_restrict.mp (fun t ht=>(de t ht).continuousAt.continuousWithinAt)⟩,
    base,fun t=>same t.2⟩

/-- Global inverse on all of Cartesian space from uniform derivative
coercivity. Straight lifts give inverse sections on every unit ball;
based monodromy and uniqueness turn them into a two-sided inverse. -/
theorem coercive_development_homeomorphism {G : V → V} (an : ∀ z,AnalyticAt ℝ G z)
    (rank : ∀ z,Function.Bijective (fderiv ℝ G z)) {c : ℝ} (hc : 0<c)
    (bound : ∀ z h,c*dot h h≤dot (fderiv ℝ G z h) (fderiv ℝ G z h)) :
    ∃ H : V ≃ₜ V,(H : V → V)=G := by
  have loc : IsLocalHomeomorph G:=by
    intro z
    let e:=(LinearEquiv.ofBijective (fderiv ℝ G z).toLinearMap (rank z)).toContinuousLinearEquiv
    have h : HasStrictFDerivAt G (e : V →L[ℝ] V) z:=(an z).hasStrictFDerivAt
    exact ⟨h.toPartialHomeomorph G,h.mem_toPartialHomeomorph_source,rfl⟩
  have sec (e : V):=annular_inverse_ball loc e zero_lt_one (fun y _=>coercive_straight_lift an rank hc bound e y)
  have sep:=T2Space.isSeparatedMap G
  obtain ⟨s,⟨mark,right⟩,_⟩:=based_monodromy_lift G loc sep (ContinuousMap.id V) (G 0) 0 rfl (fun γ st=>
    full_path_of_inverse_balls G γ 0 st.symm (fun e=>⟨1,zero_lt_one,sec e⟩) zero_lt_one (fun _ e _=>sec e))
  have left : s ∘ G=id:=sep.eq_of_comp_eq loc.isLocallyInjective (s.continuous.comp loc.continuous) continuous_id
    (by funext v;exact congrFun right (G v)) 0 mark
  exact ⟨{ toFun:=G, invFun:=s, left_inv:=congrFun left,right_inv:=congrFun right,
           continuous_toFun:=loc.continuous,continuous_invFun:=s.continuous },rfl⟩

/-- On a Killing ruler with uniformly comparable speeds, a nonzero lower
speed bound makes the entire marked development a homeomorphism. -/
theorem positive_speed_development_inverse (S : ℝ × ℝ → Vec 6 × V) (w : V) (G : V → V)
    (g : Generator 0) (positive : ∀ p i,0<(S p).2 i) (weights : ∀ i,0<w i)
    {ε : ℝ} (he : 0<ε) (ratio : ∀ p i j,ε≤(S p).2 i/(S p).2 j) (an : ∀ z,AnalyticAt ℝ G z)
    (met : ∀ z u v,Tilt.derivativeMetric G z u v=principalCoverMetric S 0 w z u v)
    (vert : ∀ z,fderiv ℝ G z (basisVector 2)=g.field (G z)) {b : ℝ} (pb : 0<b)
    (speed : ∀ z,b≤dot (g.field (G z)) (g.field (G z))) : ∃ H : V ≃ₜ V,(H : V → V)=G := by
  obtain ⟨c,pc,bound⟩:=killing_development_coercive S w G g positive weights he ratio met vert
  obtain ⟨hc,co⟩:=killing_development_uniform_derivative G g pc pb speed bound
  exact coercive_development_homeomorphism an (fun z=>cover_development_derivative_bijective positive 0 weights G z (met z)) hc co
end
end Ericksen.OneTwist
