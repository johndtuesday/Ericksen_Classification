import Ericksen.SingularFlowVariation

namespace Ericksen.Plane.Dilation
noncomputable section
open Local Frame Cartesian Compatibility Filter Set Topology Metric
open scoped ContDiff

/-- The local analytic Cartesian flow carries every other Cartesian field to
itself in its initial-data differential, at every nearby compatible state and
for both signs of time. All derivatives are taken in the ambient Euclidean space. -/
theorem singular_flow_transports_fields (d : V) (sp : Spectrum d) (i : Fin 3) (o : RulerData) :
    ∃ F : ℝ×RulerData → RulerData,AnalyticAt ℝ F (0,o) ∧ F (0,o)=o ∧
      ∀ᶠ p in 𝓝 ((0:ℝ),o),AnalyticAt ℝ F p ∧ fderiv ℝ F p (1,0)=cartesianRate d i (F p) ∧
        (p.2.1∈realStates d → (F p).1∈realStates d ∧ ∀ j,
          fderiv ℝ F p (0,cartesianRate d j p.2)=cartesianRate d j (F p)) := by
  obtain ⟨F,r,pr,an,initial,law⟩:=singular_flow_rectangle d i o
  let B:=ball (0:ℝ) r ×ˢ ball o r
  have op : IsOpen B:=isOpen_ball.prod isOpen_ball
  have origin : ((0:ℝ),o)∈B:=⟨mem_ball_self pr,mem_ball_self pr⟩
  refine ⟨F,an _ origin,initial _ origin.2,mem_of_superset (op.mem_nhds origin) ?_⟩
  rintro ⟨t,a⟩ ⟨ht,ha⟩
  refine ⟨an (t,a) ⟨ht,ha⟩,law (t,a) ⟨ht,ha⟩,?_⟩
  intro real
  have sub : uIcc 0 t⊆ball (0:ℝ) r:=(convex_ball (0:ℝ) r).ordConnected.uIcc_subset (mem_ball_self pr) ht
  let G:=fun s=>F (s,a)
  have ode (s : ℝ) (hs : s∈ball 0 r) : HasDerivAt G (cartesianRate d i (G s)) s:=by
    rw [←law (s,a) ⟨hs,ha⟩]
    exact (an (s,a) ⟨hs,ha⟩).differentiableAt.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s a))
  have kept (s : ℝ) (hs : s∈ball 0 r) : (G s).1∈realStates d:=by
    have incl:=(convex_ball (0:ℝ) r).ordConnected.uIcc_subset (mem_ball_self pr) hs
    exact ruler_real_transport d i G (fun x hx=>ode x (incl hx)) (by simpa [G,initial a ha] using real)
  refine ⟨kept t ht,?_⟩
  intro j
  let Z:=cartesianRate d j
  let A:=fun s=>fderiv ℝ (cartesianRate d i) (G s)
  let J:=fun s=>fderiv ℝ F (s,a) (0,Z a)
  have ct : ContinuousOn A (uIcc 0 t):=fun s hs=>((cartesianRate_analytic d i _ trivial).fderiv.continuousAt.comp
    (ode s (sub hs)).continuousAt).continuousWithinAt
  have dj (s) (hs : s∈uIcc 0 t) : HasDerivAt J (A s (J s)) s:=
    flow_variation_at F (cartesianRate d i) (s,a) _ (an _ ⟨sub hs,ha⟩) (cartesianRate_analytic d i _ trivial).differentiableAt
      (mem_of_superset (op.mem_nhds (show (s,a)∈B from ⟨sub hs,ha⟩)) law)
  have dg (s) (hs : s∈uIcc 0 t) : HasDerivAt (Z ∘ G) (A s (Z (G s))) s:=by
    have h:=(cartesianRate_analytic d j (G s) trivial).differentiableAt.hasFDerivAt.comp_hasDerivAt s (ode s (sub hs))
    rwa [singular_cartesian_commute d sp _ (kept s (sub hs)) i j] at h
  have base : (fun x=>F (0,x)) =ᶠ[𝓝 a] id :=mem_of_superset (isOpen_ball.mem_nhds ha) initial
  have der:=((an (0,a) ⟨mem_ball_self pr,ha⟩).differentiableAt.hasFDerivAt.comp a
    ((hasFDerivAt_const (𝕜:=ℝ) (0:ℝ) a).prodMk (hasFDerivAt_id a)))
  have start:=congrArg (fun L : RulerData →L[ℝ] RulerData=>L (Z a)) (der.fderiv.symm.trans (base.fderiv_eq.trans fderiv_id))
  exact variational_unordered A J (Z ∘ G) t ct dj dg (by simpa [J,Z,G,initial a ha] using start)

/-- A partially developed analytic section with specified Cartesian rates at
the base germ. The coefficients are used to add the three directions one by one. -/
def partialRulerSection (d : V) (o : RulerData) (c : V) : Prop :=
  ∃ T : V → RulerData,T 0=o ∧ AnalyticAt ℝ T 0 ∧ ∀ᶠ x in 𝓝 (0:V),
    (T x).1∈realStates d ∧ ∀ j,fderiv ℝ T x (basisVector j)=c j • cartesianRate d j (T x)

/-- Time along the i-th Cartesian flow adds one unit in the i-th coordinate
and preserves all previously integrated fields at singular states. -/
theorem partialRulerSection_step (d : V) (sp : Spectrum d) (o : RulerData) (c : V) (i : Fin 3)
    (old : partialRulerSection d o c) : partialRulerSection d o (c+basisVector i) := by
  obtain ⟨T,mark,analytic,fields⟩:=old
  obtain ⟨F,an,zero,push⟩:=singular_flow_transports_fields d sp i o
  let U:=fun x : V=>(x i,T x)
  let L : V →L[ℝ] ℝ:=ContinuousLinearMap.proj i
  have inp : AnalyticAt ℝ U 0:=(L.analyticAt _).prod analytic
  have init : U 0=(0,o):=Prod.ext rfl mark
  refine ⟨F ∘ U,by simp only [Function.comp_apply,init,zero],an.comp_of_eq inp init,?_⟩
  filter_upwards [inp.continuousAt.tendsto.eventually (init.symm ▸ push),fields,analytic.eventually_analyticAt] with x flow prior reg
  refine ⟨(flow.2.2 prior.1).1,?_⟩
  intro j
  have diff:=flow.1.differentiableAt.hasFDerivAt.comp x (L.hasFDerivAt.prodMk reg.differentiableAt.hasFDerivAt)
  rw [diff.fderiv,ContinuousLinearMap.comp_apply]
  change fderiv ℝ F (U x) (basisVector j i,fderiv ℝ T x (basisVector j))=_
  rw [prior.2 j]
  have both : (basisVector j i,c j • cartesianRate d j (T x))=
      (basisVector j i) • ((1,0):ℝ×RulerData)+(c j) • (0,cartesianRate d j (T x)):=by ext <;> simp
  rw [both,map_add,map_smul,map_smul,flow.2.1,(flow.2.2 prior.1).2 j]
  by_cases h : i=j
  · subst j;simp [basisVector,add_smul,U,add_comm]
  · simp [basisVector,h,Ne.symm h,U]

/-- Every real compatibility point has a three-dimensional analytic Cartesian ruler
solution through arbitrary specified initial columns and placement. It solves all
four blocks on an open ball and its state stays in the full real compatibility locus. -/
theorem analytic_rulers_of_real_state (d : V) (sp : Spectrum d) (o : RulerData)
    (real : o.1∈realStates d) : ∃ (r : ℝ) (T : V → RulerData),0<r ∧ T 0=o ∧
      AnalyticOnNhd ℝ T (ball 0 r) ∧ ∀ x∈ball 0 r,spatialLaw (cartesianRate d) T x ∧ (T x).1∈realStates d := by
  have start : partialRulerSection d o 0:=⟨fun _=>o,rfl,analyticAt_const,Eventually.of_forall fun _=>⟨real,fun j=>by simp⟩⟩
  have finish:=partialRulerSection_step d sp o _ 2 (partialRulerSection_step d sp o _ 1 (partialRulerSection_step d sp o _ 0 start))
  obtain ⟨T,mark,an,eq⟩:=finish
  have law : ∀ᶠ x in 𝓝 (0:V),AnalyticAt ℝ T x ∧ spatialLaw (cartesianRate d) T x ∧ (T x).1∈realStates d:=by
    filter_upwards [an.eventually_analyticAt,eq] with x reg frame
    refine ⟨reg,⟨reg.differentiableAt,fun j=>?_⟩,frame.1⟩
    rw [frame.2 j];fin_cases j <;> simp [basisVector]
  obtain ⟨r,pr,inside⟩:=Metric.mem_nhds_iff.mp law
  exact ⟨r,T,pr,mark,fun x hx=>(inside hx).1,fun x hx=>(inside hx).2⟩

end
end Ericksen.Plane.Dilation
