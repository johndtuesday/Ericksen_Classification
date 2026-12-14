import Ericksen.SingularCartesianCommutation

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Frame Cartesian
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private theorem time_direction (F : ℝ×E → E) (a : E) (t : ℝ)
    (h : DifferentiableAt ℝ F (t,a)) :
    HasDerivAt (fun s=>F (s,a)) (fderiv ℝ F (t,a) (1,0)) t :=
  h.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t a))

/-- A single positive-radius rectangle supports the analytic Cartesian flow,
the ambient time derivative equation and identity initial map for every nearby
ruler. The same rectangle works at a singular starting state. -/
theorem singular_flow_rectangle (d : V) (i : Fin 3) (o : RulerData) :
    ∃ (F : ℝ×RulerData → RulerData) (r : ℝ),0<r ∧
      AnalyticOnNhd ℝ F (ball 0 r ×ˢ ball o r) ∧
      (∀ a∈ball o r,F (0,a)=a) ∧
      ∀ p∈ball 0 r ×ˢ ball o r,fderiv ℝ F p (1,0)=cartesianRate d i (F p) := by
  obtain ⟨F,an,patch⟩:=singular_ruler_arc d i o
  obtain ⟨r,pr,inside⟩:=Metric.mem_nhds_iff.mp an.eventually_analyticAt
  obtain ⟨s,ps,base⟩:=Metric.mem_nhds_iff.mp patch
  let e:=min r s
  have pe : 0<e:=lt_min pr ps
  have box : AnalyticOnNhd ℝ F (ball 0 e ×ˢ ball o e):=by
    intro ⟨t,a⟩ h
    exact inside (show (t,a)∈ball (0,o) r by rw [mem_ball,Prod.dist_eq,max_lt_iff];exact ⟨h.1.trans_le (min_le_left ..),h.2.trans_le (min_le_left ..)⟩)
  refine ⟨F,e,pe,box,fun a ha=>(base (ball_subset_ball (min_le_right r s) ha)).1,?_⟩
  rintro ⟨t,a⟩ ⟨ht,ha⟩
  let L:=fun u : ℝ=>fderiv ℝ F (u,a) (1,0)
  let R:=fun u : ℝ=>cartesianRate d i (F (u,a))
  have aa (u : ℝ) : AnalyticAt ℝ (fun y : ℝ=>(y,a)) u:=analyticAt_id.prod analyticAt_const
  have al : AnalyticOnNhd ℝ L (ball 0 e):=fun u hu=>
    ((ContinuousLinearMap.apply ℝ RulerData ((1,0):ℝ×RulerData)).analyticAt _).comp ((box (u,a) ⟨hu,ha⟩).fderiv.comp (f:=fun y : ℝ=>(y,a)) (aa u))
  have ar : AnalyticOnNhd ℝ R (ball 0 e):=fun u hu=>(cartesianRate_analytic d i _ trivial).comp ((box (u,a) ⟨hu,ha⟩).comp (f:=fun y : ℝ=>(y,a)) (aa u))
  apply al.eqOn_of_preconnected_of_eventuallyEq ar (convex_ball _ _).isPreconnected (mem_ball_self pe) _ ht
  filter_upwards [(base (ball_subset_ball (min_le_right r s) ha)).2,ball_mem_nhds (0:ℝ) pe] with u hu near
  exact (time_direction F a u (box (u,a) ⟨near,ha⟩).differentiableAt).unique hu.1

/-- On an open ambient flow rectangle, differentiation in the initial data
satisfies the variational equation. The proof uses symmetry of the full second
Fréchet derivative and differentiates the time equation in an ambient direction. -/
theorem flow_variation_at (F : ℝ×E → E) (G : E → E) (p : ℝ×E) (v : E)
    (an : AnalyticAt ℝ F p) (dg : DifferentiableAt ℝ G (F p))
    (law : (fun q=>fderiv ℝ F q (1,0)) =ᶠ[𝓝 p] G ∘ F) :
    HasDerivAt (fun t=>fderiv ℝ F (t,p.2) (0,v))
      (fderiv ℝ G (F p) (fderiv ℝ F p (0,v))) p.1 := by
  let T : ℝ×E:=(1,0)
  let W : ℝ×E:=(0,v)
  let D:=fderiv ℝ F
  let ev:=fun z : ℝ×E=> (ContinuousLinearMap.apply ℝ E z : ((ℝ×E) →L[ℝ] E) →L[ℝ] E)
  have df:=an.fderiv.differentiableAt
  have evol : fderiv ℝ (fun q=>D q T) p=fderiv ℝ (G ∘ F) p:=law.fderiv_eq
  have read (z) : fderiv ℝ (fun q=>D q z) p=(ev z).comp (fderiv ℝ D p):=
    ((ev z).hasFDerivAt.comp p df.hasFDerivAt).fderiv
  rw [read T,fderiv_comp p dg an.differentiableAt] at evol
  have sym:=(an.contDiffAt (n:=2)).isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField]) T W
  have equal : fderiv ℝ D p T W=fderiv ℝ G (F p) (D p W):=
    sym.trans (congrArg (fun m : (ℝ×E) →L[ℝ] E=>m W) evol)
  have dt:=time_direction (fun q=>D q W) p.2 p.1 ((ev W).differentiableAt.comp p df)
  rw [show (p.1,p.2)=p from rfl,read W] at dt
  exact equal ▸ dt

/-- Uniqueness of the linear variational equation in either time direction.
This permits a common two-sided Cartesian reconstruction around the base. -/
theorem variational_unordered (A : ℝ → E →L[ℝ] E) (f g : ℝ → E) (t : ℝ)
    (ct : ContinuousOn A (uIcc 0 t)) (df : ∀ s∈uIcc 0 t,HasDerivAt f (A s (f s)) s)
    (dg : ∀ s∈uIcc 0 t,HasDerivAt g (A s (g s)) s) (eq : f 0=g 0) : f t=g t := by
  rcases le_total 0 t with h|h
  · rw [uIcc_of_le h] at ct df dg;exact variational_interval_unique A f g 0 t h ct df dg eq
  rw [uIcc_of_ge h] at ct df dg
  have maps : MapsTo Neg.neg (Icc 0 (-t)) (Icc t 0):=by intro s hs;exact ⟨by linarith [hs.2],by linarith [hs.1]⟩
  have reverse (f : ℝ → E) (der : ∀ s∈Icc t 0,HasDerivAt f (A s (f s)) s) (s : ℝ) (hs : s∈Icc 0 (-t)) :
      HasDerivAt (fun r=>f (-r)) ((-A (-s)) (f (-s))) s := by
    simpa using (der _ (maps hs)).scomp s (hasDerivAt_id s).neg
  have fin:=variational_interval_unique (fun s=> -A (-s)) (fun s=>f (-s)) (fun s=>g (-s)) 0 (-t)
    (neg_nonneg.mpr h) (ct.comp continuous_neg.continuousOn maps).neg (reverse f df) (reverse g dg) (by simpa)
  simpa using fin

end
end Ericksen.Plane.Dilation
