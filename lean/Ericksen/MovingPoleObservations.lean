import Ericksen.ClassifiedPoleCenterline

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- Uniform convergence on a fixed window allows the observation point to move
inside it toward a continuity point of the limit. -/
theorem pole_moving_evaluation {D : Set V} {F : ℕ→V→RulerData} {T : V→RulerData} {x : ℕ→V} {o : V}
    (conv : TendstoUniformlyOn F T atTop D) (cx : Tendsto x atTop (𝓝 o)) (ct : ContinuousAt T o)
    (inside : ∀ᶠ n in atTop,x n∈D) : Tendsto (fun n=>F n (x n)) atTop (𝓝 (T o)) := by
  rw [Metric.tendsto_nhds];intro ε pe
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp conv (ε/2) (half_pos pe),inside,
    Metric.tendsto_nhds.mp (ct.tendsto.comp cx) _ (half_pos pe)] with n h hn hlim
  change dist (T (x n)) (T o)<ε/2 at hlim
  exact (dist_triangle _ (T (x n)) _).trans_lt (by rw [dist_comm (F n _)];linarith [h _ hn])

/-- The analytic tensor obtained on the whole cover agrees near a moving base
with the observation of the local Cartesian ruler limit on the same subsequence.
Only germ agreement is needed between each finite tensor and its own ruler. -/
theorem pole_cover_matches_ruler {d : V} (p : V→V) (ap : AnalyticOnNhd ℝ p univ)
    (A : RulerData→(Fin 3→V)) (aa : AnalyticOnNhd ℝ A univ) (z : ℕ→V) (o : V) (cz : Tendsto z atTop (𝓝 o))
    (B : ℕ→V→(Fin 3→V)) (L : V→(Fin 3→V)) (ab : ∀ n,AnalyticOnNhd ℝ (B n) univ)
    (cv : ∀ x,Tendsto (fun n=>B n x) atTop (𝓝 (L x))) {r : ℝ} (pr : 0<r)
    (X : ℕ→V→RulerData) (T : V→RulerData) (jet : RulerJetLimit d r X T)
    (read : ∀ n,B n =ᶠ[𝓝 (z n)] fun y=>A (X n (p y-p (z n)))) :
    L =ᶠ[𝓝 o] fun y=>A (T (p y-p o)) := by
  obtain ⟨G,rep,jets⟩:=jet.representatives
  have ct : Continuous p:=continuous_iff_continuousAt.mpr fun y=>(ap y trivial).continuousAt
  obtain ⟨s,ps,bd⟩:=Metric.continuousAt_iff.mp ct.continuousAt (r/3) (by positivity)
  have zmem:=cz.eventually (ball_mem_nhds o ps)
  have small {x : V} (hx : x∈ball o s) : ‖p x-p o‖<r/3:=by simpa [dist_eq_norm] using bd (mem_ball.mp hx)
  have radius {x a : V} (hx : x∈ball o s) (ha : a∈ball o s) : p x-p a∈ball (0:V) r:=by
    rw [mem_ball,dist_zero_right,←dist_eq_norm];have tri:=dist_triangle (p x) (p o) (p a)
    rw [dist_comm (p o) (p a)] at tri
    linarith [bd (mem_ball.mp hx),bd (mem_ball.mp ha)]
  have agree : ∀ᶠ n in atTop,EqOn (B n) (fun y=>A (G n (p y-p (z n)))) (ball o s):=by
    filter_upwards [zmem] with n hn
    have diff : Tendsto (fun y=>p y-p (z n)) (𝓝 (z n)) (𝓝 0):=by simpa using (ct.continuousAt.sub (show ContinuousAt (fun _ : V=>p (z n)) (z n) from continuousAt_const)).tendsto
    apply (ab n).mono (subset_univ _) |>.eqOn_of_preconnected_of_eventuallyEq
      (fun y hy=>(aa _ trivial).comp (((rep n).1 _ (radius hy hn)).comp (f:=fun y=>p y-p (z n)) ((ap y trivial).sub analyticAt_const)))
      (convex_ball _ _).isPreconnected hn
    filter_upwards [read n,diff.eventually (rep n).2.1] with y hy ag
    exact hy.trans (congrArg A ag.symm)
  filter_upwards [ball_mem_nhds o ps] with y hy
  have cc : Tendsto (fun n=>p y-p (z n)) atTop (𝓝 (p y-p o)):=tendsto_const_nhds.sub (ct.continuousAt.tendsto.comp cz)
  have mem:=radius hy (mem_ball_self ps)
  have val:=pole_moving_evaluation (F:=G) (jets []) cc (jet.analytic _ mem).continuousAt (zmem.mono fun _ hn=>radius hy hn)
  exact tendsto_nhds_unique (cv y) (((aa _ trivial).continuousAt.tendsto.comp val).congr' (agree.mono fun n h=>(h hy).symm))

end
end Ericksen.Plane.Dilation
