import Ericksen.PoleDistanceLocalCompactness

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- Ordered Cartesian derivatives of a matrix observation in its three real
coordinates. For log-radius labels these are derivatives on the angular cover. -/
def poleTensorWord : List (Fin 3) → (V→(Fin 3→V)) → V→(Fin 3→V)
  | [],F => F
  | j::w,F => fun x=>fderiv ℝ (poleTensorWord w F) x (basisVector j)

/-- An observation germ determines all its ordered derivative germs. -/
theorem pole_tensor_word_congr {F G : V→(Fin 3→V)} {x : V} (eq : F =ᶠ[𝓝 x] G) (w : List (Fin 3)) :
    poleTensorWord w F =ᶠ[𝓝 x] poleTensorWord w G := by
  induction w with
  | nil => exact eq
  | cons j w ih => exact (ih.fderiv (𝕜:=ℝ)).mono fun y hy=>congrArg (fun L : V→L[ℝ](Fin 3→V)=>L (basisVector j)) hy

/-- Taking any ordered spatial derivative of a jointly analytic observation
with the initial state held fixed preserves joint analyticity. -/
theorem pole_tensor_word_joint (H : V×RulerData→(Fin 3→V)) (w : List (Fin 3)) {p : V×RulerData}
    (an : AnalyticAt ℝ H p) : AnalyticAt ℝ (fun z : V×RulerData=>poleTensorWord w (fun y=>H (y,z.2)) z.1) p := by
  induction w generalizing p with
  | nil => simpa only [poleTensorWord] using an
  | cons j w ih =>
    let G:=fun z : V×RulerData=>poleTensorWord w (fun y=>H (y,z.2)) z.1
    let v : V×RulerData:=(basisVector j,0)
    have ag : AnalyticAt ℝ G p:=ih an
    have ev:=((ContinuousLinearMap.apply ℝ (Fin 3→V) v).analyticAt (fderiv ℝ G p)).comp ag.fderiv
    apply ev.congr
    filter_upwards [ag.eventually_analyticAt] with z hz
    have part : HasFDerivAt (fun t : V=>(t,z.2)) ((ContinuousLinearMap.id ℝ V).prod (0 : V→L[ℝ]RulerData)) z.1:=
      (hasFDerivAt_id z.1).prodMk (hasFDerivAt_const z.2 z.1)
    have di:=(show AnalyticAt ℝ G (z.1,z.2) from hz).differentiableAt.hasFDerivAt.comp z.1 part
    exact (congrArg (fun L : V→L[ℝ](Fin 3→V)=>L (basisVector j)) di.fderiv).symm

/-- Nearby parameter slices converge uniformly on a compact set along any
filter, including a common ultrafilter used at all chart centers. -/
theorem pole_uniform_slices (F : Filter ℕ) (H : V×RulerData→(Fin 3→V)) {K : Set V} (ck : IsCompact K)
    {a : ℕ→RulerData} {b : RulerData} {δ : ℝ} (pd : 0<δ) (co : ContinuousOn H (K ×ˢ closedBall b δ))
    (cv : Tendsto a F (𝓝 b)) : TendstoUniformlyOn (fun n x=>H (x,a n)) (fun x=>H (x,b)) F K := by
  have uc:=(ck.prod (isCompact_closedBall b δ)).uniformContinuousOn_of_continuous co
  rw [Metric.tendstoUniformlyOn_iff];intro ε pe
  obtain ⟨η,pη,test⟩:=Metric.uniformContinuousOn_iff.mp uc ε pe
  filter_upwards [cv.eventually (ball_mem_nhds b (lt_min pd pη))] with n hn x hx
  have near:=lt_min_iff.mp (mem_ball.mp hn)
  apply test (x,b) ⟨hx,mem_closedBall_self pd.le⟩ (x,a n) ⟨hx,mem_closedBall.mpr near.1.le⟩
  change max (dist x x) (dist b (a n))<η
  rw [dist_self,max_eq_right dist_nonneg,dist_comm];exact near.2

end
end Ericksen.Plane.Dilation
