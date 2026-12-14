import Ericksen.ProperLogTime

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes ScrewExterior
open scoped ContDiff

private theorem slice_word {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : E × V → ℝ) (a : E) (x : V) (h : AnalyticAt ℝ F (a,x)) (w : List (Fin 3)) :
    cartWord (fun i _=>basisVector i) (fun z=>F (a,z)) w x =
      cartWord (fun i _=>(0,basisVector i)) F w (a,x) := by
  let X:=fun z : V=>(a,z)
  have d (z : V) : HasFDerivAt X ((0 : V →L[ℝ] E).prod (ContinuousLinearMap.id ℝ V)) z:=
    (hasFDerivAt_const a z).prodMk (hasFDerivAt_id z)
  have eq:=scaled_word_transport (fun i (_:V)=>basisVector i) (fun i (_:E×V)=>(0,basisVector i))
    X 1 (x:=x) (Eventually.of_forall fun z=>⟨(d z).differentiableAt,fun i=>by rw [(d z).fderiv];simp⟩)
    F (fun v=>((d x).continuousAt.tendsto.eventually h.eventually_analyticAt).mono
      fun y hy=>(cart_word_analytic (fun _=>analyticAt_const) hy v).differentiableAt) w
  simpa [X] using eq.self_of_nhds

/-- Joint analyticity at the limiting graph yields uniform convergence of
each ordered spatial derivative of the actual restricted functions on a
compact Cartesian set. Finite parameter values may approach from either side. -/
theorem compact_parameter_jets {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : E × V → ℝ) (a : ℕ → E) (a₀ : E) (K : Set V) (cp : IsCompact K)
    (lim : Tendsto a atTop (𝓝 a₀)) (ana : ∀ x∈K,AnalyticAt ℝ F (a₀,x)) (w : List (Fin 3)) :
    TendstoUniformlyOn (fun n=>cartWord (fun i _=>basisVector i) (fun z=>F (a n,z)) w)
      (cartWord (fun i _=>basisVector i) (fun z=>F (a₀,z)) w) atTop K := by
  apply (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact cp).mp
  apply tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr
  intro x hx
  let J:=cartWord (fun i (_ : E × V)=>(0,basisVector i)) F w
  have cj : ContinuousAt J (a₀,x):=(cart_word_analytic (fun _=>analyticAt_const) (ana x hx) w).continuousAt
  have s : Tendsto (fun y : ℕ × V=>y.2) (atTop ×ˢ 𝓝[K] x) (𝓝 x):=tendsto_snd.mono_right nhdsWithin_le_nhds
  have v:= (lim.comp (tendsto_fst (g:=𝓝[K] x))).prodMk_nhds s
  have u:= (tendsto_const_nhds (x:=a₀) (f:=atTop ×ˢ 𝓝[K] x)).prodMk_nhds s
  apply Tendsto.congr' _ (((cj.tendsto.comp u).prodMk_nhds (cj.tendsto.comp v)).mono_right (nhds_le_uniformity _))
  filter_upwards [u.eventually (ana x hx).eventually_analyticAt,v.eventually (ana x hx).eventually_analyticAt] with y hy hz
  exact Prod.ext (slice_word F a₀ y.2 hy w).symm (slice_word F (a y.1) y.2 hz w).symm

/-- Every fixed Cartesian derivative of the physical log time converges
uniformly on a prescribed compact box to the same derivative of the
linear translation time, including for moving noncentral marks. -/
theorem proper_time_compact_jets (ε : ℕ → ℝ) (p : ℕ → V) (p₀ : V) (hp : p₀≠0)
    (small : Tendsto ε atTop (𝓝 0)) (mark : Tendsto p atTop (𝓝 p₀))
    (K : Set V) (cp : IsCompact K) (w : List (Fin 3)) :
    TendstoUniformlyOn (fun n=>cartWord (fun i _=>basisVector i) (properLogTime (ε n) (p n)) w)
      (cartWord (fun i _=>basisVector i) (fun x=>dot p₀ x/dot p₀ p₀) w) atTop K := by
  let F:=fun y : (ℝ × V) × V=>properLogTime y.1.1 y.1.2 y.2
  let R:=fun y : (ℝ × V) × V=>(y.1.1,y.1.2,y.2)
  have h (x : V) : AnalyticAt ℝ F ((0,p₀),x):=by
    have ar : AnalyticAt ℝ R ((0,p₀),x):=(analyticAt_fst.comp analyticAt_fst).prod ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd)
    have atR : AnalyticAt ℝ (fun w : ℝ × V × V=>properLogTime w.1 w.2.1 w.2.2) (R ((0,p₀),x)):=proper_log_time_analytic p₀ x hp
    exact atR.comp ar
  simpa only [F,properLogTime,if_pos rfl] using
    compact_parameter_jets F (fun n=>(ε n,p n)) (0,p₀) K cp (small.prodMk_nhds mark) (fun x _=>h x) w

end
end Ericksen.Plane.Dilation
