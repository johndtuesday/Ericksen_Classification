import Ericksen.MixedShellAxialReading

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes KillingFlow

/-- The affine Euclidean action is continuous jointly in position and time,
and tends to the initial point at time zero. -/
theorem axial_action_tendsto (g : Generator 0) (x : V) :
    Tendsto (fun z : V × ℝ=>act g z.2 z.1) (𝓝 (x,0)) (𝓝 x) := by
  have ev:=((smooth g 1).continuous.comp (continuous_snd : Continuous (Prod.snd : V × ℝ → ℝ))).clm_apply
    (continuous_fst.prodMk (continuous_const (y := (1:ℝ))))
  change Tendsto _ _ (𝓝 x)
  conv_rhs => rw [←act_zero g x]
  exact ev.fst.continuousAt (x:=(x,0)) |>.tendsto

/-- The position derivative of a Euclidean flow is its orthogonal linear part. -/
theorem axial_action_derivative (g : Generator 0) (t : ℝ) (y : V) :
    HasFDerivAt (act g t) (linearPart g t) y := by
  have eq : act g t=fun z=>linearPart g t z+act g t 0 :=
    funext fun z=>(flowMotion_act g t z).symm.trans (by simp [Motion.act,flowMotion,matrix_action])
  rw [eq];exact (linearPart g t).hasFDerivAt.add_const _

/-- A local zero angular derivative implies finite scalar invariance on a
single product neighborhood of the starting point and time zero. -/
theorem axial_scalar_joint (g : Generator 0) (Q : V → ℝ) (x : V)
    (law : ∀ᶠ y in 𝓝 x,DifferentiableAt ℝ Q y ∧ fderiv ℝ Q y (g.field y)=0) :
    ∀ᶠ z : V × ℝ in 𝓝 (x,0),Q (act g z.2 z.1)=Q z.1 := by
  obtain ⟨U,u,I,i,cover⟩:=mem_nhds_prod_iff.mp ((axial_action_tendsto g x).eventually law)
  obtain ⟨r,hr,sub⟩:=Metric.mem_nhds_iff.mp i
  filter_upwards [prod_mem_nhds u (Metric.ball_mem_nhds (0:ℝ) hr)] with z hz
  obtain ⟨y,t⟩:=z
  have d (s : ℝ) (hs : s∈Metric.ball 0 r) : HasDerivAt (fun a=>Q (act g a y)) 0 s:=by
    obtain ⟨df,zero⟩:=cover (show (y,s)∈U ×ˢ I from ⟨hz.1,sub hs⟩)
    exact zero ▸ df.hasFDerivAt.comp_hasDerivAt s (act_time g s y)
  simpa only [act_zero] using Metric.isOpen_ball.is_const_of_deriv_eq_zero
    (f:=fun a=>Q (act g a y)) (convex_ball _ _).isPreconnected
    (fun s h=>(d s h).differentiableAt.differentiableWithinAt) (fun s h=>(d s h).deriv)
    hz.2 (Metric.mem_ball_self hr)

/-- The covector of a scalar first integral is invariant in every transported
test direction. Only a differentiable scalar on the physical germ is required. -/
theorem axial_covector_joint (g : Generator 0) (Q : V → ℝ) (x : V)
    (law : ∀ᶠ y in 𝓝 x,DifferentiableAt ℝ Q y ∧ fderiv ℝ Q y (g.field y)=0) :
    ∀ᶠ z : V × ℝ in 𝓝 (x,0),∀ v : V,
      fderiv ℝ Q (act g z.2 z.1) (linearPart g z.2 v)=fderiv ℝ Q z.1 v := by
  filter_upwards [eventually_eventually_nhds.mpr (axial_scalar_joint g Q x law),
    (axial_action_tendsto g x).eventually law,continuousAt_fst.tendsto.eventually law] with z germ da db
  have slice : Tendsto (fun y : V=>(y,z.2)) (𝓝 z.1) (𝓝 z):=continuousAt_id.tendsto.prodMk_nhds tendsto_const_nhds
  have eq : Q ∘ act g z.2 =ᶠ[𝓝 z.1] Q:=slice.eventually germ
  have de:=(da.1.hasFDerivAt.comp z.1 (axial_action_derivative g z.2 z.1)).unique
    (db.1.hasFDerivAt.congr_of_eventuallyEq eq)
  exact fun v=>DFunLike.congr_fun de v

end
end Ericksen.Plane.Dilation
