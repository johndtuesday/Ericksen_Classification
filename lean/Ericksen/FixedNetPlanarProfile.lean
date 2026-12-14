import Ericksen.FixedNetPlaneEquations
import Ericksen.NullCurvatureSlices
import Ericksen.PlaneReciprocal
namespace Ericksen.OneTwist
open Set Filter Topology Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane Ericksen.Compatibility
noncomputable section

/-- One-variable second jets on the two transverse lines through the same physical chart point. -/
theorem net_transverse_second_jets {g : V → ℝ} {t x y : ℝ} (an : AnalyticAt ℝ g ![t,x,y]) :
    HasDerivAt (deriv (fun s=>g ![t,s,y])) (pd 1 (pd 1 g) ![t,x,y]) x ∧
    HasDerivAt (deriv (fun s=>g ![t,x,s])) (pd 2 (pd 2 g) ![t,x,y]) y := by
  have lines:=null_spatial_lines t x y
  exact ⟨(null_triple_slice_jets (null_partial_analytic an 1)).2.1.congr_of_eventuallyEq
    ((lines.1.tendsto.eventually an.eventually_analyticAt).mono fun _ h=>(null_triple_slice_jets h).2.1.deriv),
    (null_triple_slice_jets (null_partial_analytic an 2)).2.2.congr_of_eventuallyEq
    ((lines.2.tendsto.eventually an.eventually_analyticAt).mono fun _ h=>(null_triple_slice_jets h).2.2.deriv)⟩

/-- A positive analytic coefficient with zero axial derivative and the two pure
reciprocal Hessian equations has one positive affine quotient on a three-dimensional germ. -/
theorem net_planar_quotient {w : V → ℝ} {p : V} (an : AnalyticAt ℝ w p) (positive : 0<w p)
    (law : ∀ᶠ z in 𝓝 p,pd 0 w z=0 ∧ pd 1 (pd 1 w) z=0 ∧ pd 2 (pd 2 (fun y=>(w y)⁻¹)) z=0) :
    ∃ a b c d : ℝ,∀ᶠ z in 𝓝 p,0<a*z 1+b ∧ 0<c*z 2+d ∧ w z=(a*z 1+b)/(c*z 2+d) := by
  have near:=law.and (an.eventually_analyticAt.and (an.continuousAt.tendsto.eventually (lt_mem_nhds positive)))
  obtain ⟨r,hr,ball⟩:=Metric.mem_nhds_iff.mp near
  let B:=fun i : Fin 3=>Metric.ball (p i) r
  have mark (i : Fin 3) : p i∈B i:=Metric.mem_ball_self hr
  have incl {t x y : ℝ} (ht : t∈B 0) (hx : x∈B 1) (hy : y∈B 2) : (![t,x,y] : V)∈Metric.ball p r := by
    apply (dist_pi_lt_iff hr).mpr;intro i;fin_cases i
    exact ht
    exact hx
    exact hy
  let W:=fun x y : ℝ=>w ![p 0,x,y]
  obtain ⟨a,b,c,d,den,quot⟩:=reciprocal_flat_rectangle W Metric.isOpen_ball Metric.isOpen_ball
    (convex_ball _ _) (convex_ball _ _) (mark 1) (mark 2)
    (fun x hx y hy=>(ball (incl (mark 0) hx hy)).2.2)
    (fun y hy x hx=>by
      have st:=ball (incl (mark 0) hx hy)
      have h:=(net_transverse_second_jets st.2.1).1
      exact ⟨(null_triple_slice_jets st.2.1).2.1.differentiableAt,h.differentiableAt,h.deriv.trans st.1.2.1⟩)
    (fun x hx y hy=>by
      have st:=ball (incl (mark 0) hx hy)
      have inv:=st.2.1.inv st.2.2.ne'
      have h:=(net_transverse_second_jets inv).2
      exact ⟨(null_triple_slice_jets inv).2.2.differentiableAt,h.differentiableAt,h.deriv.trans st.1.2.2⟩)
  refine ⟨a,b,c,d,?_⟩
  filter_upwards [Metric.ball_mem_nhds p hr] with z hz
  have coord:= (dist_pi_lt_iff hr).mp hz
  have flat (s : ℝ) (hs : s∈B 0) :=ball (incl hs (coord 1) (coord 2))
  have point : (![z 0,z 1,z 2] : V)=z := by ext i;fin_cases i <;> rfl
  obtain ⟨k,hk⟩:=Metric.isOpen_ball.exists_is_const_of_deriv_eq_zero (convex_ball (p 0) r).isPreconnected
    (f:=fun s : ℝ=>w ![s,z 1,z 2])
    (fun s hs=>(null_triple_slice_jets (flat s hs).2.1).1.differentiableAt.differentiableWithinAt)
    (fun s hs=>(null_triple_slice_jets (flat s hs).2.1).1.deriv.trans (flat s hs).1.1)
  have eq : w z=W (z 1) (z 2):=by
    calc w z=w ![z 0,z 1,z 2] :=congrArg w point.symm
         _ = k :=hk _ (coord 0)
         _ = _ :=(hk _ (mark 0)).symm
  have q:=eq.trans (quot _ (coord 1) _ (coord 2))
  have dp:=den _ (coord 2)
  exact ⟨(div_pos_iff_of_pos_right dp).mp (q ▸ (ball hz).2.2),dp,q⟩

/-- On the actual relabeled principal net the positive squared transverse inverse
length has an affine quotient independent of the axial coordinate. Constant slopes are allowed. -/
theorem fixed_net_planar_profile {d : V} {f : BasedFrame d} {F J : Chart} {L : Fin 3 → V → ℝ}
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (net : physicalPrincipalNet f F J L)
    (four : netFourZero L F.base.coords) (an : AnalyticAt ℝ (L 1) F.base.coords) :
    ∃ a b c e : ℝ,∀ᶠ z in 𝓝 F.base.coords,0<a*z 1+b ∧ 0<c*z 2+e ∧
      Real.exp (-2*L 1 z)=(a*z 1+b)/(c*z 2+e) := by
  apply net_planar_quotient ((analyticAt_const.mul an).rexp) (Real.exp_pos _)
  filter_upwards [fixed_net_plane_equations pos inj net four,fixed_net_axial_rates net four,net.2.2.2] with z pde rates st
  refine ⟨?_,pde⟩
  have chain:=(((st.1 1).differentiableAt (by decide)).hasFDerivAt.const_mul (-2:ℝ)).exp
  change fderiv ℝ (fun x=>Real.exp (-2*L 1 x)) z (basisVector 0)=0
  rw [chain.fderiv]
  change Real.exp _*(-2*pd 0 (L 1) z)=0
  rw [(rates 1).2];ring
end
end Ericksen.OneTwist
