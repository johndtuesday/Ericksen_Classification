import Ericksen.PairedQuadraticLatitude

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame
open scoped ContDiff
noncomputable section

/-- A regular solution of the forced spherical pressure equation through
either scalar pole is an even quadratic on a neighborhood of the pole.
The weighted Wronskian vanishes there. No deformation at the pole is
assumed, and C² of the scalar continuation suffices. -/
theorem regular_pole_quadratic {M : ℝ→ℝ} {e B : ℝ} (pole : e^2=1) (sm : ContDiffAt ℝ 2 M e)
    (eq : angularNormOperator M =ᶠ[𝓝 e] fun _=>B) :
    ∃ α δ : ℝ,M =ᶠ[𝓝 e] fun t=>α+δ*t^2 := by
  let f:=fun t=>M t-B/6
  let q:=fun t : ℝ=>3*t^2-1
  let W:=fun t=>(1-t^2)*(f t*(6*t)-q t*deriv M t)
  have dq (t : ℝ) : HasDerivAt q (6*t) t := by
    convert (((hasDerivAt_pow 2 t).const_mul 3).sub_const 1) using 1;ring
  have dw : ∀ᶠ t in 𝓝 e,HasDerivAt W 0 t := by
    filter_upwards [sm.eventually (by decide),eq] with t m h
    have d:=m.differentiableAt (by decide)
    have dd : DifferentiableAt ℝ (deriv M) t :=
      ((m.fderiv_right (m:=1) (by decide)).clm_apply (contDiffAt_const (c:=(1:ℝ)))).differentiableAt le_rfl
    have der:=((hasDerivAt_const t 1).sub (hasDerivAt_pow 2 t)).mul
      (((d.hasDerivAt.sub_const (B/6)).mul ((hasDerivAt_id t).const_mul 6)).sub ((dq t).mul dd.hasDerivAt))
    apply der.congr_deriv
    rw [spherical_pressure_expanded m] at h
    dsimp [q];linear_combination -(3*t^2-1)*h
  obtain ⟨r,pr,all⟩:=Metric.mem_nhds_iff.mp dw
  have zero : W =ᶠ[𝓝 e] fun _=>0 := by
    filter_upwards [Metric.ball_mem_nhds e pr] with t ht
    have h:=Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball e r).isPreconnected
      (f:=W) (fun u hu=>(all hu).differentiableAt.differentiableWithinAt)
      (fun u hu=>(all hu).deriv) ht (Metric.mem_ball_self pr)
    simpa [W,pole] using h
  have qe : q e≠0 := by dsimp [q];rw [pole];norm_num
  have nonzero:= (dq e).continuousAt.eventually_ne qe
  have flat : ∀ᶠ t in 𝓝 e,HasDerivAt (fun u=>f u/q u) 0 t := by
    filter_upwards [sm.eventually (by decide),zero,nonzero,eq.eventually_nhds] with t m h nq heq
    have cross : f t*(6*t)-q t*deriv M t=0 := by
      by_cases h1 : 1-t^2=0
      · have Bval:=heq.self_of_nhds
        rw [spherical_pressure_expanded m] at Bval
        dsimp [f,q];linear_combination t*Bval+(deriv M t-t*deriv (deriv M) t)*h1
      · exact (mul_eq_zero.mp h).resolve_left h1
    apply (((m.differentiableAt (by decide)).hasDerivAt.sub_const (B/6)).div (dq t) nq).congr_deriv
    change (deriv M t*q t-f t*(6*t))/q t^2=0
    rw [div_eq_zero_iff];left;linear_combination -cross
  obtain ⟨s,ps,on⟩:=Metric.mem_nhds_iff.mp flat
  let a:=f e/q e
  refine ⟨B/6-a,3*a,?_⟩
  filter_upwards [Metric.ball_mem_nhds e ps,nonzero] with t ht nt
  have h:=Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball e s).isPreconnected
    (f:=fun u=>f u/q u) (fun u hu=>(on hu).differentiableAt.differentiableWithinAt)
    (fun u hu=>(on hu).deriv) ht (Metric.mem_ball_self ps)
  have v : f t=a*q t := (div_eq_iff nt).mp h
  dsimp only [f,q] at v;linear_combination v

end
end Ericksen.Variable
