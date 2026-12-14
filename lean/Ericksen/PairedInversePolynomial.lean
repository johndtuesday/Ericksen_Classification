import Ericksen.PairedQuadraticLatitude

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame
open scoped ContDiff
noncomputable section

/-- A constant forced spherical pressure operator removes the odd
coefficient of every quadratic profile, locally at any interior mark. -/
theorem forced_quadratic_even {N : ℝ→ℝ} {a b c x A : ℝ}
    (form : N =ᶠ[𝓝 x] fun t=>a+b*t+c*t^2) (eq : angularNormOperator N =ᶠ[𝓝 x] fun _=>A) :
    b=0 := by
  let q:=fun t : ℝ=>a+b*t+c*t^2
  have dq (t : ℝ) : HasDerivAt q (b+2*c*t) t := by
    convert ((((hasDerivAt_id t).const_mul b).const_add a).add ((hasDerivAt_pow 2 t).const_mul c)) using 1;ring
  have d1 : deriv q=fun t=>b+2*c*t := funext fun t=>(dq t).deriv
  have d2 (t : ℝ) : deriv (deriv q) t=2*c := by
    rw [d1];simpa using ((((hasDerivAt_id t).const_mul (2*c)).const_add b).deriv)
  have val : (fun t : ℝ=>6*a+2*c+4*b*t) =ᶠ[𝓝 x] fun _=>A := by
    filter_upwards [form.eventually_nhds,eq] with t h op
    have jet : deriv N =ᶠ[𝓝 t] deriv q := h.eventually_nhds.mono fun z v=>(show N =ᶠ[𝓝 z] q from v).deriv_eq
    have m : ContDiffAt ℝ 2 N t := (show ContDiffAt ℝ 2 q t by exact (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)).add (contDiffAt_const.mul (contDiffAt_id.pow 2))).congr_of_eventuallyEq h
    rw [spherical_pressure_expanded m,h.self_of_nhds,jet.self_of_nhds,jet.deriv_eq,d2,d1] at op
    dsimp [q] at op;linear_combination op
  have same:=((((hasDerivAt_id x).const_mul (4*b)).const_add (6*a+2*c)).unique
    ((hasDerivAt_const x A).congr_of_eventuallyEq val))
  linarith

/-- A quadratic reciprocal profile forces a quadratic forward norm.
The signed volume equation yields an affine primitive y*sqrt(N). The
forward pressure equation excludes the degenerate zero intercept and
then removes the linear coefficient. -/
theorem forward_of_inverse_quadratic {N y : ℝ→ℝ} {x κ A α δ : ℝ}
    (k : κ≠0) (pos : 0<N x) (sm : ContDiffAt ℝ 2 N x)
    (vol : ∀ᶠ t in 𝓝 x,HasDerivAt y (κ/(Real.sqrt (N t))^3) t)
    (recip : (fun t=>(N t)⁻¹) =ᶠ[𝓝 x] fun t=>α+δ*(y t)^2)
    (eq : angularNormOperator N =ᶠ[𝓝 x] fun _=>A) :
    α≠0 ∧ ∃ μ b : ℝ,N =ᶠ[𝓝 x] fun t=>μ+b*t^2 := by
  have good:=sm.continuousAt.eventually (Ioi_mem_nhds pos)
  let w:=fun t=>y t*Real.sqrt (N t)
  have jets : ∀ᶠ t in 𝓝 x,deriv N t= -2*δ*κ*w t ∧ HasDerivAt w (κ*α) t := by
    filter_upwards [vol,good,sm.eventually (by decide),recip.eventually_nhds] with t dy hp m law
    have d:=(m.differentiableAt (by decide)).hasDerivAt
    have h:=(d.inv hp.ne').unique ((((dy.pow 2).const_mul δ).const_add α).congr_of_eventuallyEq law)
    let R:=Real.sqrt (N t)
    have nz : R≠0 := (Real.sqrt_pos.mpr hp).ne'
    have sq : R^2=N t := Real.sq_sqrt hp.le
    have observed : α+δ*(y t)^2=(R^2)⁻¹ := sq.symm ▸ law.self_of_nhds.symm
    change -(deriv N t)/(N t)^2=δ*((2:ℕ)*(y t)^(2-1)*(κ/R^3)) at h
    rw [←sq] at h
    field_simp [nz] at h observed
    have n : deriv N t= -2*δ*κ*(y t*R) := by
      apply mul_right_cancel₀ (b:=R^3) (pow_ne_zero _ nz);linear_combination -h
    refine ⟨n,(dy.mul (d.sqrt hp.ne')).congr_deriv ?_⟩
    change κ/R^3*R+y t*(deriv N t/(2*R))=κ*α
    rw [n];field_simp [nz]
    linear_combination -2*κ*R^2*observed
  obtain ⟨r,pr,on⟩:=Metric.mem_nhds_iff.mp (jets.mono fun _ h=>h.2)
  have linear := Metric.isOpen_ball.exists_eq_add_of_deriv_eq (convex_ball x r).isPreconnected
    (f:=w) (g:=fun t=>κ*α*t) (fun t ht=>(on ht).differentiableAt.differentiableWithinAt)
    (fun t _=>((hasDerivAt_id t).const_mul (κ*α)).differentiableAt.differentiableWithinAt)
    (fun t ht=>by rw [(on ht).deriv];simpa using (((hasDerivAt_id t).const_mul (κ*α)).deriv.symm))
  obtain ⟨c,lin⟩:=linear
  have wlin : w =ᶠ[𝓝 x] fun t=>κ*α*t+c := Filter.mem_of_superset (Metric.ball_mem_nhds x pr) lin
  have idn : ∀ᶠ t in 𝓝 x,1=α*N t+δ*(κ*α*t+c)^2 := by
    filter_upwards [good,recip,wlin] with t hp h v
    have h':=inv_mul_cancel₀ hp.ne'
    rw [h] at h'
    rw [←v];dsimp [w];rw [mul_pow,Real.sq_sqrt hp.le];linear_combination -h'
  have nz : α≠0 := by
    intro zero
    have fix : ∀ᶠ t in 𝓝 x,HasDerivAt N (-2*δ*κ*c) t := by
      filter_upwards [sm.eventually (by decide),jets,wlin] with t m j v
      simpa only [j.1,v,zero,mul_zero,zero_mul,zero_add] using (m.differentiableAt (by decide)).hasDerivAt
    obtain ⟨s,ps,der⟩:=Metric.mem_nhds_iff.mp fix
    let u:=-2*δ*κ*c
    obtain ⟨a,h⟩:=Metric.isOpen_ball.exists_eq_add_of_deriv_eq (convex_ball x s).isPreconnected
      (f:=N) (g:=fun t=>u*t) (fun t ht=>(der ht).differentiableAt.differentiableWithinAt)
      (fun t _=>((hasDerivAt_id t).const_mul u).differentiableAt.differentiableWithinAt)
      (fun t ht=>by rw [(der ht).deriv];simpa [u] using (((hasDerivAt_id t).const_mul u).deriv.symm))
    have slope : u=0 := forced_quadratic_even (a:=a) (c:=0)
      (Filter.mem_of_superset (Metric.ball_mem_nhds x ps) fun t ht=>by simpa [add_comm] using h ht) eq
    have ic:=idn.self_of_nhds
    simp [zero] at ic
    dsimp [u] at slope
    rcases mul_eq_zero.mp slope with hl|hc
    · rcases mul_eq_zero.mp hl with hd|hk
      · simp at hd; simp [hd] at ic
      · exact k hk
    · simp [hc] at ic
  let a:=(1-δ*c^2)/α
  let u:= -2*δ*κ*c
  let b:= -δ*κ^2*α
  have form : N =ᶠ[𝓝 x] fun t=>a+u*t+b*t^2 := by
    filter_upwards [idn] with t h
    dsimp [a,u,b];field_simp [nz];linear_combination -h
  have even:=forced_quadratic_even form eq
  simpa [even] using (show α≠0 ∧ ∃ μ γ : ℝ,N =ᶠ[𝓝 x] fun t=>μ+u*t+γ*t^2 from ⟨nz,a,b,form⟩)

end
end Ericksen.Variable
