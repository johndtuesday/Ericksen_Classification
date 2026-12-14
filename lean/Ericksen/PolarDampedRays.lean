import Ericksen.PolarIntegratedAngle

namespace Ericksen.Plane.Dilation
noncomputable section
open Filter Set Topology Local Cartesian Phase Frame

/-- A bounded scalar reading on an entire past ray satisfies the one-sided
resolvent estimate if its derivative plus k times the reading is bounded above. -/
theorem pole_damped_ray_upper {v dv : ℝ → ℝ} {L k M R : ℝ} (pk : 0<k)
    (reg : ∀ t,t≤L → HasDerivAt v (dv t) t) (bounded : ∀ t,t≤L → |v t|≤M)
    (ode : ∀ t,t≤L → dv t+k*v t≤R) : v L≤R/k := by
  let f (t : ℝ) := Real.exp (k*t)*(v t-R/k)
  let g (t : ℝ) := Real.exp (k*t)*(dv t+k*v t-R)
  have dg (t : ℝ) (ht : t≤L) : HasDerivAt f (g t) t := by
    convert (((hasDerivAt_id' t).const_mul k).exp.mul ((reg t ht).sub_const (R/k))) using 1
    dsimp [g];field_simp;ring
  have mono : AntitoneOn f (Iic L) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Iic L)
      (fun t ht => (dg t ht).continuousAt.continuousWithinAt)
      (fun t ht => (dg t (show t∈Iic L from interior_subset ht)).hasDerivWithinAt)
    intro t ht
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr (ode t (show t∈Iic L from interior_subset ht)))
  have decay : Tendsto f atBot (𝓝 0) := by
    apply (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot pk)).zero_mul_isBoundedUnder_le
    apply isBoundedUnder_of_eventually_le
    filter_upwards [eventually_le_atBot L] with t ht
    exact (abs_sub (v t) (R/k)).trans (add_le_add_right (bounded t ht) _)
  have neg : f L≤0 := ge_of_tendsto decay ((eventually_le_atBot L).mono fun t ht => mono ht (mem_Iic.mpr le_rfl) ht)
  by_contra! h
  exact (not_lt_of_ge neg) (mul_pos (Real.exp_pos _) (sub_pos.mpr h))

/-- The full absolute residual bound gives |v(L)| ≤ R/k. The homogeneous
solution growing toward minus infinity is excluded by boundedness on that ray. -/
theorem pole_damped_ray_bound {v dv : ℝ → ℝ} {L k M R : ℝ} (pk : 0<k)
    (reg : ∀ t,t≤L → HasDerivAt v (dv t) t) (bounded : ∀ t,t≤L → |v t|≤M)
    (ode : ∀ t,t≤L → |dv t+k*v t|≤R) : |v L|≤R/k := by
  apply abs_le.mpr
  constructor
  · have h:=pole_damped_ray_upper (v:=fun t => -v t) (dv:=fun t => -dv t) pk
      (fun t ht => (reg t ht).neg) (fun t ht => by simpa using bounded t ht)
      (R:=R) (fun t ht => by change -dv t+k*(-v t)≤R;rw [mul_neg];linarith [(abs_le.mp (ode t ht)).1])
    linarith
  · exact pole_damped_ray_upper pk reg bounded (fun t ht => (abs_le.mp (ode t ht)).2)

/-- The radial derivative at a fixed lifted angle is its first column. -/
theorem pole_radial_ray_current {f : P → ℝ} {t θ : ℝ} (df : DifferentiableAt ℝ f ![t,θ]) :
    HasDerivAt (fun s => f ![s,θ]) (dir (basisVector 0) f ![t,θ]) t := by
  apply df.hasFDerivAt.comp_hasDerivAt
  apply hasDerivAt_pi.mpr;intro j;fin_cases j
  · simpa [basisVector] using hasDerivAt_id t
  · simpa [basisVector] using hasDerivAt_const t θ

/-- On the descending diagonal the real longitude changes with speed minus one.
The derivative is the difference of the radial and angular columns. -/
theorem pole_diagonal_ray_current {f : P → ℝ} {t s : ℝ} (df : DifferentiableAt ℝ f ![t,s-t]) :
    HasDerivAt (fun r => f ![r,s-r]) (dir (basisVector 0) f ![t,s-t]-dir (basisVector 1) f ![t,s-t]) t := by
  have path : HasDerivAt (fun r => (![r,s-r]:P)) (basisVector 0-basisVector 1) t := by
    apply hasDerivAt_pi.mpr;intro j;fin_cases j
    · simpa [basisVector] using hasDerivAt_id t
    · simpa [basisVector] using (hasDerivAt_const t s).sub (hasDerivAt_id t)
  simpa only [map_sub,dir] using df.hasFDerivAt.comp_hasDerivAt t path
end
end Ericksen.Plane.Dilation
