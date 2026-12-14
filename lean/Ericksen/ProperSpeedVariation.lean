import Ericksen.ProperZoomVelocities
import Ericksen.PhaseSpeed

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes ScrewExterior


/-- Squared Cartesian speed of a proper field at an actual position. -/
def properSpeedSq (Y : Generator 1) (z : V) := dot (Y.field z) (Y.field z)

/-- Exact first difference of squared speed, including its quadratic remainder. -/
theorem proper_speed_difference (Y : Generator 1) (p x : V) {δ : ℝ} (nz : δ≠0) :
    (properSpeedSq Y (p+δ • x)-properSpeedSq Y p)/δ =
      2*dot (Y.field p) (properIncrement Y x)+δ*dot (properIncrement Y x) (properIncrement Y x) := by
  simp only [properSpeedSq,proper_zoom_velocity,dot,Fin.sum_univ_three,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  field_simp;ring

private theorem dot_limit {u v : ℕ → V} {s t : V} (h : Tendsto u atTop (𝓝 s)) (k : Tendsto v atTop (𝓝 t)) :
    Tendsto (fun n=>dot (u n) (v n)) atTop (𝓝 (dot s t)) :=
  tendsto_finset_sum _ (fun i _=>(tendsto_pi_nhds.mp h i).mul (tendsto_pi_nhds.mp k i))

/-- Converging finite displacements and unscaled marked velocities determine
the limit of the centered squared-speed difference divided by the zoom scale. -/
theorem proper_speed_difference_limit (Y : Generator 1) (p x : ℕ → V) (δ : ℕ → ℝ) (u w : V)
    (nz : ∀ᶠ n in atTop,δ n≠0) (small : Tendsto δ atTop (𝓝 0))
    (base : Tendsto (fun n=>Y.field (p n)) atTop (𝓝 u)) (disp : Tendsto x atTop (𝓝 w)) :
    Tendsto (fun n=>(properSpeedSq Y (p n+δ n • x n)-properSpeedSq Y (p n))/δ n)
      atTop (𝓝 (2*dot u (properIncrement Y w))) := by
  have inc := (properIncrement Y).continuous.continuousAt.tendsto.comp disp
  apply (tendsto_congr' (nz.mono (fun n hn=>proper_speed_difference Y (p n) (x n) hn))).mpr
  simpa using ((dot_limit base inc).const_mul 2).add (small.mul (dot_limit inc inc))

/-- The first difference of the ratio of the two actual squared speeds.
Only the material limiting speed must be nonzero. The two displacement
sequences may depend on a common developed transverse label. -/
theorem proper_speed_quotient_limit (Y D : Generator 1) (p q x z : ℕ → V) (δ : ℕ → ℝ) (u v w t : V)
    (nz : ∀ᶠ n in atTop,δ n≠0) (small : Tendsto δ atTop (𝓝 0)) (nu : u≠0)
    (cu : Tendsto (fun n=>Y.field (p n)) atTop (𝓝 u)) (cv : Tendsto (fun n=>D.field (q n)) atTop (𝓝 v))
    (cx : Tendsto x atTop (𝓝 w)) (cz : Tendsto z atTop (𝓝 t)) :
    Tendsto (fun n=>(properSpeedSq D (q n+δ n • z n)/properSpeedSq Y (p n+δ n • x n)-
      properSpeedSq D (q n)/properSpeedSq Y (p n))/δ n) atTop
      (𝓝 ((2*dot v (properIncrement D t)-(dot v v/dot u u)*(2*dot u (properIncrement Y w)))/dot u u)) := by
  have uu : dot u u≠0:=fun h=>nu (dotProduct_self_eq_zero.mp h)
  have src:=proper_speed_difference_limit Y p x δ u w nz small cu cx
  have dst:=proper_speed_difference_limit D q z δ v t nz small cv cz
  have bumped : Tendsto (fun n=>Y.field (p n+δ n • x n)) atTop (𝓝 u):=by
    simp only [proper_zoom_velocity]
    simpa using cu.add (small.smul ((properIncrement Y).continuous.continuousAt.tendsto.comp cx))
  have den:=dot_limit bumped bumped
  have den0:=dot_limit cu cu
  have lim:=(dst.sub (((dot_limit cv cv).div den0 uu).mul src)).div den uu
  apply (tendsto_congr' _).mpr lim
  filter_upwards [nz,den.eventually_ne uu,den0.eventually_ne uu] with n e f g
  dsimp only [Pi.sub_apply,Pi.mul_apply,Pi.div_apply,Function.comp_apply,properSpeedSq] at * 
  field_simp [f,g,e]; ring

end
end Ericksen.Plane.Dilation
