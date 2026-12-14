import Ericksen.MatchedPolarRulers
import Ericksen.NoExhaustingPolarZoom

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- Source strain sampled using the unwrapped label facing t at every point. On
each physical quarter-ball this reads coherent germs of actual placements. -/
def polarBallStrain {d c q U ω S} (g : DevelopedPolarFamily d c q U ω S) (t : ℝ) (y : V) : Mat :=
  inverseStrain (placed (g.frame (polarBallLabel t y)).chart) y

/-- The sampled strain agrees as a Cartesian germ with the representative at
each point of the open quarter-ball, including across changes of representatives. -/
theorem polar_ball_strain_germ {d c q U ω S} (g : DevelopedPolarFamily d c q U ω S)
    (u t s : ℝ) (pu : 0<u) {y : V} (hy : y∈ball (cyl u t s) (u/4)) :
    polarBallStrain g t =ᶠ[𝓝 y] inverseStrain (placed (g.frame (polarBallLabel t y)).chart) := by
  have lift:=(polar_quarter_ball_lift u t s pu).2
  filter_upwards [isOpen_ball.mem_nhds hy,(lift y (ball_subset_closedBall hy)).1.eventually (g.coherent (polarBallLabel t y))] with z hz ag
  rw [(lift z (ball_subset_closedBall hz)).2] at ag
  have eq:=ag.fderiv_eq (𝕜:=ℝ)
  unfold polarBallStrain inverseStrain
  unfold jac
  rw [eq]

/-- Reading the physical tensor at a translated and rescaled point gives the
scaled chart germ at that point, for any fixed real rescaling. -/
theorem polar_rescaled_strain_germ {d c q U ω S} (g : DevelopedPolarFamily d c q U ω S)
    (u t s : ℝ) (pu : 0<u) (z v : V) (δ : ℝ) (hy : z+δ • v∈ball (cyl u t s) (u/4)) :
    (fun a=>polarBallStrain g t (z+δ • (v+a))) =ᶠ[𝓝 (0:V)] fun a=>
      inverseStrain (placed (g.frame (polarBallLabel t (z+δ • v))).chart) ((z+δ • v)+δ • a) := by
  have con : Continuous (fun a : V=>z+δ • (v+a)):=by fun_prop
  have atv : Tendsto (fun a : V=>z+δ • (v+a)) (𝓝 0) (𝓝 (z+δ • v)):=by simpa using (con.continuousAt (x:=0)).tendsto
  filter_upwards [atv.eventually (polar_ball_strain_germ g u t s pu hy)] with a eq
  simpa only [smul_add,add_assoc] using eq

/-- All quarter-balls above either signed compact axial slab fit in one compact
set disjoint from the origin, uniformly over the lifted angle and radius. -/
theorem polar_quarter_compact_band (l H : ℝ) (pl : 0<l) (ord : l≤H) :
    ∃ K : Set V,IsCompact K ∧ (0:V)∉K ∧ ∀ u t s : ℝ,0<u → u≤min 1 l → |s|∈Icc l H →
      closedBall (cyl u t s) (u/4)⊆K := by
  let K:=closedBall (0:V) (H+3) ∩ {v : V | l/2≤|v 2|}
  refine ⟨K,(isCompact_closedBall ..).inter_right (isClosed_le continuous_const (continuous_apply 2).abs),?_,?_⟩
  · intro h;have z:=h.2;change l/2≤|(0:ℝ)| at z;rw [abs_zero] at z;linarith
  intro u t s pu us sh z hz
  have u1:=le_trans us (min_le_left ..)
  have ul:=le_trans us (min_le_right ..)
  have ctr : ‖cyl u t s‖≤H+1:=by
    apply (pi_norm_le_iff_of_nonneg (by linarith : 0≤H+1)).mpr
    intro j;fin_cases j
    · change |u*Real.cos t|≤_;rw [abs_mul,abs_of_pos pu];linarith [mul_le_of_le_one_right pu.le (Real.abs_cos_le_one t)]
    · change |u*Real.sin t|≤_;rw [abs_mul,abs_of_pos pu];linarith [mul_le_of_le_one_right pu.le (Real.abs_sin_le_one t)]
    · exact sh.2.trans (by linarith)
  have dif : |z 2-s|≤u/4:=by
    have b:=dist_le_pi_dist z (cyl u t s) 2
    exact (show |z 2-s|≤dist z (cyl u t s) by simpa only [Real.dist_eq] using b).trans hz
  constructor
  · apply (dist_triangle z (cyl u t s) 0).trans
    rw [dist_zero_right];linarith [show dist z (cyl u t s)≤u/4 from hz]
  · change l/2≤|z 2|
    have b:=abs_sub_abs_le_abs_sub s (z 2)
    rw [abs_sub_comm s] at b
    linarith [sh.1]

end
end Ericksen.Plane.Dilation
