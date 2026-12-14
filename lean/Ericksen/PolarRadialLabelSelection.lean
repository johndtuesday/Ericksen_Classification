import Ericksen.PolarRadialProjection
namespace Ericksen.Plane.Dilation
noncomputable section
open Filter Set Topology Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- On the signed unit-height ray the quadratic error yields convergence to
the specified angle limit. This comparison uses a single fixed angular label. -/
theorem pole_angle_ray_limit {F : P → ℂ} {v : ℂ} {C b : ℝ}
    (estimate : ∀ l : ℝ,l<b → ‖F ![l,0]-v‖≤C*Real.exp (2*l)) :
    Tendsto (fun l : ℝ => F ![l,0]) atBot (𝓝 v) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ((eventually_lt_atBot b).mono estimate)
  simpa using (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot (by norm_num : (0:ℝ)<2))).const_mul C

/-- The limiting doubled angles of the two distinct transverse lines are
antipodal. Their limiting unoriented horizontal lines are perpendicular. -/
theorem pole_transverse_limits_antipodal {d c q U w S e i s δ B j k} (g : DevelopedPolarFamily d c q U w S)
    (pos : ∀ j,0<d j) (inj : Function.Injective d) (H : PoleMatchedDevelopment g) (iso : PoleIsolatedLabel g e i s δ B)
    (pole : e=0 ∨ e=Real.pi) (ij : i≠j) (ik : i≠k) (jk : j≠k) {v w' : ℂ}
    (vj : Tendsto (fun l : ℝ => poleFixedAngle g (Real.cos e) j ![l,0]) atBot (𝓝 v))
    (vk : Tendsto (fun l : ℝ => poleFixedAngle g (Real.cos e) k ![l,0]) atBot (𝓝 w')) : v+w'=0 := by
  obtain ⟨C,_,comp⟩:=pole_relative_complementarity g pos inj H iso
  have side : 0<Real.cos e*Real.cos e := by rcases pole with rfl|rfl <;> simp
  have ht : |Real.cos e|=1 := by rcases pole with rfl|rfl <;> simp
  have zero : Tendsto (fun l : ℝ => poleFixedAngle g (Real.cos e) j ![l,0]+poleFixedAngle g (Real.cos e) k ![l,0]) atBot (𝓝 0) := by
    have target : Tendsto (fun l : ℝ => C*(Real.exp l)^2) atBot (𝓝 0) := by simpa using (Real.tendsto_exp_atBot.pow 2).const_mul C
    apply squeeze_zero_norm' _ target
    · filter_upwards [Real.tendsto_exp_atBot.eventually (Iio_mem_nhds iso.width)] with l hl
      simpa [ht] using comp (Real.cos e) side ![l,0] (by simpa [ht] using hl.le) j k ij ik jk
  exact tendsto_nhds_unique (vj.add vk) zero

/-- A single transverse physical label has a uniformly nonzero actual
radial director component on a relative-radius cap, independently of chart sign. -/
def PoleRadialLine {d c q U w S} (g : DevelopedPolarFamily d c q U w S) (e : ℝ) (j : Fin 3) : Prop :=
  ∃ a : ℝ,∀ h : ℝ,0<Real.cos e*h → ∀ p : P,p 0-Real.log |h|<a →
    let f:=g.frame ![p 0,p 1,h]
    1/3≤|dot (tubeRadialUnit (p 1)) (poleDirector f j f.chart.base.coords)|

/-- A limiting squared-line angle in the closed right half-plane puts the
square of the limiting normalized radial component at or above one half.
The quantitative estimate gives an actual radial component of magnitude
at least one third throughout a smaller relative-radius cap. -/
theorem pole_radial_line_of_limit {d c q U w S e i s δ B j b C} (g : DevelopedPolarFamily d c q U w S)
    (pos : ∀ j,0<d j) (inj : Function.Injective d) (H : PoleMatchedDevelopment g) (iso : PoleIsolatedLabel g e i s δ B)
    (hj : j≠i) {v : ℂ} (radial : 0≤v.re)
    (err : ∀ h : ℝ,0<Real.cos e*h → ∀ p : P,p 0-Real.log |h|<b →
      ‖poleFixedAngle g h j p-v‖≤C*Real.exp (2*(p 0-Real.log |h|))) : PoleRadialLine g e j := by
  obtain ⟨t,pt,floor⟩:=pole_relative_length_floor g pos inj H iso
  have small : Tendsto (fun l : ℝ => C*Real.exp (2*l)) atBot (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot (by norm_num : (0:ℝ)<2))).const_mul C
  obtain ⟨a,tail⟩:=eventually_atBot.mp ((small.eventually (Iio_mem_nhds (by norm_num : (0:ℝ)<1/2))).and
    (Real.tendsto_exp_atBot.eventually (Iio_mem_nhds pt)))
  refine ⟨min a b,?_⟩
  intro h side p left
  let l:=p 0-Real.log |h|
  have bound:=tail l (left.le.trans (min_le_left ..))
  have nh : 0 < |h| := abs_pos.mpr (right_ne_zero_of_mul side.ne')
  have f:=floor h side p (by simpa only [l,Real.exp_sub,Real.exp_log nh] using bound.2.le) j hj
  let q:=poleFixedAngle g h j p
  have close : |q.re-v.re|≤1/2 := (Complex.abs_re_le_norm (q-v)).trans
    ((err h side p (left.trans_le (min_le_right ..))).trans bound.1.le)
  have half : 1/2≤1+q.re := by linarith [(abs_le.mp close).1]
  let D:=poleDirector (g.frame ![p 0,p 1,h]) j (g.frame ![p 0,p 1,h]).chart.base.coords
  let r:=dot (tubeRadialUnit (p 1)) D
  have id : 2*r^2=horizontalLengthSq D*(1+q.re):=pole_angle_radial_square g h j p
  have lower:=mul_le_mul f half (by norm_num : (0:ℝ)≤1/2) (by dsimp [D,horizontalLengthSq];positivity)
  change 1/3≤|r|
  apply le_of_not_gt;intro lt
  have m:=mul_pos (sub_pos.mpr lt) (show 0 < (1/3:ℝ)+|r| by positivity)
  change 3/4*(1/2:ℝ)≤horizontalLengthSq D*(1+q.re) at lower
  nlinarith only [id,lower,m,sq_abs r]

/-- The same physical transverse label works at every height and on every
angular sheet. Its limiting normalized squared radial component is at least
one half, and its actual radial component stays separated from zero. -/
theorem pole_physical_radial_selection {d c q U w S e i s δ B} (g : DevelopedPolarFamily d c q U w S)
    (pos : ∀ j,0<d j) (inj : Function.Injective d) (H : PoleMatchedDevelopment g) (pole : e=0 ∨ e=Real.pi)
    (iso : PoleIsolatedLabel g e i s δ B) (rates : PoleQuantitativeAngles g e i) :
    ∃ j,j≠i ∧ ∃ v : ℂ,‖v‖=1 ∧ 0≤v.re ∧
      Tendsto (fun l : ℝ => poleFixedAngle g (Real.cos e) j ![l,0]) atBot (𝓝 v) ∧ PoleRadialLine g e j := by
  obtain ⟨b,C,_,rate⟩:=rates
  obtain ⟨j,k,hj,hk,jk⟩ : ∃ j k : Fin 3,j≠i ∧ k≠i ∧ j≠k := by
    fin_cases i
    · exact ⟨1,2,by decide,by decide,by decide⟩
    · exact ⟨0,2,by decide,by decide,by decide⟩
    · exact ⟨0,1,by decide,by decide,by decide⟩
  obtain ⟨v,pv,rv⟩:=rate j hj
  obtain ⟨u,pu,ru⟩:=rate k hk
  have side : 0<Real.cos e*Real.cos e := by rcases pole with rfl|rfl <;> simp
  have ht : |Real.cos e|=1 := by rcases pole with rfl|rfl <;> simp
  have lv:=pole_angle_ray_limit (F:=poleFixedAngle g (Real.cos e) j) (v:=v) (C:=C/2) (b:=b)
    (fun l hl => by simpa [ht] using (rv (Real.cos e) side ![l,0] (by simpa [ht] using hl)).2)
  have lu:=pole_angle_ray_limit (F:=poleFixedAngle g (Real.cos e) k) (v:=u) (C:=C/2) (b:=b)
    (fun l hl => by simpa [ht] using (ru (Real.cos e) side ![l,0] (by simpa [ht] using hl)).2)
  by_cases ok : 0≤v.re
  · exact ⟨j,hj,v,pv,ok,lv,pole_radial_line_of_limit g pos inj H iso hj ok (fun h sh p hp => (rv h sh p hp).2)⟩
  · have pair:=pole_transverse_limits_antipodal g pos inj H iso pole hj.symm hk.symm jk lv lu
    have re:=congrArg Complex.re pair
    simp only [Complex.add_re,Complex.zero_re] at re
    have good : 0≤u.re := by linarith
    exact ⟨k,hk,u,pu,good,lu,pole_radial_line_of_limit g pos inj H iso hk good (fun h sh p hp => (ru h sh p hp).2)⟩
end
end Ericksen.Plane.Dilation
