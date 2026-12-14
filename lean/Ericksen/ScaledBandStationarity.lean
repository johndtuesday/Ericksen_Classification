import Ericksen.PitchedMeasuredGerm
import Ericksen.AxialBandRigidity
import Ericksen.UniformExteriorBand
import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local

/-- A scalar unit-time chord whose endpoints are close to one value
cannot sustain a large nearly constant velocity with clock speed at least one half. -/
theorem small_unit_chord_bounds_field (f v k : ℝ → ℝ) {ε a b : ℝ}
    (ends : |f 0-b|<ε ∧ |f 1-b|<ε)
    (flow : ∀ t∈Icc (0:ℝ) 1,HasDerivAt f (k t*v t) t)
    (speed : ∀ t∈Ioo (0:ℝ) 1,1/2≤k t ∧ |v t-a|<ε) : |a|<5*ε := by
  obtain ⟨c,inside,eq⟩ := exists_hasDerivAt_eq_slope f (fun t=>k t*v t) zero_lt_one
    (fun t ht=>(flow t ht).continuousAt.continuousWithinAt)
    (fun t ht=>flow t (Ioo_subset_Icc_self ht))
  rw [sub_zero,div_one] at eq
  obtain ⟨lower,close⟩ := speed c inside
  have diff := abs_sub_le (f 1) b (f 0)
  rw [abs_sub_comm b (f 0),←eq,abs_mul,abs_of_nonneg (by linarith : 0≤k c)] at diff
  have half := mul_le_mul_of_nonneg_right lower (abs_nonneg (v c))
  have tri := abs_sub_le a (v c) 0
  rw [sub_zero,sub_zero,abs_sub_comm a (v c)] at tri
  linarith [ends.1,ends.2]

private theorem near_field_coordinate {ι : Type*} [Fintype ι] {V : (ι → ℝ) → (ι → ℝ)}
    {o : ι → ℝ} (reg : ContinuousAt V o) (i : ι) {ε : ℝ} (pε : 0<ε) :
    {x | |x i-o i|<ε ∧ |V x i-V o i|<ε}∈𝓝 o := by
  have ev := (continuous_apply i : Continuous (fun x : ι → ℝ=>x i)).continuousAt (x:=o)
  have vf := (continuous_apply i).continuousAt.comp reg
  exact (ev.eventually (Metric.ball_mem_nhds _ pε)).and (vf.eventually (Metric.ball_mem_nhds _ pε))

/-- Convergence along just one positive radial ray forces its limit to
annihilate the continuous radial field in the inverse-radius equation. -/
theorem radial_limit_is_stationary {ι : Type*} [Fintype ι] (x : ℝ → ι → ℝ)
    (V : (ι → ℝ) → (ι → ℝ)) {o : ι → ℝ} (reg : ContinuousAt V o)
    (lim : Tendsto x atTop (𝓝 o)) (ode : ∀ᶠ r in atTop,HasDerivAt x (r⁻¹ • V (x r)) r) : V o=0 := by
  funext i
  by_contra bad
  change V o i≠0 at bad
  let ε := |V o i|/8
  have pe : 0<ε := div_pos (abs_pos.mpr bad) (by norm_num)
  obtain ⟨B,near⟩ := eventually_atTop.mp ((lim.eventually (near_field_coordinate reg i pe)).and ode)
  let R := max B 1
  have pr : 0<R := zero_lt_one.trans_le (le_max_right ..)
  let r := fun t : ℝ=>R*(1+t)
  have far {t : ℝ} (ht : 0≤t) : B≤r t := (le_max_left B 1).trans (by dsimp [r]; nlinarith)
  let f := fun t=>x (r t) i
  have field := small_unit_chord_bounds_field f (fun t=>V (x (r t)) i) (fun t=>R/(r t))
    (a:=V o i) (b:=o i) (ε:=ε)
    ⟨(near _ (far le_rfl)).1.1,(near _ (far zero_le_one)).1.1⟩ (by
      intro t ht
      have step : HasDerivAt r R t := by simpa [r] using (((hasDerivAt_id' t).const_add 1).const_mul R)
      have coord := (hasDerivAt_pi.mp (near _ (far ht.1)).2) i
      convert coord.comp t step using 1
      change R / r t * V (x (r t)) i = ((r t)⁻¹ * V (x (r t)) i)*R
      ring) (by
      intro t ht
      have pt : 0<r t := mul_pos pr (by linarith [ht.1])
      exact ⟨(le_div_iff₀ pt).mpr (by dsimp [r]; nlinarith [mul_lt_mul_of_pos_left ht.2 pr]),(near _ (far ht.1.le)).1.2⟩)
  dsimp [ε] at field
  linarith [abs_nonneg (V o i)]

/-- Uniform convergence over all real heights, with the inverse-radius
axial equation and a continuous field, forces the axial field to vanish
at the limit. The argument samples heights from zero to the moving radius. -/
theorem whole_height_limit_is_stationary {ι : Type*} [Fintype ι] (z : ℝ → ℝ → ι → ℝ)
    (Z : (ι → ℝ) → (ι → ℝ)) {o : ι → ℝ} (reg : ContinuousAt Z o)
    (lim : uniformRadialLimit univ z o) (ode : axialBandEquation univ z Z) : Z o=0 := by
  funext i
  by_contra bad
  change Z o i≠0 at bad
  let ε := |Z o i|/8
  have pe : 0<ε := div_pos (abs_pos.mpr bad) (by norm_num)
  obtain ⟨r,⟨data,eq⟩,pr⟩ := (((lim _ (near_field_coordinate reg i pe)).and ode).and (eventually_gt_atTop (0:ℝ))).exists
  have info (t : ℝ) := data (r*t) (mem_univ _)
  have field := small_unit_chord_bounds_field (fun t=>z (r*t) r i) (fun t=>Z (z (r*t) r) i) (fun _=>1)
    (a:=Z o i) (b:=o i) (ε:=ε) ⟨(info 0).1,(info 1).1⟩ (by
      intro t _
      have coord := (hasDerivAt_pi.mp (eq (r*t) (mem_univ _))) i
      have step : HasDerivAt (fun t : ℝ=>r*t) r t := by simpa using (hasDerivAt_id' t).const_mul r
      convert coord.comp t step using 1
      change 1 * Z (z (r*t) r) i = (r⁻¹ * Z (z (r*t) r) i)*r
      field_simp) (fun t _=>⟨by norm_num,(info t).2⟩)
  dsimp [ε] at field
  linarith [abs_nonneg (Z o i)]

end
end Ericksen.Plane.CylinderModes
