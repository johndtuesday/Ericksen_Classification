import Ericksen.PolarLogOrbit
namespace Ericksen.Plane.Dilation
noncomputable section
open Filter Topology Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- A log-plane point at any nonzero signed height has a shell representative
on the correct hemisphere. All angular shifts use its actual real azimuth.
For height bounded below by m, the shell radius is at most exp(l)/m. -/
theorem pole_log_shell_representative (w e h m : ℝ) (side : 0<Real.cos e*h) (pm : 0<m) (mh : m≤|h|) (p : P) :
    ∃ (t : ℝ) (z : poleSide e),
      let y := p+poleLogShift w t
      ![y 0,y 1,Real.exp t*h]=poleUnitLabel z.val ∧
        poleSideRadius z=Real.exp (y 0) ∧ Real.exp (y 0)≤Real.exp (p 0)/m := by
  let x : V := ![p 0,p 1,h]
  let τ := tubeLogPolar x 1
  let z := tubeShellLabel w x
  obtain ⟨_,angle,rad,height⟩ := tube_log_polar_data.2 x
  change Real.exp τ*Real.sin z.val.1=Real.exp (p 0) at rad
  change Real.exp τ*Real.cos z.val.1=h at height
  have sp : 0<Real.sin z.val.1 := Real.sin_pos_of_pos_of_lt_pi angle.1 angle.2
  have pt := Real.exp_pos τ
  have side' : 0<Real.cos e*Real.cos z.val.1 := by
    apply pos_of_mul_pos_right (a:=Real.exp τ) _ pt.le
    rw [mul_left_comm,height];exact side
  have height' : Real.exp (-τ)*h=Real.cos z.val.1 := by rw [←height,Real.exp_neg];field_simp
  have lograd := congrArg Real.log rad
  rw [Real.log_mul pt.ne' sp.ne',Real.log_exp,Real.log_exp] at lograd
  have bound : m≤Real.exp τ := calc
    m ≤ |h| := mh
    _ = Real.exp τ * |Real.cos z.val.1| := by rw [←height,abs_mul,abs_of_pos pt]
    _ ≤ Real.exp τ * 1 := mul_le_mul_of_nonneg_left (abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩) pt.le
    _ = _ := mul_one _
  refine ⟨-τ,⟨z,side'⟩,?_,?_,?_⟩
  · ext a;fin_cases a
    · change p 0+ -τ=Real.log (Real.sin z.val.1);linarith
    · change p 1+w*(-τ)=p 1-w*τ;ring
    · exact height'
  · change Real.sin z.val.1=Real.exp (p 0+ -τ)
    rw [Real.exp_add,Real.exp_neg,←rad];field_simp
  · change Real.exp (p 0+ -τ)≤Real.exp (p 0)/m
    rw [Real.exp_add,Real.exp_neg,←div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le pm bound

/-- The chartwise physical angle is twice differentiable at every developed
mark where its horizontal projection is nonzero. Its exact forcing there
contains only the second Cartesian reading of that same chart. -/
theorem pole_fixed_angle_jet {d c q U w S} (g : DevelopedPolarFamily d c q U w S)
    (pos : ∀ j,0<d j) (inj : Function.Injective d) (j : Fin 3) (h : ℝ) (p : P)
    (nz : let f := g.frame ![p 0,p 1,h]; 0<horizontalLengthSq (poleDirector f j f.chart.base.coords)) :
    let f := g.frame ![p 0,p 1,h]
    ContDiffAt ℝ 2 (poleFixedAngle g h j) p ∧ ‖poleFixedAngle g h j p‖=1 ∧
      poleLogForcing (poleFixedAngle g h j) p =
        (Real.exp (2*p 0):ℂ)*poleHorizontalD (poleHorizontalD (horizontalLineAngle (poleDirector f j))) f.chart.base.coords := by
  intro f
  let F := horizontalLineAngle (poleDirector f j)
  have mark : f.chart.base.coords=poleHeightMap h p := (g.mark _).trans (pole_height_position h p).symm
  have reg : ContDiffAt ℝ 2 F (poleHeightMap h p) := mark ▸ horizontal_line_angle_two (pole_director_two pos inj f j) nz
  have eq := pole_height_angle_germ g pos inj j h p
  have germ : poleFixedAngle g h j =ᶠ[𝓝 p] fun y => poleLogFactor 0 (-2) y * F (poleHeightMap h y) := by
    filter_upwards [eq] with y hy;exact (pole_fixed_is_lifted g h j y).trans hy
  have factor : ContDiffAt ℝ 2 (poleLogFactor 0 (-2)) p := (pole_log_factor_smooth ..).contDiffAt.of_le (by decide)
  have coord : ContDiffAt ℝ 2 (poleHeightMap h) p := (pole_height_smooth h).contDiffAt.of_le (by decide)
  refine ⟨(factor.mul (reg.comp p coord)).congr_of_eventuallyEq germ,?_,?_⟩
  · rw [germ.self_of_nhds,norm_mul,←mark,horizontal_line_angle_norm _ _ nz,poleLogFactor,Complex.norm_exp]
    simp [Complex.mul_re]
  · rw [pole_log_forcing_congr germ,pole_rotating_second h reg,mark]
end
end Ericksen.Plane.Dilation
