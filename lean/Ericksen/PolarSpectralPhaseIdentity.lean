import Ericksen.PolarShellVelocityReadings

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair
open scoped ContDiff

/-- Both speed vectors are continuous on all lifted shell labels. -/
theorem pole_shell_speeds_continuous {d c q U spinRate S} (g : DevelopedPolarFamily d c q U spinRate S) :
    Continuous (poleShellSpeeds g) := by
  have gen (Y : Generator 1) : Continuous Y.field:=by unfold Generator.field;fun_prop
  exact ((gen _).comp (tube_log_position_smooth.continuous.comp pole_unit_label_continuous)).prodMk
    ((gen _).comp ((pole_developed_point_continuous g).comp pole_unit_label_continuous))

/-- The measured Rayleigh quotient is continuous at each nonzero shell height. -/
theorem pole_shell_ratio_continuousAt {d c q U spinRate S} (g : DevelopedPolarFamily d c q U spinRate S)
    (H : PoleMatchedDevelopment g) (z : shellStrip) (height : Real.cos z.val.1≠0) :
    ContinuousAt (poleShellRatio g) z := by
  have nz : (poleShellSpeeds g z).1≠0:=fun eq=>height ((pole_shell_velocity_components g H z).1.symm.trans (congrFun eq 2))
  have ct:=pole_shell_speeds_continuous g
  exact (continuous_finset_sum _ (fun i _=>(((continuous_apply i).comp ct.snd).mul ((continuous_apply i).comp ct.snd)))).continuousAt.div
    (continuous_finset_sum _ (fun i _=>(((continuous_apply i).comp ct.fst).mul ((continuous_apply i).comp ct.fst)))).continuousAt
    (fun h=>nz (dotProduct_self_eq_zero.mp h))

/-- At nonzero height the actual covector along each signed director gives
the spectral residual exactly after multiplication by squared target speed. -/
theorem pole_shell_spectral_residual {d c q U spinRate S} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (g : DevelopedPolarFamily d c q U spinRate S) (H : PoleMatchedDevelopment g)
    (z : shellStrip) (height : Real.cos z.val.1≠0) (i : Fin 3) :
    let y:=poleUnitLabel z
    let f:=g.frame y
    let a:=materialColumns f f.point i
    let p:=poleShellSpeeds g z
    (d i-poleShellRatio g z)*dot p.1 a=dot p.2 p.2*poleDevelopedForm g y a := by
  intro y f a p
  let F:=fderiv ℝ (placed f.chart) f.chart.base.coords
  have law:= (developed_frame_match g H.source H.target H.ort H.det H.spin H.physical y).self_of_nhds
  have push : F p.1=p.2:=by simpa only [F,p,poleShellSpeeds,←g.mark] using law
  have nv : p.1≠0:=fun eq=>height ((pole_shell_velocity_components g H z).1.symm.trans (congrFun eq 2))
  obtain ⟨k,_,speed⟩:=proper_matched_speed_bounds d pos
  have lo:=(speed f _ _ law).2
  rw [show f.chart.base.coords=tubeLogPosition y from g.mark y] at lo
  have nw : p.2≠0:=by intro eq;change ‖p.1‖≤k*‖p.2‖ at lo;rw [eq,norm_zero,mul_zero] at lo;exact nv (norm_le_zero_iff.mp lo)
  have sw : dot p.2 p.2≠0:=fun h=>nw (dotProduct_self_eq_zero.mp h)
  have sv : dot p.1 p.1≠0:=fun h=>nv (dotProduct_self_eq_zero.mp h)
  have pair : dot p.2 (F a)=d i*dot p.1 a:=by
    rw [←push];change dotProduct _ _=_;rw [dotProduct_comm,←marked_strain_pairing,dotProduct_comm a];exact marked_strain_components f pos inj p.1 i
  have val : poleDevelopedForm g y a=dot p.2 (F a)/dot p.2 p.2-dot p.1 a/dot p.1 p.1:=by
    simp only [poleDevelopedForm,ContinuousLinearMap.sub_apply,ContinuousLinearMap.comp_apply,pole_velocity_form_apply]
    dsimp only [p,poleShellSpeeds,F,f];rw [show poleUnitLabel z=y from rfl,←g.mark y];rfl
  rw [val,pair];change (d i-dot p.2 p.2/dot p.1 p.1)*_=_
  field_simp;ring

/-- The target energy is uniformly bounded on the unit section by the fixed
spectrum and source spin, with no restriction on the lifted angle. -/
theorem pole_shell_target_energy_bound {d c q U spinRate S} (pos : ∀ i,0<d i)
    (g : DevelopedPolarFamily d c q U spinRate S) (H : PoleMatchedDevelopment g) :
    ∃ K : ℝ,0≤K ∧ ∀ z : shellStrip,|dot (poleShellSpeeds g z).2 (poleShellSpeeds g z).2|≤K := by
  obtain ⟨k,pk,sp⟩:=proper_matched_speed_bounds d pos
  let t:=k*(1+|spinRate|)
  refine ⟨3*t*t,by dsimp [t];positivity,?_⟩;intro z
  let y:=poleUnitLabel z
  have speed:=(sp (g.frame y) _ _ (developed_frame_match g H.source H.target H.ort H.det H.spin H.physical y).self_of_nhds).1
  rw [g.mark] at speed
  have b : ‖(poleShellSpeeds g z).2‖≤t:=speed.trans (mul_le_mul_of_nonneg_left (pole_shell_velocity_components g H z).2.2 pk.le)
  exact (material_abs_dot_bound _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left b (by norm_num)) b (norm_nonneg _) (by dsimp [t];positivity))

end
end Ericksen.Plane.Dilation
