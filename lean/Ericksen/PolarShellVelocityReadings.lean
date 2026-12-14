import Ericksen.MarkedPolarLinearRate

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair
open scoped ContDiff

/-- The two physical velocities at one spin-adapted unit shell mark. -/
def poleShellSpeeds {d c q U spinRate S} (g : DevelopedPolarFamily d c q U spinRate S) (z : shellStrip) : V×V :=
  ((polarRulerGenerator c.material U).field (tubeLogPosition (poleUnitLabel z)),
    c.spatial.field (g.frame (poleUnitLabel z)).point)

/-- The observed squared-speed ratio on the entire unwrapped sphere. -/
def poleShellRatio {d c q U spinRate S} (g : DevelopedPolarFamily d c q U spinRate S) (z : shellStrip) : ℝ :=
  let p:=poleShellSpeeds g z
  dot p.2 p.2/dot p.1 p.1

/-- The lifted unit shell label varies continuously even across full turns. -/
theorem pole_unit_label_continuous : Continuous poleUnitLabel := by
  apply continuous_pi;intro i;fin_cases i
  · exact (Real.continuous_sin.comp (continuous_fst.comp continuous_subtype_val)).log
      (fun z=>(Real.sin_pos_of_pos_of_lt_pi z.property.1.1 z.property.1.2).ne')
  · exact continuous_snd.comp continuous_subtype_val
  · exact Real.continuous_cos.comp (continuous_fst.comp continuous_subtype_val)

/-- Coherent placement gives continuous developed image points on the log cylinder. -/
theorem pole_developed_point_continuous {d c q U spinRate S} (g : DevelopedPolarFamily d c q U spinRate S) :
    Continuous (fun y=>(g.frame y).point) := by
  apply continuous_iff_continuousAt.mpr;intro y
  let f:=g.frame y
  have ct : ContinuousAt (placed f.chart) (tubeLogPosition y):=by
    rw [←g.mark];exact f.chart.smooth.continuousOn.continuousAt (f.chart.openSource.mem_nhds f.chart.hasBase)
  have coord : Continuous tubeLogPosition:=tube_log_position_smooth.continuous
  apply (ct.comp coord.continuousAt).congr
  filter_upwards [g.coherent y] with x hx
  change _=placed (g.frame x).chart (g.frame x).chart.base.coords
  rw [g.mark];exact hx.self_of_nhds.symm

/-- Horizontal velocity components cost one factor of physical radius; the
third component is the signed height and the full velocity is uniformly bounded. -/
theorem pole_shell_velocity_components {d c q U spinRate S} (g : DevelopedPolarFamily d c q U spinRate S)
    (H : PoleMatchedDevelopment g) (z : shellStrip) :
    let v:=(poleShellSpeeds g z).1
    v 2=Real.cos z.val.1 ∧ (∀ j : Fin 2,|v j.castSucc|≤(1+|spinRate|)*Real.sin z.val.1) ∧
      ‖v‖≤1+|spinRate| := by
  intro v
  let s:=Real.sin z.val.1
  have ps : 0<s:=Real.sin_pos_of_pos_of_lt_pi z.property.1.1 z.property.1.2
  have rad (t : ℝ) (ht : |t|≤1) : |s*t|≤s:=by rw [abs_mul,abs_of_pos ps];exact mul_le_of_le_one_right ps.le ht
  have c0:=rad _ (Real.abs_cos_le_one z.val.2)
  have c1:=rad _ (Real.abs_sin_le_one z.val.2)
  have form : v=![s*Real.cos z.val.2-spinRate*(s*Real.sin z.val.2),
      s*Real.sin z.val.2+spinRate*(s*Real.cos z.val.2),Real.cos z.val.1]:=by
    change (polarRulerGenerator _ _).field _=_
    rw [pole_posed_velocity _ _ H.ort H.det _ H.spin (H.source ▸ c.source_zero)]
    simp [tubeLogPosition,poleUnitLabel,cyl,s,Real.exp_log (Real.sin_pos_of_pos_of_lt_pi z.property.1.1 z.property.1.2)]
  have hb (j : Fin 2) : |v j.castSucc|≤(1+|spinRate|)*s:=by
    rw [form];fin_cases j
    · apply (abs_sub ..).trans;rw [abs_mul spinRate,add_mul,one_mul];exact add_le_add c0 (mul_le_mul_of_nonneg_left c1 (abs_nonneg _))
    · apply (abs_add_le ..).trans;rw [abs_mul spinRate,add_mul,one_mul];exact add_le_add c1 (mul_le_mul_of_nonneg_left c0 (abs_nonneg _))
  refine ⟨by rw [form];rfl,hb,(pi_norm_le_iff_of_nonneg (by positivity)).mpr ?_⟩
  have b (j : Fin 2):= (hb j).trans (mul_le_of_le_one_right (by positivity) (Real.sin_le_one z.val.1))
  intro i;rw [Real.norm_eq_abs];fin_cases i
  · exact b 0
  · exact b 1
  · rw [form];exact (Real.abs_cos_le_one _).trans (by linarith [abs_nonneg spinRate])

end
end Ericksen.Plane.Dilation
