import Ericksen.MarkedRulerLimits

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Metric Matrix Local Phase Frame Cartesian Compatibility

/-- Recentered and radius-normalized generator in the same Cartesian axes. -/
def markedMaterialData {d G H k l} (w : FixedRotationMark d G H k l) : KillingData :=
  (radiusGenerator w.material w.frame.chart.base.coords w.radius).data

def markedSpatialData {d G H k l} (w : FixedRotationMark d G H k l) : KillingData :=
  (radiusGenerator w.spatial w.frame.point w.radius).data

theorem limit_dot_value {a b : ℕ → V} {u v : V} {c : ℝ} (ha : Tendsto a atTop (𝓝 u))
    (hb : Tendsto b atTop (𝓝 v)) (eq : ∀ n,dot (a n) (b n)=c) : dot u v=c := by
  have cont : Continuous (fun p : V × V => dot p.1 p.2) := by unfold dot; fun_prop
  exact tendsto_nhds_unique ((cont.tendsto _).comp (ha.prodMk_nhds hb)) (tendsto_const_nhds.congr (fun n => (eq n).symm))

/-- Norms, purity, positive material speed at radius one, and nonvanishing
of the two spins pass simultaneously to a limit of normalized generators. -/
theorem limit_generator_readings {d G H k l} (w : ℕ → FixedRotationMark d G H k l) {a b : KillingData}
    (ha : Tendsto (markedMaterialData ∘ w) atTop (𝓝 a)) (hb : Tendsto (markedSpatialData ∘ w) atTop (𝓝 b)) :
    a.generator.spin≠0 ∧ b.generator.spin≠0 ∧ dot a.generator.spin a.generator.spin=G ∧
    dot b.generator.spin b.generator.spin=H ∧ dot a.generator.spin a.generator.translation=0 ∧
    dot b.generator.spin b.generator.translation=0 ∧ speedSq a.generator 0=G := by
  have sa := limit_dot_value ha.fst_nhds ha.fst_nhds (fun n => (w n).material_norm)
  have sb := limit_dot_value hb.fst_nhds hb.fst_nhds (fun n => (w n).spatial_norm)
  have pa := limit_dot_value ha.fst_nhds ha.snd_nhds (fun n => radius_generator_pitch _ _ _ (w n).material_pure)
  have pb := limit_dot_value hb.fst_nhds hb.snd_nhds (fun n => radius_generator_pitch _ _ _ (w n).spatial_pure)
  have sp := limit_dot_value ha.snd_nhds ha.snd_nhds (fun n => fixed_mark_unit_speed (w n))
  have nz (s : Generator 0) (v : V) (hs : s.spin≠0) (eq : dot v v=dot s.spin s.spin) : v≠0 := by
    rintro rfl
    have zero : dotProduct s.spin s.spin=0 := eq.symm.trans (by simp [dot])
    exact hs (dotProduct_self_eq_zero.mp zero)
  rw [killingData_spin,killingData_spin]
  exact ⟨nz _ _ (w 0).material_nonzero (sa.trans (w 0).material_norm.symm),
    nz _ _ (w 0).spatial_nonzero (sb.trans (w 0).spatial_norm.symm),sa,sb,pa,pb,
    by simpa [speedSq,KillingData.generator_field,KillingData.field] using sp⟩

/-- The three target velocity coordinates of the unit-radius limiting frame
agree with the limiting state, in its actual signed principal ruler. -/
theorem limit_velocity_coordinates {d G H k l} (w : ℕ → FixedRotationMark d G H k l)
    {x : AugmentedIndex → ℝ} {Y : RulerData} {b : KillingData}
    (cv : Tendsto (fixedMarkState ∘ w) atTop (𝓝 x))
    (ruler : Tendsto (fun n => radiusRulers (w n).frame (w n).radius 0) atTop (𝓝 Y))
    (hb : Tendsto (markedSpatialData ∘ w) atTop (𝓝 b)) :
    rulerCoords d Y.2.1 b.2=fun i => x (.inr i) := by
  have ct : Continuous (fun p : RulerData × KillingData => rulerCoords d p.1.2.1 p.2.2) := by
    unfold rulerCoords; fun_prop
  have vel : Tendsto (fun n i => fixedMarkState (w n) (.inr i)) atTop (𝓝 (fun i => x (.inr i))) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mp cv (Sum.inr i)
  exact tendsto_nhds_unique ((ct.tendsto _).comp (ruler.prodMk_nhds hb)) (vel.congr fun n => fixed_mark_coords (w n))

/-- The two pressure slopes survive in the same unit-radius chart and
for the same pair of generators as the matched limit. -/
theorem limit_mark_slopes {d G H k l} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (w : ℕ → FixedRotationMark d G H k l) (f : BasedFrame d) (a b : KillingData)
    (point : f.point=0) (push : forwardMatch f a.generator b.generator)
    (ruler : Tendsto (fun n => radiusRulers (w n).frame (w n).radius 0) atTop (𝓝 (radiusRulers f 1 0)))
    (hb : Tendsto (markedSpatialData ∘ w) atTop (𝓝 b)) :
    forceSlope (placed f.chart) a.generator f.chart.base.coords=k ∧
    forceSlope (inverseCoord f.chart) b.generator f.point=l := by
  have sl n := radius_mark_slopes pos inj (w n).frame (w n).positive (w n).material (w n).spatial (w n).matched
  have fst := marked_state_force_limit (d:=d) (B:=Frame.stateStrain d) (fun i j => (strain_entries_analytic d i j).1)
    ruler hb.snd_nhds (fun n => (sl n).1.trans (w n).forward)
  have snd := marked_state_force_limit (d:=d) (B:=fun X => (Frame.stateStrain d X).adjugate) (fun i j => (strain_entries_analytic d i j).2)
    ruler hb.snd_nhds (fun n => (sl n).2.trans (w n).reverse)
  have lim := radius_mark_slopes pos inj f one_pos a.generator b.generator push
  have vel : (1:ℝ)⁻¹ • b.generator.field f.point=b.2 := by simp [point,KillingData.generator_field,KillingData.field]
  rw [vel] at lim
  exact ⟨lim.1.symm.trans fst,lim.2.symm.trans snd⟩

end
end Ericksen.Plane.CylinderModes
