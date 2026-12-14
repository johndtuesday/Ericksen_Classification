import Ericksen.PhysicalMarkLimits

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Metric Matrix Local Phase Frame Cartesian Compatibility

/-- For convergent full ruler data and both spins, a sequence of actual
witnesses has an analytic representative of its specified twenty-entry
limit at radius one with exactly the two input spins squared and slopes. -/
theorem physical_limit_unit_mark {d G H k l} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (w : ℕ → FixedRotationMark d G H k l) {x : AugmentedIndex → ℝ} {Y : RulerData} {s t : V}
    (cv : Tendsto (fixedMarkState ∘ w) atTop (𝓝 x)) (state : Y.1=fun i => x (.inl i))
    (center : inverseProjection Y=0)
    (rul : Tendsto (fun n => radiusRulers (w n).frame (w n).radius 0) atTop (𝓝 Y))
    (ss : Tendsto (fun n => (w n).material.spin) atTop (𝓝 s))
    (ts : Tendsto (fun n => (w n).spatial.spin) atTop (𝓝 t)) :
    ∃ v : FixedRotationMark d G H k l,fixedMarkState v=x ∧ v.radius=1 ∧ v.frame.point=0 ∧
      v.frame.chart.base.coords=0 ∧ v.material.spin=s ∧ v.spatial.spin=t ∧
      AnalyticOnNhd ℝ (placed v.frame.chart) v.frame.chart.source := by
  obtain ⟨f,T,init,point,base,inv,same,law,forward⟩ := reconstruct_marked_ruler pos inj w center rul
  obtain ⟨lm,ls⟩ := fixed_translation_limits pos inj w cv rul
  let a : KillingData := (s,rulerValue (fun i => x (.inr i)) Y.2.2.1)
  let b : KillingData := (t,rulerValue (fun i => x (.inr i)) Y.2.1)
  have ha : Tendsto (markedMaterialData ∘ w) atTop (𝓝 a) := ss.prodMk_nhds lm
  have hb : Tendsto (markedSpatialData ∘ w) atTop (𝓝 b) := ts.prodMk_nhds ls
  obtain ⟨na,nb,sa,sb,pa,pb,speed⟩ := limit_generator_readings w ha hb
  have germs n := (radius_ruler_mark (w n).frame (w n).positive pos inj).2.2
  have matched := varying_rotation_push_limit germs law (init.symm ▸ rul) ha hb (by
    intro n
    simpa only [Function.comp_apply,markedMaterialData,markedSpatialData,Generator.data_field] using
      radius_inverse_push (w n).frame (w n).material (w n).spatial (w n).positive (w n).matched)
  have push : forwardMatch f a.generator b.generator := by
    apply forward_push_of_inverse_germ
    change ∀ᶠ y in 𝓝 f.point, _
    rw [point,inv]; simpa only [KillingData.generator_field] using matched
  obtain ⟨fs,is⟩ := limit_mark_slopes pos inj w f a b point push (same.symm ▸ rul) hb
  let v : FixedRotationMark d G H k l :=
    ⟨f,a.generator,b.generator,1,one_pos,na,nb,sa,sb,pa,pb,push,by simpa [base] using speed,fs,is⟩
  refine ⟨v,?_,rfl,point,base,killingData_spin a,killingData_spin b,forward⟩
  have baseS : dilation 1 f.state=Y.1 := (radius_ruler_mark f one_pos pos inj).1.symm.trans (congrArg Prod.fst same)
  have vel := limit_velocity_coordinates w cv rul hb
  have target : (radiusRulers f 1 0).2.1=fun i => eigenFrame d f.axes i f.point := by
    simp [radiusRulers,chartReading]
  have tv : b.generator.field f.point=b.2 := by simp [point,KillingData.generator_field,KillingData.field]
  funext j; cases j with
  | inl i => exact congrFun (baseS.trans state) i
  | inr i =>
    change chartMeridianVelocity f b.generator f.point i/1=_
    rw [div_one,chartMeridianVelocity,tv,←target,same]; exact congrFun vel i

/-- At fixed positive simple spectrum every convergent sequence of actual
states is physically realized. Its representatives may have different
motions, radii, strain frames, and placements. -/
theorem actual_limit_realized {d G H k l} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {z : ℕ → AugmentedIndex → ℝ} {x : AugmentedIndex → ℝ} (mem : ∀ n,z n∈actualLocus d G H k l)
    (cv : Tendsto z atTop (𝓝 x)) :
    ∃ v : FixedRotationMark d G H k l,fixedMarkState v=x ∧ v.radius=1 ∧ v.frame.point=0 ∧
      v.frame.chart.base.coords=0 ∧ AnalyticOnNhd ℝ (placed v.frame.chart) v.frame.chart.source := by
  have all n := fixed_mark_range d G H k l ▸ mem n
  choose w read using all
  have lim : Tendsto (fixedMarkState ∘ w) atTop (𝓝 x) := cv.congr (fun n => (read n).symm)
  obtain ⟨φ,Y,s,t,mono,state,center,rul,ss,ts⟩ := fixed_mark_subsequence pos inj w lim
  obtain ⟨v,eq,r,at0,base,_,_,ana⟩ := physical_limit_unit_mark pos inj (w ∘ φ)
    (lim.comp mono.tendsto_atTop) state center rul ss ts
  exact ⟨v,eq,r,at0,base,ana⟩

theorem actual_locus_closed {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d) (G H k l : ℝ) :
    IsClosed (actualLocus d G H k l) := by
  apply isClosed_of_closure_subset
  intro x hx
  obtain ⟨z,mem,cv⟩ := mem_closure_iff_seq_limit.mp hx
  obtain ⟨v,eq,_⟩ := actual_limit_realized pos inj mem cv
  rw [fixed_mark_range]; exact ⟨v,eq⟩

end
end Ericksen.Plane.CylinderModes
