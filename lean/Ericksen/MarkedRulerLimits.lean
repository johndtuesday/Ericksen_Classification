import Ericksen.FixedRotationMark

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Metric Matrix Local Phase Frame Cartesian Compatibility

/-- Compact ruler columns and the two fixed spin levels give one common
subsequence. The seventeen state entries converge by hypothesis. -/
theorem fixed_mark_subsequence {d G H k l} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (w : ℕ → FixedRotationMark d G H k l) {x : AugmentedIndex → ℝ}
    (cv : Tendsto (fixedMarkState ∘ w) atTop (𝓝 x)) :
    ∃ (φ : ℕ → ℕ) (Y : RulerData) (s t : V),StrictMono φ ∧
      Y.1=(fun i => x (.inl i)) ∧ inverseProjection Y=0 ∧
      Tendsto (fun n => radiusRulers (w (φ n)).frame (w (φ n)).radius 0) atTop (𝓝 Y) ∧
      Tendsto (fun n => (w (φ n)).material.spin) atTop (𝓝 s) ∧
      Tendsto (fun n => (w (φ n)).spatial.spin) atTop (𝓝 t) := by
  let X n := radiusRulers (w n).frame (w n).radius 0
  have mark n := radius_ruler_mark (w n).frame (w n).positive pos inj
  have state : Tendsto (fun n => (X n).1) atTop (𝓝 (fun i => x (.inl i))) := by
    apply tendsto_pi_nhds.mpr; intro i
    exact (tendsto_pi_nhds.mp cv (Sum.inl i)).congr (fun n => (congrFun (mark n).1 i).symm)
  have columns := (compact_gram_columns d).prod ((compact_gram_columns (fun _ => 1)).prod (isCompact_singleton (x:=(0:V))))
  have comp := columns.prod ((compact_spin_level G).prod (compact_spin_level H))
  obtain ⟨b,hb,φ,mono,cl⟩ := comp.tendsto_subseq (x:=fun n => ((X n).2,(w n).material.spin,(w n).spatial.spin))
    (fun n => ⟨(mark n).2.1.2,(w n).material_norm,(w n).spatial_norm⟩)
  exact ⟨φ,(_,b.1),b.2.1,b.2.2,mono,rfl,hb.1.2.2,
    (state.comp mono.tendsto_atTop).prodMk_nhds cl.fst_nhds,cl.snd_nhds.fst_nhds,cl.snd_nhds.snd_nhds⟩

/-- Reconstruct the full analytic incompressible chart from the limiting
ruler germ and identify its entire unit-radius ruler, including the center. -/
theorem reconstruct_marked_ruler {d G H k l} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (w : ℕ → FixedRotationMark d G H k l) {Y : RulerData} (center : inverseProjection Y=0)
    (cv : Tendsto (fun n => radiusRulers (w n).frame (w n).radius 0) atTop (𝓝 Y)) :
    ∃ (f : BasedFrame d) (T : V → RulerData),T 0=Y ∧ f.point=0 ∧ f.chart.base.coords=0 ∧
      inverseCoord f.chart=inverseProjection ∘ T ∧ radiusRulers f 1 0=Y ∧
      (∀ᶠ v in 𝓝 (0:V),spatialLaw (cartesianRate d) T v) ∧ AnalyticOnNhd ℝ (placed f.chart) f.chart.source := by
  have germs n := (radius_ruler_mark (w n).frame (w n).positive pos inj).2.2
  obtain ⟨r,pr,T,init,an,law,_,pass⟩ := analytic_ruler_germ_of_limit d _ cv germs
  have fits := radius_constraints_at_limit pos inj (fun n => (w n).frame) (fun n => (w n).positive) pass
  have finite n := radius_ruler_pressures (w n).frame (w n).positive pos inj
  have zero : (0:V)∈ball 0 r := mem_ball_self pr
  obtain ⟨p,pp⟩ := pressure_at_ruler_limit germs an law pass (fun i j => (strain_entries_analytic d i j).1)
    (fun n => let ⟨p,_,hp,_⟩ := finite n; ⟨p,hp⟩) zero
  obtain ⟨q,qq⟩ := pressure_at_ruler_limit germs an law pass (B:=fun X => (Frame.stateStrain d X).adjugate)
    (fun i j => (strain_entries_analytic d i j).2) (fun n => let ⟨_,q,_,hq⟩ := finite n; ⟨q,hq⟩) zero
  obtain ⟨f,at0,base,inv,ax,state,forward⟩ := chart_of_rotation_rulers pos pr an law fits ⟨p,q,pp,qq⟩
  have b0 : f.chart.base.coords=0 := by rw [base,init,center]
  have cols := realized_mark_columns pos f at0 inv ax (law _ zero)
  have same : radiusRulers f 1 0=T 0 := by
    refine Prod.ext ?_ (Prod.ext cols.1 (Prod.ext cols.2 ?_))
    · rw [(radius_ruler_mark f one_pos pos inj).1,state]; ext i; simp [dilation]
    · change (radiusRulers f 1 0).2.2.2=inverseProjection (T 0)
      simp [init,center,radiusRulers,chartReading]
  exact ⟨f,T,init,at0,b0,inv,same.trans init,mem_of_superset (ball_mem_nhds 0 pr) law,forward⟩

/-- Convergence of the normalized state and ruler fixes the limits of both
normalized translations. No bounds on the original rotation centers are used. -/
theorem fixed_translation_limits {d G H k l} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (w : ℕ → FixedRotationMark d G H k l) {Y : RulerData} {x : AugmentedIndex → ℝ}
    (cv : Tendsto (fixedMarkState ∘ w) atTop (𝓝 x))
    (ruler : Tendsto (fun n => radiusRulers (w n).frame (w n).radius 0) atTop (𝓝 Y)) :
    let u := fun i => x (.inr i)
    Tendsto (fun n => (radiusGenerator (w n).material (w n).frame.chart.base.coords (w n).radius).translation)
      atTop (𝓝 (rulerValue u Y.2.2.1)) ∧
    Tendsto (fun n => (radiusGenerator (w n).spatial (w n).frame.point (w n).radius).translation)
      atTop (𝓝 (rulerValue u Y.2.1)) := by
  intro u
  have vel : Tendsto (fun n i => fixedMarkState (w n) (.inr i)) atTop (𝓝 u) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mp cv (Sum.inr i)
  exact ⟨((ruler_value_continuous.tendsto _).comp (vel.prodMk_nhds ruler.snd_nhds.snd_nhds.fst_nhds)).congr
    (fun n => (fixed_mark_translations (w n) pos inj).1.symm),
    ((ruler_value_continuous.tendsto _).comp (vel.prodMk_nhds ruler.snd_nhds.fst_nhds)).congr
    (fun n => (fixed_mark_translations (w n) pos inj).2.symm)⟩

end
end Ericksen.Plane.CylinderModes
