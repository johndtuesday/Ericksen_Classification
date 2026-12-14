import Ericksen.MaterialGermObservables

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes

/-- The periodic material parametrization alone gives periodic scalar readings
of all its forward germs. Local C² of the marked curves supplies continuity
of the bracket component. Every representative computes the same reciprocal germ. -/
theorem material_periodic_readings {d : V} (inj : Function.Injective d) (c : MaterialCircleBand)
    (F : V → V) (γ : ℝ → V) (p : ℝ) (pp : 0<p) (period : Function.Periodic γ p)
    (frames : ∀ t,∃ f : BasedFrame d,f.chart.base.coords=γ t ∧ placed f.chart =ᶠ[𝓝 (γ t)] F ∧
      MaterialCircleMark c f (fun s=>γ (t+s))) :
    ∃ a : MaterialCircleReadings d c,a.period=p ∧ ∀ t (f : BasedFrame d),f.chart.base.coords=γ t →
      placed f.chart =ᶠ[𝓝 (γ t)] F → MaterialCircleMark c f (fun s=>γ (t+s)) →
      a.bracket t=‖brackets f.state‖ ∧ (fun s=>a.reciprocal (t+s)) =ᶠ[𝓝 0]
        materialSphereReading c f (fun s=>γ (t+s)) := by
  let pair := fun t=>materialGermPair d c F (γ t)
  have realAt t := (frames t).imp fun f h=>And.intro h.1 h.2.1
  have ct (t : ℝ) : ContinuousAt γ t := by
    obtain ⟨f,_,_,h⟩ := frames t
    have near : ContinuousAt (fun s=>γ (t+s)) (t-t) := sub_self t ▸ h.regular.continuousAt
    simpa [Function.comp_def] using near.comp (f := fun s : ℝ=>s-t) (continuousAt_id.sub continuousAt_const)
  have reads (t : ℝ) (f : BasedFrame d) (b : f.chart.base.coords=γ t)
      (ag : placed f.chart =ᶠ[𝓝 (γ t)] F) :
      (pair t).1=‖brackets f.state‖ ∧ (fun s=>(pair (t+s)).2) =ᶠ[𝓝 0] materialSphereReading c f (fun s=>γ (t+s)) := by
    refine ⟨congrArg Prod.fst (material_germ_pair_eq inj c f b ag),?_⟩
    have shift : Tendsto (fun s : ℝ=>t+s) (𝓝 0) (𝓝 t) := by
      simpa using (continuous_const.add continuous_id).continuousAt (x:=(0:ℝ)) (f:=fun s : ℝ=>t+s) |>.tendsto
    exact (shift.eventually (material_germ_pair_along inj c (ct t) f b ag realAt)).mono
      (fun _ eq=>congrArg Prod.snd eq)
  have cb : Continuous (fun t=>(pair t).1) := continuous_iff_continuousAt.mpr (by
    intro t; obtain ⟨f,b,ag,_⟩ := frames t
    have cont := material_chart_bracket_continuous inj c f
    rw [b] at cont
    exact (cont.comp (ct t)).congr ((material_germ_pair_along inj c (ct t) f b ag realAt).mono
      fun _ eq=>congrArg Prod.fst eq.symm))
  let a : MaterialCircleReadings d c :=
    { bracket := fun t=>(pair t).1, reciprocal := fun t=>(pair t).2, period := p, positive := pp
      periodic := fun t=>congrArg (materialGermPair d c F) (period t)
      continuousBracket := cb
      measured := by
        intro t; obtain ⟨f,b,ag,h⟩ := frames t
        exact ⟨f,_,h,reads t f b ag⟩ }
  exact ⟨a,rfl,fun t f b ag _=>reads t f b ag⟩

end
end Ericksen.Plane.Dilation
