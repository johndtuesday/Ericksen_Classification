import Ericksen.PhysicalDiskDevelopment

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes ScrewExterior AmbientGerm

/-- Choose an actual representative of a realized section germ at its own
Cartesian mark. The section remembers the full ambient placement. -/
theorem section_marked_rep {d} (c : MaterialCircleBand) (g : AmbientGerm (id : V → V))
    {x : V} (base : g.base=x) (phys : materialRealizedGerm d c g) :
    ∃ h : BasedFrame d,h.chart.base.coords=x ∧ materialSlopePair h c.material c.spatial=(c.forwardSlope,c.inverseSlope) ∧
      (∀ᶠ y in 𝓝 h.chart.base.coords,fderiv ℝ (placed h.chart) y (c.material.field y)=c.spatial.field (placed h.chart y)) ∧
      g∈graph (placed h.chart) univ := by
  obtain ⟨F,⟨h,b,eq,sl,law⟩,mem⟩:=phys
  exact ⟨h,b.trans base,sl,b.symm ▸ law,mem_univ _,mem.trans eq.germ_eq.symm⟩

/-- Along a closed section of full germs the loop readings are periodic
even when different local charts represent different parts of the rim.
Every physical representative at phase zero has the recorded bracket. -/
theorem section_circle_readings {d} (inj : Function.Injective d) (c : MaterialCircleBand)
    (L : MaterialLoop c) (A : C(ℝ,AmbientGerm (id : V → V))) (period : Function.Periodic A L.period)
    (phys : ∀ t,(A t).base=L.point t ∧ materialRealizedGerm d c (A t)) :
    ∃ a : MaterialCircleReadings d c,∀ (f : BasedFrame d),f.chart.base.coords=L.point 0 →
      A 0∈graph (placed f.chart) univ → a.bracket 0=‖brackets f.state‖ := by
  choose h b sl law hit using fun t=>section_marked_rep c (A t) (phys t).1 (phys t).2
  let val (t : ℝ):=(‖brackets (h t).state‖,properCartesianReciprocal (inverseCoord (h t).chart) c.spatial c.material (h t).point)
  have read (t : ℝ) (f : BasedFrame d) (m : f.chart.base.coords=L.point t) (g : A t∈graph (placed f.chart) univ) :
      materialChartPair c f (L.point t)=val t := by
    have germ:=Germ.coe_eq.mp ((hit t).2.symm.trans g.2)
    rw [(phys t).1] at germ
    exact material_pair_at_overlap inj c f (h t) (m ▸ f.chart.hasBase) (b t) germ
  have ct (t : ℝ) : ContinuousAt L.point t := by
    have at0:=(L.regular t).continuousAt
    have atT : ContinuousAt (fun s : ℝ=>s-t) t := continuousAt_id.sub continuousAt_const
    simpa [Function.comp_def] using (show ContinuousAt (fun s=>L.point (t+s)) (t-t) from sub_self t ▸ at0).comp (f:=fun s : ℝ=>s-t) atT
  have near (t : ℝ) : (fun s=>materialChartPair c (h t) (L.point s)) =ᶠ[𝓝 t] val := by
    filter_upwards [A.continuous.continuousAt.eventually ((graph_open (placed (h t).chart) isOpen_univ).mem_nhds (hit t)),
      (ct t).eventually ((h t).chart.openSource.mem_nhds (b t ▸ (h t).chart.hasBase))] with s hs inChart
    have eq:=Germ.coe_eq.mp ((hit s).2.symm.trans hs.2)
    rw [(phys s).1] at eq
    exact material_pair_at_overlap inj c (h t) (h s) inChart (b s) eq
  refine ⟨{ bracket:=fun t=>(val t).1,reciprocal:=fun t=>(val t).2,period:=L.period,positive:=L.positive
            periodic:=?_,continuousBracket:=?_,measured:=?_ },?_⟩
  · intro t
    change val (t+L.period)=val t
    rw [←read _ (h t) ((b t).trans (L.periodic t).symm) (period t ▸ hit t),L.periodic]
    exact read t (h t) (b t) (hit t)
  · apply continuous_iff_continuousAt.mpr;intro t
    have cont:=material_chart_bracket_continuous inj c (h t);rw [b t] at cont
    exact (cont.comp (ct t)).congr ((near t).mono fun _ e=>congrArg Prod.fst e)
  · intro t
    have shift : Tendsto (fun s : ℝ=>t+s) (𝓝 0) (𝓝 t):=by simpa using (continuous_const.add continuous_id).continuousAt (x:=(0:ℝ)) (f:=fun s=>t+s) |>.tendsto
    exact ⟨h t,_,⟨b t ▸ L.band t,law t,congrArg Prod.fst (sl t),congrArg Prod.snd (sl t),
      by simpa using (b t).symm,L.regular t,L.unit t,by rw [b];exact L.tangent t,L.acceleration t⟩,
      rfl,(shift.eventually (near t)).mono (fun _ e=>congrArg Prod.snd e.symm)⟩
  · intro f m g
    have self:=material_pair_at_overlap inj c f f (m ▸ f.chart.hasBase) m EventuallyEq.rfl
    exact congrArg Prod.fst ((read 0 f m g).symm.trans self)

end
end Ericksen.Plane.Dilation
