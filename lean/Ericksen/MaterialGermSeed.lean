import Ericksen.MaterialTrackedGerms

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Cartesian Phase Frame Matrix Compatibility

/-- Realizability with specified generators and slopes is open for a fixed
forward field near a realized germ. Its nearby inverse readings come from the
local inverse of that sheet. -/
theorem material_seed_neighborhood {d} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {c F x} (seed : materialRealizedAt d c F x) :
    ∀ᶠ y in 𝓝 x,materialRealizedAt d c F y := by
  obtain ⟨f,b,germ,sl,push⟩ := seed
  obtain ⟨r,pr,balls⟩ := material_uniform_placement_ball pos inj (norm_nonneg (brackets f.state))
  obtain ⟨P⟩ := balls f le_rfl
  have law:=material_ball_match P pr c.material c.spatial (b.symm ▸ push)
  have ag : P.forward =ᶠ[𝓝 x] F := (b ▸ P.agrees).trans germ
  filter_upwards [ball_mem_nhds x pr,eventually_eventually_nhds.mpr ag] with y inside eq
  change P.forward =ᶠ[𝓝 y] F at eq
  have mem : y∈ball f.chart.base.coords r := b.symm ▸ inside
  obtain ⟨h,mark,_,fw⟩ := material_ball_frame_at pos inj P pr mem
  have same : placed h.chart =ᶠ[𝓝 y] P.forward := Filter.EventuallyEq.of_eq fw
  exact ⟨h,mark,same.trans eq,(material_ball_slopes pos inj P pr _ _ (b.symm ▸ push) mem h mark same).trans sl,
    fw ▸ Filter.mem_of_superset (isOpen_ball.mem_nhds mem) law⟩

end
end Ericksen.Plane.Dilation
