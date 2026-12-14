import Ericksen.PureDilationExteriorEquation

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes

/-- A fully twisting marked pure-dilation germ is off both centers and its
centered squared radius ratio cannot be constant in any neighborhood. The
product form of the ratio condition keeps the statement meaningful at a center. -/
theorem fully_twisting_dilation_varies {d : V} (f : BasedFrame d) (inj : Function.Injective d)
    (p q : V) (euler : ∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x (x-p)=placed f.chart x-q)
    (twist : ∀ i,principalTwist f.axes i f.point≠0) :
    f.chart.base.coords≠p ∧ f.point≠q ∧
    ∀ μ : ℝ,¬∀ᶠ x in 𝓝 f.chart.base.coords,dot (placed f.chart x-q) (placed f.chart x-q)=μ*dot (x-p) (x-p) := by
  have off : f.chart.base.coords≠p := by
    intro eq
    obtain ⟨M,m⟩:=affine_spatial_strain_constant f.chart (pure_dilation_affine_at_center f.chart q (eq.symm ▸ euler))
    exact twist 0 (constant_strain_zero_twists inj (f.frame.mono fun _ h=>h.2) m 0)
  refine ⟨off,?_,?_⟩
  · intro eq
    have h:=(inverse_centered_euler f.chart p q euler).self_of_nhds
    have zero:placed f.chart f.chart.base.coords-q=0 := sub_eq_zero.mpr eq
    rw [zero,map_zero,show inverseCoord f.chart (placed f.chart f.chart.base.coords)=f.chart.base.coords from
      congrArg Material.coords (f.chart.leftInv _ f.chart.hasBase)] at h
    exact off (sub_eq_zero.mp h.symm)
  · intro μ norm
    obtain ⟨i,z⟩:=constant_radius_loses_twist f inj p q μ euler norm
    exact twist i z

end
end Ericksen.Plane.Dilation
