import Ericksen.ExteriorPhysicalRigidity

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Compatibility

/-- The normalized state of the given physical family, in axial label and radius order. -/
def physicalFamilyState {d : V} (g : P → BasedFrame d) (u : P → V) (j r : ℝ) :=
  realAugmentedPoint (rotationReading (fun q => (g q).state) u ![r,j])

/-- Agreement with the chart based at each positive meridian mark supplies both ODEs
for the same physical state, and identifies it with the twenty readings of that chart. -/
theorem physical_family_equations {d : V} (g : P → BasedFrame d) (u : P → V) (s t : Generator 0)
    (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (push : ∀ y : P,0<y 0 → forwardMatch (g y) s t)
    (agree : ∀ y : P,0<y 0 → MeridianChartAgreement (g y) (fun q => (g q).state) u s t y)
    (r j : ℝ) (pr : 0<r) :
    let z := physicalFamilyState g u
    let F := stateField d (dot s.spin s.spin)
    z j r=normMark (g ![r,j]) t r ∧ HasDerivAt (z j) (r⁻¹ • F 0 (z j r)) r ∧
      HasDerivAt (fun i => z i r) (r⁻¹ • F 1 (z j r)) j := by
  intro z F
  let y : P := ![r,j]
  have val : u y=chartMeridianVelocity (g y) t (g y).point := by
    simpa only [Function.comp_apply,placed_meridian_slice_mark] using (agree y pr).2.self_of_nhds
  have vel := chart_velocity_material_value (g y) s t r pr pos inj (push y pr)
  rw [←val] at vel
  have jets := chart_agreement_meridian_jets g u s t y pr pos inj (agree y pr) (push y pr) vel
  refine ⟨?_,meridian_slice_derivatives _ F pr.ne' (jets.1.differentiableAt (by norm_num)) jets.2⟩
  funext i
  cases i with
  | inl i => rfl
  | inr i => exact congrArg (fun w : V => w i/r) val

/-- An outward mixed axial-stationary limit of a coherent family of physical meridian
charts forces a regular logarithmic cylinder in every original chart. Both spin
and squared-speed proportionalities hold as germs in three material dimensions. -/
theorem outward_meridian_cylinders {d : V} (g : P → BasedFrame d) (u : P → V) (s t : Generator 0)
    (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (ns : s.spin≠0) (nt : t.spin≠0) (ps : dot s.spin s.translation=0) (pt : dot t.spin t.translation=0)
    {k l a b h c : ℝ} (slope : k≠0 ∨ l≠0)
    (push : ∀ y : P,0<y 0 → forwardMatch (g y) s t)
    (agree : ∀ y : P,0<y 0 → MeridianChartAgreement (g y) (fun q => (g q).state) u s t y)
    (meas : ∀ y : P,0<y 0 → speedSq s (g y).chart.base.coords=(y 0)^2*dot s.spin s.spin)
    (slopes : ∀ y : P,0<y 0 → forceSlope (placed (g y).chart) s (g y).chart.base.coords=k ∧
      forceSlope (inverseCoord (g y).chart) t (g y).point=l)
    {o : AugmentedIndex → ℝ} {j₀ : ℝ} (ray : Tendsto (physicalFamilyState g u j₀) atTop (𝓝 o))
    (block : cylindricalMatrix d (dot s.spin s.spin) o=mixedStrainBlock a b h c) (mix : h≠0)
    (zf : stateField d (dot s.spin s.spin) 1 o=0) :
    ∀ r : ℝ,0<r → ∀ j : ℝ,let f := g ![r,j]
      physicalFamilyState g u j r=o ∧ Nonempty (MarkedCylinder f.chart) ∧ ∃ v : ℝ,0<v ∧ ∀ᶠ x in 𝓝 f.chart.base.coords,
        fderiv ℝ (placed f.chart) x s.spin=v • t.spin ∧ speedSq s x=v*speedSq t (placed f.chart x) := by
  have eqs := physical_family_equations g u s t pos inj push agree
  let y : P := ![1,j₀]
  have seed : physicalFamilyState g u j₀ 1∈actualLocus d (dot s.spin s.spin) (dot t.spin t.spin) k l :=
    ⟨g y,s,t,1,one_pos,ns,nt,rfl,rfl,ps,pt,push y one_pos,meas y one_pos,(slopes y one_pos).1,
      (slopes y one_pos).2,(eqs 1 j₀ one_pos).1⟩
  have rigid := outward_half_plane_rigidity pos inj slope block mix zf one_pos _ ray seed
    (fun r hr j => (eqs r j hr).2.1) (fun r hr j => (eqs r j hr).2.2)
  intro r pr j f
  have reading := (eqs r j pr).1.symm.trans (rigid r pr j)
  have pres := slopes ![r,j] pr
  exact ⟨rigid r pr j,cylinder_of_axial_slots f s t pos inj pr.ne' ns nt ps pt
    (measured_rotation_off_axis s _ pr.ne' ns (meas ![r,j] pr)) (push ![r,j] pr)
    (by simpa only [f,pres.1,pres.2] using slope)
    (fun i => congrFun ((congrArg (stateField d (dot s.spin s.spin) 1) reading).trans zf) (.inl i))⟩

end
end Ericksen.Plane.CylinderModes
