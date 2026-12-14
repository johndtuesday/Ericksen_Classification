import Ericksen.ClosureCylinderReadings

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Matrix Local Phase Frame Cartesian Compatibility

/-- The same cylinder presentation gives a marked cylinder on every sufficiently
nearby rebased chart. Both poses and all five parameters can be retained. -/
theorem cylinder_rebase_near {c : Chart} (m : MarkedCylinder c) :
    ∀ᶠ x in 𝓝 c.base.coords,∀ hx : x∈c.source,Nonempty (MarkedCylinder (c.rebase x hx)) := by
  have mp : map (m.g.act ∘ F3.source) (𝓝 m.o)=𝓝 c.base.coords := by
    rw [←Filter.map_map,F3.source_map_nhds _ m.regular,m.g.map_act]
    exact congrArg nhds m.mark
  rw [←mp]
  change ∀ᶠ q in 𝓝 m.o,∀ hx : m.g.act (F3.source q)∈c.source,_
  filter_upwards [(isOpen_lt continuous_const (continuous_apply 0)).mem_nhds m.regular,
    eventually_eventually_nhds.mpr m.row] with q reg row
  intro hx
  exact ⟨⟨m.A,m.M,m.K,m.E,m.R,m.positive,m.radius,m.volume,m.g,m.h,q,reg,rfl,row⟩⟩

/-- The actual radial field vanishes along a whole measured meridian patch of
the specified physical cylinder. Its axial tangent is the physical axial field. -/
theorem cylinder_radial_zero_patch {d : V} (f : BasedFrame d) (m : MarkedCylinder f.chart)
    (s t : Generator 0) (y : P) (hy : 0<y 0) (ns : s.spin≠0) (nt : t.spin≠0)
    (sp : dot s.spin s.translation=0) (tp : dot t.spin t.translation=0)
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (push : forwardMatch f s t)
    (rad : speedSq s f.chart.base.coords=(y 0)^2*dot s.spin s.spin) :
    let G := dot s.spin s.spin
    ∃ Ξ : P → AugmentedIndex → ℝ,Ξ y=normMark f t (y 0) ∧ DifferentiableAt ℝ Ξ y ∧
      fderiv ℝ Ξ y (meridianInputField 1 y)=stateField d G 1 (Ξ y) ∧
      (stateField d G 0 ∘ Ξ) =ᶠ[𝓝 y] fun _ => 0 := by
  intro G
  obtain ⟨g,u,gy,agreement,reb⟩ := local_meridian_chart_family f s t y
  let Ξ := realAugmentedPoint ∘ rotationReading (fun q => (g q).state) u
  let X := sourceMeridianSlice f s y
  have val : u y=chartMeridianVelocity f t f.point := by
    simpa [Function.comp_apply,placed_meridian_slice_mark] using agreement.2.self_of_nhds
  have jets := chart_agreement_meridian_jets g u s t y hy pos inj (gy ▸ agreement) (gy ▸ push)
    (by rw [gy,val]; exact chart_velocity_material_value f s t _ hy pos inj push)
  refine ⟨Ξ,?_,jets.1.differentiableAt (by decide),jets.2 1,?_⟩
  · dsimp [Ξ,realAugmentedPoint,rotationReading,normMark]; rw [gy,val]
  have pr : ∀ᶠ q : P in 𝓝 y,0<q 0 := (isOpen_lt continuous_const (continuous_apply 0)).mem_nhds hy
  have src : Tendsto X (𝓝 y) (𝓝 f.chart.base.coords) := source_meridian_slice_mark f s y ▸
    (source_meridian_slice_smooth f s y).continuous.continuousAt.tendsto
  have ng : G≠0 := fun h => ns (dotProduct_self_eq_zero.mp h)
  filter_upwards [pr,reb,agreement.2,src.eventually (eventually_eventually_nhds.mpr push),
    src.eventually (cylinder_rebase_near m)] with q hq rb uv mov model
  obtain ⟨hx,chart,axes⟩ := rb
  have mark : (g q).chart.base.coords=X q := by rw [chart]; rfl
  have point : (g q).point=placedMeridianSlice f s y q := by unfold BasedFrame.point; rw [chart]; rfl
  have vq : u q=chartMeridianVelocity (g q) t (g q).point := by rw [point]; simpa [Function.comp_apply,chartMeridianVelocity,axes] using uv
  have xi : Ξ q=normMark (g q) t (q 0) := by dsimp [Ξ,realAugmentedPoint,rotationReading,normMark]; rw [vq]
  have pq : forwardMatch (g q) s t := by unfold forwardMatch; rw [chart]; exact mov
  have radq : speedSq s (g q).chart.base.coords=(q 0)^2*G := by
    unfold speedSq at rad ⊢
    rw [mark,slice_pure_velocity f s y q hy.ne' ng sp]
    change dotProduct ((q 0/y 0) • _) ((q 0/y 0) • _) = _
    rw [smul_dotProduct,dotProduct_smul]
    change q 0/y 0*(q 0/y 0*dot (s.field f.chart.base.coords) (s.field f.chart.base.coords))=_
    rw [rad]; field_simp [hy.ne']; ring
  let k := forceSlope (placed (g q).chart) s (g q).chart.base.coords
  let l := forceSlope (inverseCoord (g q).chart) t (g q).point
  have cw : cylinderWitnessMark d G (dot t.spin t.spin) k l (Ξ q) :=
    ⟨g q,s,t,q 0,hq,ns,nt,rfl,rfl,sp,tp,pq,radq,rfl,rfl,xi,by change Nonempty (MarkedCylinder (g q).chart); rw [chart]; exact model hx⟩
  exact cylinder_witness_zero pos inj cw

/-- The affine bracket gives all twenty axial zeros at a regular physical
cylinder, including the three velocity rows. No pressure sign is needed. -/
theorem cylinder_witness_axial_zero {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l x} (cyl : cylinderWitnessMark d G H k l x) : stateField d G 1 x=0 := by
  have rf := cylinder_witness_zero pos inj cyl
  have bracket := actual_state_bracket pos inj (witnessedMark_actual cyl)
  obtain ⟨f,s,t,r,hr,ns,nt,sg,_,sp,tp,push,rad,_,_,marked,⟨m⟩⟩ := cyl
  subst G; subst x
  let y : P := ![r,0]
  obtain ⟨Ξ,base,diff,ax,near⟩ := cylinder_radial_zero_patch f m s t y hr ns nt sp tp pos inj push rad
  have deriv := near.fderiv_eq (𝕜:=ℝ)
  rw [fderiv_comp y (state_field_analytic d _ 0 _).differentiableAt diff,fderiv_const] at deriv
  have zero := DFunLike.congr_fun deriv (meridianInputField 1 y)
  simp only [ContinuousLinearMap.comp_apply,ax,base,ContinuousLinearMap.zero_apply] at zero
  change fderiv ℝ (stateField d (dot s.spin s.spin) 0) (normMark f t r) (stateField d (dot s.spin s.spin) 1 (normMark f t r))=0 at zero
  simpa only [lieReading,rf,map_zero,zero,sub_self] using bracket.symm

end
end Ericksen.Plane.CylinderModes
