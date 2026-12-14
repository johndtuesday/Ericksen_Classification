import Ericksen.PressureCartesianPiola
import Ericksen.PressureSpeedFlux

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Compatibility Matrix

/-- The three fixed-ruler components of the material Piola current recover
the actual cofactor flux at one physical state, with the radius and both
metric determinants accounted for. -/
theorem pressure_physical_flux_reading {d : V} (f : BasedFrame d) (s t : Generator 0) {r : ℝ}
    (hr : 0<r) (ns : s.spin≠0) (nt : t.spin≠0) (sp : dot s.spin s.translation=0)
    (tp : dot t.spin t.translation=0) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (push : forwardMatch f s t) (rad : speedSq s f.chart.base.coords=r^2*dot s.spin s.spin) :
    let G := dot s.spin s.spin
    let D : Mat := physicalDirections f s r
    let x := normMark f t r
    let U := piolaFlux (placed f.chart) (pressureSpeedGradient t) f.chart.base.coords
    ∀ i,G*r*pressureSpeedFlux d G i x=(∏ j,d j)*(D.mulVec U) i := by
  intro G D x U
  let C := cylindricalMatrix d G x
  let A := placedRows f D
  let J := jac (placed f.chart) f.chart.base.coords
  have gram : C=A*A.transpose := placed_rows_gram f s t hr pos inj push
  have rel : J.mulVec U=pressureSpeedGradient t f.point :=
    (mat_action ..).trans (pressure_piola_related _ f.inc.1 t).self_of_nhds
  have ort : D.transpose*D=1 := mul_eq_one_comm.mp ((gram_unit_matrix _).mp (physical_directions_gram f s hr ns sp pos inj rad))
  have rows : A.transpose=J*D.transpose := by
    ext i j
    change fderiv ℝ (placed f.chart) f.chart.base.coords (D j) i=_
    rw [←mat_action]; rfl
  have forc := physical_speed_covector f s t hr ns sp pos inj push
  change (G*r) • speedCovector d G x=(-2:ℝ) • A.mulVec (t.rotation (t.field f.point)) at forc
  have ortU : D.transpose.mulVec (D.mulVec U)=U := by rw [mulVec_mulVec,ort,one_mulVec]
  have idn : C.mulVec (D.mulVec U)=(G*r) • speedCovector d G x := by
    rw [forc,←mulVec_smul,gram,←mulVec_mulVec,rows,←mulVec_mulVec,ortU,rel]; rfl
  have mem : x∈actualLocus d G (dot t.spin t.spin) (forceSlope (placed f.chart) s f.chart.base.coords) (forceSlope (inverseCoord f.chart) t f.point) :=
    ⟨f,s,t,r,hr,ns,nt,rfl,rfl,sp,tp,push,rad,rfl,rfl,rfl⟩
  have det : C.det=∏ j,d j := actual_strain_determinant pos inj mem
  have e := congrArg (fun z : V => C.adjugate.mulVec z) idn
  change C.adjugate.mulVec (C.mulVec (D.mulVec U))=C.adjugate.mulVec ((G*r) • _) at e
  rw [mulVec_mulVec,adjugate_mul,smul_mulVec_assoc,one_mulVec,det,mulVec_smul] at e
  intro i; exact congrFun e.symm i

/-- One rebase family on an open physical meridian supplies both normalized
velocities and the cofactor flux readings of the same original Cartesian
current in a common fixed orthonormal ruler. -/
theorem pressure_flux_rebased_patch {d : V} (f : BasedFrame d) (s t : Generator 0) (y : P)
    (hy : 0<y 0) (ns : s.spin≠0) (nt : t.spin≠0) (sp : dot s.spin s.translation=0)
    (tp : dot t.spin t.translation=0) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (push : forwardMatch f s t) (rad : speedSq s f.chart.base.coords=(y 0)^2*dot s.spin s.spin) :
    let G := dot s.spin s.spin
    let D : Mat := physicalDirections f s (y 0)
    let U := piolaFlux (placed f.chart) (pressureSpeedGradient t)
    ∃ Ξ : P → AugmentedIndex → ℝ,Ξ y=normMark f t (y 0) ∧ DifferentiableAt ℝ Ξ y ∧
      (∀ i,fderiv ℝ Ξ y (meridianInputField i y)=stateField d G i (Ξ y)) ∧
      ∀ᶠ q in 𝓝 y,∀ i,G*(q 0)*pressureSpeedFlux d G i (Ξ q)=
        (∏ j,d j)*(D.mulVec (U (sourceMeridianSlice f s y q))) i := by
  intro G D U
  obtain ⟨g,u,gy,agreement,reb⟩ := local_meridian_chart_family f s t y
  let Ξ := realAugmentedPoint ∘ rotationReading (fun q => (g q).state) u
  let X := sourceMeridianSlice f s y
  let M := placedMeridianSlice f s y
  have val : u y=chartMeridianVelocity f t f.point := by
    simpa [Function.comp_apply,placed_meridian_slice_mark] using agreement.2.self_of_nhds
  have jets := chart_agreement_meridian_jets g u s t y hy pos inj (gy ▸ agreement) (gy ▸ push)
    (by rw [gy,val]; exact chart_velocity_material_value f s t _ hy pos inj push)
  refine ⟨Ξ,?_,jets.1.differentiableAt (by decide),jets.2,?_⟩
  · dsimp [Ξ,realAugmentedPoint,rotationReading,normMark]; rw [gy,val]
  have pr : ∀ᶠ q : P in 𝓝 y,0<q 0 := (isOpen_lt continuous_const (continuous_apply 0)).mem_nhds hy
  have src : Tendsto X (𝓝 y) (𝓝 f.chart.base.coords) := source_meridian_slice_mark f s y ▸
    (source_meridian_slice_smooth f s y).continuous.continuousAt.tendsto
  have ng : G≠0 := fun h => ns (dotProduct_self_eq_zero.mp h)
  filter_upwards [pr,reb,orientation_of_rebases f g s y hy pos inj reb,agreement.2,
    src.eventually (eventually_eventually_nhds.mpr push)] with q hq rb orient uv mov
  obtain ⟨hx,chart,axes⟩ := rb
  have mark : (g q).chart.base.coords=X q := by rw [chart]; rfl
  have point : (g q).point=M q := by unfold BasedFrame.point; rw [chart]; rfl
  have vq : u q=chartMeridianVelocity (g q) t (g q).point := by rw [point]; simpa [Function.comp_apply,chartMeridianVelocity,axes,M] using uv
  have xi : Ξ q=normMark (g q) t (q 0) := by dsimp [Ξ,realAugmentedPoint,rotationReading,normMark]; rw [vq]
  have pq : forwardMatch (g q) s t := by unfold forwardMatch; rw [chart]; exact mov
  have dir := constant_meridian_ruler f (g q) s y q hy.ne' hq.ne' ng sp mark orient
  have radq : speedSq s (g q).chart.base.coords=(q 0)^2*G := by
    unfold speedSq at rad ⊢
    rw [mark,slice_pure_velocity f s y q hy.ne' ng sp]
    change dotProduct ((q 0/y 0) • _) ((q 0/y 0) • _) = _
    rw [smul_dotProduct,dotProduct_smul]
    change q 0/y 0*(q 0/y 0*dot (s.field f.chart.base.coords) (s.field f.chart.base.coords))=_
    rw [rad]; dsimp [G]; field_simp [hy.ne']; ring
  have read := pressure_physical_flux_reading (g q) s t hq ns nt sp tp pos inj pq radq
  dsimp only at read
  rw [←xi,dir,mark,chart] at read
  exact read

end
end Ericksen.Plane.CylinderModes
