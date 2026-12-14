import Ericksen.CylindricalStressDivergence

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Compatibility Matrix
open scoped ContDiff

/-- Contraction of the measured forward divergence at the origin gives radius
times the original material force in the corresponding ruler direction. -/
theorem marked_force_value {d : V} (f : BasedFrame d) (s t : Generator 0) {r : ℝ}
    (hr : 0<r) (ns : s.spin≠0) (pure : dot s.spin s.translation=0) (pos : ∀ i,0<d i)
    (inj : Function.Injective d) (push : forwardMatch f s t)
    (rad : speedSq s f.chart.base.coords=r^2*dot s.spin s.spin) (i : Fin 3) :
    let D := physicalDirections f s r
    forceReading false i (readCartesianState d (dot s.spin s.spin) (normMark f t r)).1.1=
      r*dot (divergence (pullMetric (placed f.chart)) f.chart.base.coords) (D i) := by
  intro D
  rw [physical_cartesian_reading f s t hr ns pure pos inj push rad]
  have ort := mul_eq_one_comm.mp ((gram_unit_matrix _).mp (physical_directions_gram f s hr ns pure pos inj rad))
  have eq := (normalized_force_germ f false hr.ne' D ort).self_of_nhds i
  rw [ruler_point_zero] at eq
  exact (measured_force false _ ((normalized_gram_smooth f hr.ne' D).self_of_nhds.differentiableAt (by simp)) i).trans eq

/-- A differentiable source pressure in balance with a smooth placement has
two continuous derivatives at each point of the balance germ. -/
theorem smooth_material_pressure (c : Chart) {x : V} (hx : x∈c.source) {p : V → ℝ}
    (bal : pressureBalances (pullMetric (placed c)) p x) : ContDiffAt ℝ 2 p x := by
  have pr := (pressure_iff_primitive _ _ _).mp bal
  apply contDiffAt_succ_iff_hasFDerivAt.mpr
  refine ⟨_,⟨_,pr,fun _ h => h⟩,?_⟩
  apply ContDiffAt.sum; intro i _
  apply ContDiffAt.smul _ contDiffAt_const
  exact ContDiffAt.sum fun j _ => ((material_gram_smooth c hx i j).fderiv_right (m:=1) (by decide)).clm_apply contDiffAt_const

/-- The forward meridian force on the actual rebased patch is the differential
of one physical pressure on both normalized meridian fields. Its Hessian exists at the mark. -/
theorem meridian_pressure_patch {d : V} (f : BasedFrame d) (s t : Generator 0) (y : P)
    (hy : 0<y 0) (pos : ∀ i,0<d i) (inj : Function.Injective d) (ss : s.spin≠0)
    (pure : dot s.spin s.translation=0) (push : forwardMatch f s t)
    (rad : speedSq s f.chart.base.coords=(y 0)^2*dot s.spin s.spin) :
    let G := dot s.spin s.spin
    ∃ (p : P → ℝ) (Ξ : P → AugmentedIndex → ℝ), ContDiffAt ℝ 2 p y ∧
      Ξ y=normMark f t (y 0) ∧ DifferentiableAt ℝ Ξ y ∧
      (∀ b,fderiv ℝ Ξ y (meridianInputField b y)=stateField d G b (Ξ y)) ∧
      ∀ᶠ q in 𝓝 y,∀ i : Fin 2, forceReading false (meridianAxis i) (readCartesianState d G (Ξ q)).1.1=
        fderiv ℝ p q (meridianInputField i q) := by
  intro G
  let D := physicalDirections f s (y 0)
  obtain ⟨p,_,bal,_⟩ := metric_pressures_of_incompressible f.chart f.inc
  obtain ⟨g,u,gy,agreement,reb⟩ := local_meridian_chart_family f s t y
  let Ξ := realAugmentedPoint ∘ rotationReading (fun q => (g q).state) u
  let X := sourceMeridianSlice f s y
  let H := placedMeridianSlice f s y
  have val : u y=chartMeridianVelocity f t f.point := by
    simpa [Function.comp_apply,placed_meridian_slice_mark] using agreement.2.self_of_nhds
  have vel := chart_velocity_material_value f s t (y 0) hy pos inj push
  have jets := chart_agreement_meridian_jets g u s t y hy pos inj (gy ▸ agreement) (gy ▸ push)
    (by rw [gy,val]; exact vel)
  have reg := smooth_material_pressure f.chart f.chart.hasBase bal
  have sy : X y=f.chart.base.coords := source_meridian_slice_mark ..
  refine ⟨p ∘ X,Ξ,(sy.symm ▸ reg).comp y ((source_meridian_slice_smooth f s y).contDiffAt.of_le (by decide)),?_,jets.1.differentiableAt (by decide),jets.2,?_⟩
  · dsimp [Ξ,realAugmentedPoint,rotationReading,normMark]; rw [gy,val]
  have positive : ∀ᶠ q : P in 𝓝 y,0<q 0 := (isOpen_lt continuous_const (continuous_apply 0)).mem_nhds hy
  have src : Tendsto X (𝓝 y) (𝓝 f.chart.base.coords) := source_meridian_slice_mark f s y ▸
    (source_meridian_slice_smooth f s y).continuous.continuousAt.tendsto
  filter_upwards [positive,reb,orientation_of_rebases f g s y hy pos inj reb,agreement.2,
    src.eventually (eventually_eventually_nhds.mpr push),src.eventually bal] with q hq rb orient uv mov pq
  obtain ⟨hx,chart,axes⟩ := rb
  have mark : (g q).chart.base.coords=X q := by rw [chart]; rfl
  have point : (g q).point=H q := by unfold BasedFrame.point; rw [chart]; rfl
  have vq : u q=chartMeridianVelocity (g q) t (g q).point := by rw [point]; simpa [Function.comp_apply,chartMeridianVelocity,axes,H] using uv
  have xi : Ξ q=normMark (g q) t (q 0) := by dsimp [Ξ,realAugmentedPoint,rotationReading,normMark]; rw [vq]
  have pushq : forwardMatch (g q) s t := by unfold forwardMatch; rw [chart]; exact mov
  have dir := constant_meridian_ruler f (g q) s y q hy.ne' hq.ne' (fun h => ss (dotProduct_self_eq_zero.mp h)) pure mark orient
  have radq : speedSq s (g q).chart.base.coords=(q 0)^2*dot s.spin s.spin := by
    unfold speedSq at rad ⊢
    rw [mark,slice_pure_velocity f s y q hy.ne' (fun e => ss (dotProduct_self_eq_zero.mp e)) pure]
    change dotProduct ((q 0/y 0) • _) ((q 0/y 0) • _) = _
    rw [smul_dotProduct,dotProduct_smul]
    change q 0/y 0*(q 0/y 0*dot (s.field f.chart.base.coords) (s.field f.chart.base.coords))=_
    rw [rad]; field_simp [hy.ne']; ring
  intro i
  rw [xi,marked_force_value _ s t hq ss pure pos inj pushq radq,dir,mark,chart]
  rw [fderiv_comp _ pq.1 ((source_meridian_slice_smooth f s y).contDiffAt.differentiableAt (by decide)),
    ContinuousLinearMap.comp_apply,slice_ruler_inputs,map_smul,smul_eq_mul,differential_basis_sum]
  congr 1
  change (∑ j,divergence (pullMetric (placed f.chart)) (X q) j*D (meridianAxis i) j)=_
  apply Finset.sum_congr rfl; intro j _; rw [pq.2 j]

end
end Ericksen.Plane.CylinderModes
