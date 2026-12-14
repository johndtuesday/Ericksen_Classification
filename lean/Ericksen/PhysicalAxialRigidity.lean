import Ericksen.ResonantAxialAmplitudes

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Frame Cartesian Compatibility

/-- Axial differentiation followed by projection gives the free axial field at all
actual states on one common tail of the band. -/
theorem uniform_actual_axial_equation {ι : Type*} [Fintype ι] {S : Set (ι → ℝ)} {o}
    (C : IdealTangentChart S o) {Z : (ι → ℝ) → (ι → ℝ)} {K : Set ℝ} {z : ℝ → ℝ → (ι → ℝ)}
    (back : ∀ᶠ r in atTop,∀ j∈K,z j r=chartParam C (exteriorProjection C (z j) r))
    (ode : axialBandEquation K z Z) :
    axialBandEquation K (fun j => exteriorProjection C (z j)) (chartField C Z) := by
  filter_upwards [back,ode] with r eq hr
  intro j hj
  change HasDerivAt (fun y => C.project (z y r-o)) (r⁻¹ • C.project (Z (chartParam C (exteriorProjection C (z j) r)))) j
  rw [← eq j hj,← map_smul]
  exact C.project.hasFDerivAt.comp_hasDerivAt j ((hr j hj).sub_const o)

/-- The reconstructed parametrization into the original state space is injective on a neighborhood. -/
theorem reconstructed_stable_injective {ι S₀ : Type*} [Fintype ι] [NormedAddCommGroup S₀] [NormedSpace ℝ S₀]
    {S : Set (ι → ℝ)} {o} (C : IdealTangentChart S o) {F : S₀ → idealTangent S o}
    (cont : ContinuousAt F 0) (mark : F 0=0) {R V} (lift : trappedRadialLift F R V) :
    ∃ U∈𝓝 (0:S₀), InjOn (chartParam C ∘ F) U := by
  obtain ⟨_,_,q,_,_,left,_⟩ := lift univ univ_mem
  have tgt : (0 : ι → ℝ)∈C.chart.target := C.mark ▸ C.chart.map_source C.source
  have inc := (idealTangent S o).subtypeL.continuous.tendsto' 0 0 (map_zero _)
  have mem := (inc.comp (show Tendsto F (𝓝 0) (𝓝 0) from mark ▸ cont.tendsto)).eventually_mem (C.chart.open_target.mem_nhds tgt)
  refine ⟨{u | q (F u)=u ∧ (F u).val∈C.chart.target},left.and mem,?_⟩
  intro x hx y hy h
  have eq : F x=F y := Subtype.ext (C.chart.symm.injOn hx.2 hy.2 h)
  exact hx.1.symm.trans ((congrArg q eq).trans hy.1)

set_option maxHeartbeats 3000000 in
/-- The two physical normalized field equations force constant slow and affine fast amplitudes. -/
theorem physical_outward_axial_rigidity {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l a b h c : ℝ} {o} (mem : o∈actualLocus d G H k l)
    (block : cylindricalMatrix d G o=mixedStrainBlock a b h c) (mix : h≠0)
    (rf : stateField d G 0 o=0) (zf : stateField d G 1 o=0) (C : IdealTangentChart (actualLocus d G H k l) o) :
    let A := (physicalOperator pos inj G H k l o 0 rf).toContinuousLinearMap
    ∃ (F : stableDomain A → idealTangent (actualLocus d G H k l) o)
      (Q : slowSpace A →L[ℝ] slowSpace A →L[ℝ] fastSpace A), AnalyticAt ℝ F 0 ∧ F 0=0 ∧
      (∃ U∈𝓝 (0:stableDomain A),InjOn (chartParam C ∘ F) U) ∧
      ∀ (K : Set ℝ) (j₀ : ℝ) (D M : ℝ) (z : ℝ → ℝ → AugmentedIndex → ℝ),
      Convex ℝ K → j₀∈K → (∀ j∈K,‖j-j₀‖≤D) → 0≤M → Tendsto (z j₀) atTop (𝓝 o) →
      (∀ᶠ r in atTop,∀ j∈K,DifferentiableAt ℝ (fun y => z y r) j ∧ ‖deriv (fun y => z y r) j‖≤M*r⁻¹) →
      (∀ᶠ r in atTop,∀ j∈K,z j r∈actualLocus d G H k l) →
      (∀ᶠ r in atTop,∀ j∈K,HasDerivAt (z j) (r⁻¹ • stateField d G 0 (z j r)) r) →
      (∀ᶠ r in atTop,∀ j∈K,HasDerivAt (fun y => z y r) (r⁻¹ • stateField d G 1 (z j r)) j) →
      ∃ (b₀ : ℝ) (α : slowSpace A) (β₀ β₁ : fastSpace A), 0<b₀ ∧
        ∀ j∈K,∀ r>b₀,z j r=chartParam C (F (stableExteriorRay Q α (β₀+j • β₁) r)) := by
  intro A
  obtain ⟨F,Q,ana,mark,_,_,lift⟩ := physical_trapped_stable_chart pos inj mem block mix rf zf C
  change trappedRadialLift F (chartField C (stateField d G 0)) (normalVelocity A Q) at lift
  rw [show normalVelocity A Q=(fun u => (-u.1,(-2:ℝ) • u.2+Q u.1 u.1)) from funext (normalVelocity_formula A Q)] at lift
  refine ⟨F,Q,ana,mark,reconstructed_stable_injective C ana.continuousAt mark lift,?_⟩
  intro K k₀ D M z cv center width hn ray bd hm rad axial
  have lim := axial_derivative_uniform_limit cv center width hn ray bd
  obtain ⟨pl,pr⟩ := uniform_actual_projection C lim hm rad
  have back := pr.mono fun r h j hj => (h j hj).1
  have dz := uniform_actual_axial_equation C back axial
  obtain ⟨reg,zero,_,_⟩ := physical_chart_field_laws pos inj C 1 zf
  obtain ⟨α,β,v,rep⟩ := trapped_axial_band_normal_form cv center Q lift pl
    (pr.mono fun r hr j hj => (hr j hj).2) dz reg.contDiffAt zero
  obtain ⟨b₀,all⟩ := eventually_atTop.mp (back.and rep)
  exact ⟨max b₀ 1,α,β,v,lt_of_lt_of_le zero_lt_one (le_max_right ..),fun j hj r hr =>
    let h := all r ((le_max_left ..).trans hr.le)
    (h.1 j hj).trans (congrArg (chartParam C) (h.2 j hj))⟩
end
end Ericksen.Plane.CylinderModes
