import Ericksen.UniformExteriorBand

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Frame Cartesian Compatibility
variable {X Y J : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem uniform_actual_amplitudes {ι : Type*} [Fintype ι] {S : Set (ι → ℝ)} {o}
    (C : IdealTangentChart S o) {V : (ι → ℝ) → (ι → ℝ)} {F : X×Y → idealTangent S o}
    (cont : ContinuousAt F 0) (mark : F 0=0) (Q : X →L[ℝ] X →L[ℝ] Y)
    (lift : trappedRadialLift F (chartField C V) (fun u => (-u.1,(-2:ℝ) • u.2+Q u.1 u.1)))
    {K : Set J} {z : J → ℝ → (ι → ℝ)} (lim : uniformRadialLimit K z o) (mem : ∀ᶠ r in atTop, ∀ j∈K,z j r∈S)
    (ode : ∀ᶠ r in atTop, ∀ j∈K,HasDerivAt (z j) (r⁻¹ • V (z j r)) r) :
    ∃ b : ℝ, 0<b ∧ ∀ j∈K,∃! p : X×Y, ∀ r>b,z j r=chartParam C (F (stableExteriorRay Q p.1 p.2 r)) := by
  obtain ⟨pl,pr⟩ := uniform_actual_projection C lim mem ode
  obtain ⟨b,bpos,rep⟩ := uniform_exterior_amplitudes Q lift pl (pr.mono fun r hr j hj => (hr j hj).2)
  obtain ⟨c,back⟩ := eventually_atTop.mp pr
  obtain ⟨_,_,q,_,_,left,_⟩ := lift univ univ_mem
  have tending (p : X×Y) : Tendsto (fun r => F (stableExteriorRay Q p.1 p.2 r)) atTop (𝓝 0) :=
    (mark ▸ cont.tendsto).comp (stableExteriorRay_tendsto Q p.1 p.2)
  refine ⟨max b c,bpos.trans_le (le_max_left ..),?_⟩
  intro j hj
  obtain ⟨p,hp,_⟩ := rep j hj
  have matchRay r (hr : max b c<r) := (back r ((le_max_right b c).trans hr.le) j hj).1.trans
    (congrArg (chartParam C) (hp r ((le_max_left b c).trans_lt hr)))
  refine ⟨p,matchRay,?_⟩
  intro v hv
  exact exterior_chart_amplitudes_unique left Q (chartParam_germ_injective C (tending v) (tending p)
    ((eventually_gt_atTop (max b c)).mono fun r hr => (hv r hr).symm.trans (matchRay r hr)))

set_option maxHeartbeats 3000000 in
/-- One limiting actual ray and the axial C/r bound place a whole bounded convex
band of actual labels in the resonant exterior normal form beyond one common radius. -/
theorem physical_outward_band {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l a b h c : ℝ} {o} (mem : o∈actualLocus d G H k l)
    (block : cylindricalMatrix d G o=mixedStrainBlock a b h c) (mix : h≠0)
    (rf : stateField d G 0 o=0) (zf : stateField d G 1 o=0) (C : IdealTangentChart (actualLocus d G H k l) o) :
    let A := (physicalOperator pos inj G H k l o 0 rf).toContinuousLinearMap
    ∃ (F : stableDomain A → idealTangent (actualLocus d G H k l) o)
      (Q : slowSpace A →L[ℝ] slowSpace A →L[ℝ] fastSpace A), AnalyticAt ℝ F 0 ∧ F 0=0 ∧
      ∀ (K : Set ℝ) (j₀ : ℝ) (D M : ℝ) (z : ℝ → ℝ → AugmentedIndex → ℝ),
      Convex ℝ K → j₀∈K → (∀ j∈K,‖j-j₀‖≤D) → 0≤M → Tendsto (z j₀) atTop (𝓝 o) →
      (∀ᶠ r in atTop,∀ j∈K,DifferentiableAt ℝ (fun y => z y r) j ∧ ‖deriv (fun y => z y r) j‖≤M*r⁻¹) →
      (∀ᶠ r in atTop,∀ j∈K,z j r∈actualLocus d G H k l) →
      (∀ᶠ r in atTop,∀ j∈K,HasDerivAt (z j) (r⁻¹ • stateField d G 0 (z j r)) r) →
      ∃ b₀ : ℝ, 0<b₀ ∧ ∀ j∈K,∃! p : stableDomain A,
        ∀ r>b₀,z j r=chartParam C (F (stableExteriorRay Q p.1 p.2 r)) := by
  intro A
  obtain ⟨F,Q,ana,mark,_,_,lift⟩ := physical_trapped_stable_chart pos inj mem block mix rf zf C
  change trappedRadialLift F (chartField C (stateField d G 0)) (normalVelocity A Q) at lift
  rw [show normalVelocity A Q=(fun u => (-u.1,(-2:ℝ) • u.2+Q u.1 u.1)) from funext (normalVelocity_formula A Q)] at lift
  refine ⟨F,Q,ana,mark,?_⟩
  intro K j₀ D M z cv center width hn ray bd hm ode
  exact uniform_actual_amplitudes C ana.continuousAt mark Q lift (axial_derivative_uniform_limit cv center width hn ray bd) hm ode
end
end Ericksen.Plane.CylinderModes
