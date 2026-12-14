import Ericksen.ActualExteriorProjection

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Frame Cartesian Compatibility
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The representation and its uniqueness lift from the projected field back to the
original augmented state. The actual-locus hypothesis is used to reconstruct that state. -/
theorem actual_exterior_amplitudes {ι : Type*} [Fintype ι] {S : Set (ι → ℝ)} {o : ι → ℝ}
    (C : IdealTangentChart S o) {V : (ι → ℝ) → (ι → ℝ)} {F : X×Y → idealTangent S o}
    (cont : ContinuousAt F 0) (mark : F 0=0) (Q : X →L[ℝ] X →L[ℝ] Y)
    (lift : trappedRadialLift F (chartField C V) (fun u => (-u.1,(-2:ℝ) • u.2+Q u.1 u.1)))
    {z} (h : actualExteriorState S V o z) :
    ∃! p : X×Y, z =ᶠ[atTop] (fun r => chartParam C (F (stableExteriorRay Q p.1 p.2 r))) := by
  obtain ⟨proj,back⟩ := actual_exterior_projection C h
  obtain ⟨p,hp,unique⟩ := trapped_exterior_amplitudes Q lift proj
  have lim (a : X×Y) : Tendsto (fun r => F (stableExteriorRay Q a.1 a.2 r)) atTop (𝓝 0) :=
    (mark ▸ cont.tendsto).comp (stableExteriorRay_tendsto Q a.1 a.2)
  refine ⟨p,back.trans (hp.mono fun r eq => congrArg (chartParam C) eq),?_⟩
  intro v same
  exact unique v (chartParam_germ_injective C proj.1 (lim v) (back.symm.trans same))

set_option maxHeartbeats 3000000 in
/-- The physical hypotheses give the free-field equivalence and uniqueness of the
reconstructed amplitude pair for every actual augmented state ray approaching the mark. -/
theorem physical_exterior_classification {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l a b h c : ℝ} {o} (mem : o∈actualLocus d G H k l)
    (block : cylindricalMatrix d G o=mixedStrainBlock a b h c) (mix : h≠0)
    (rf : stateField d G 0 o=0) (zf : stateField d G 1 o=0) (C : IdealTangentChart (actualLocus d G H k l) o) :
    let A := (physicalOperator pos inj G H k l o 0 rf).toContinuousLinearMap
    let R := chartField C (stateField d G 0)
    ∃ (F : stableDomain A → idealTangent (actualLocus d G H k l) o)
      (Q : slowSpace A →L[ℝ] slowSpace A →L[ℝ] fastSpace A),
      AnalyticAt ℝ F 0 ∧ F 0=0 ∧ (∀ u : stableDomain A,fderiv ℝ F 0 u=u.1.val+u.2.val) ∧
      (∀ z, exteriorFieldGerm R z ↔ ∃! p : stableDomain A, z =ᶠ[atTop] (fun r => F (stableExteriorRay Q p.1 p.2 r))) ∧
      ∀ z, actualExteriorState (actualLocus d G H k l) (stateField d G 0) o z →
        ∃! p : stableDomain A, z =ᶠ[atTop] (fun r => chartParam C (F (stableExteriorRay Q p.1 p.2 r))) := by
  intro A R
  obtain ⟨F,Q,ana,mark,tan,eq,lift⟩ := physical_trapped_stable_chart pos inj mem block mix rf zf C
  have law : ∀ᶠ u in 𝓝 0,fderiv ℝ F u (-u.1,(-2:ℝ) • u.2+Q u.1 u.1)=R (F u) := by simpa only [normalVelocity_formula] using eq
  change trappedRadialLift F R (normalVelocity A Q) at lift
  have nl : trappedRadialLift F R (fun u => (-u.1,(-2:ℝ) • u.2+Q u.1 u.1)) := by
    simpa only [show normalVelocity A Q = (fun u => (-u.1,(-2:ℝ) • u.2+Q u.1 u.1)) from funext (normalVelocity_formula A Q)] using lift
  exact ⟨F,Q,ana,mark,tan,exterior_chart_classification Q ana mark law nl,
    fun _ h => actual_exterior_amplitudes C ana.continuousAt mark Q nl h⟩
end
end Ericksen.Plane.CylinderModes
