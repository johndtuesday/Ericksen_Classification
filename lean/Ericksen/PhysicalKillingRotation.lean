import Ericksen.RotationSectionProjection
import Ericksen.RotationQuotientGrowth
import Ericksen.KillingCylinderArea
namespace Ericksen.OneTwist
open Set Filter Topology Ericksen.Local Ericksen.Frame Ericksen.Phase Ericksen.Plane.CylinderModes
noncomputable section

/-- In the uniformly positive Killing alternative, the originally marked
pair supplies a pure-rotation ruler with its complete normalized section and
area estimates. Both nontranslation and zero signed pitch are conclusions. -/
theorem physical_killing_pure_rotation {d : V} {f : BasedFrame d} {F J : Chart} {L : Fin 3 → V → ℝ}
    {X : V → V} (pos : ∀ i,0<d i) (inj : Function.Injective d) (lo : d 2<d 1) (hi : d 1<d 0)
    (net : physicalPrincipalNet f F J L)
    (law : ∀ᶠ y in 𝓝 F.base.coords,netCommonRate L (fun i=>(d i)⁻¹) X 0 y)
    (initial : ∀ i,0<netSpeed L X i F.base.coords)
    (coupled : ∀ i j,i≠j → netD L i (L j) F.base.coords≠0)
    (middle : netWorkCharges (netWorkLambda d) (netOrderedWorks L X F.base.coords) 1≠0) :
    let o:=F.base.coords
    let C:=materialCoverMap o (X o) (fun i=>netAxisRate L X 0 i o)
    let S:=workParameterPlane pos inj 0 (physicalWorkLift L X o)
    ∃ (G : V → V) (g : Generator 0) (w : V),g.spin≠0 ∧ screwSignedPitch g=0 ∧
      ((w=(fun _=>1) ∧ G =ᶠ[𝓝 0] (placed F ∘ C)) ∨ (w=(fun i=>(d i)⁻¹) ∧ G =ᶠ[𝓝 0] (placed J ∘ C))) ∧
      (∀ z,AnalyticAt ℝ G z ∧ fderiv ℝ G z (basisVector 2)=g.field (G z) ∧
        ∀ u v,Tilt.derivativeMetric G z u v=principalCoverMetric S 0 w z u v) ∧
      (∀ p h k,let z:=coverPlaneSlice p
        let D:=fderiv ℝ G z
        normalizedKillingMetric (g.field (G z)) (D (coverPlaneSlice h)) (D (coverPlaneSlice k))=
          killingSectionGram (killingShares S w p) h k) ∧ killingSectionGeometry (killingShares S w) := by
  intro o C S
  obtain ⟨G,g,w,rot,mark,jets,gram,geo⟩:=physical_killing_section_geometry pos inj lo hi net law initial coupled middle
  have spin : g.spin≠0:=fun z=>rot (ContinuousLinearMap.ext fun x=>by simp [g.rotation_eq_cross,z])
  have weights : ∀ i,0<w i:=by
    rcases mark with h|h
    · rw [h.1];exact fun _=>zero_lt_one
    · rw [h.1];exact fun i=>inv_pos.mpr (pos i)
  obtain ⟨ε,he,rat⟩:=physical_uniform_work_ratios pos inj lo hi net law initial coupled middle
  have pitch:=spinning_cover_pitch_zero S w G g spin (physical_work_plane_positive pos inj net law initial) weights he
    (fun p i j=>((rat p i).2 j).1) (fun z=>(jets z).1) (fun z=>(jets z).2.2) (fun z=>(jets z).2.1)
  exact ⟨G,g,w,spin,pitch,mark,jets,gram,geo⟩
end
end Ericksen.OneTwist
