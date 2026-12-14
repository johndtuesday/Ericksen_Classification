import Ericksen.InwardTaylorReading

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Frame Cartesian Compatibility
variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]

/-- The radial first derivative of the central free trace is a +1 eigenvector
of the free radial linearization. The vector is allowed to be zero. -/
theorem inward_central_weight {X : ℝ×ℝ → D} (an : AnalyticAt ℝ X 0) (mark : X 0=0) {R : D → D}
    (ar : AnalyticAt ℝ R 0) (rad : ∀ᶠ q in 𝓝 (0:ℝ×ℝ),fderiv ℝ X q (q.1,-q.2)=R (X q)) :
    let v := fderiv ℝ X 0 (1,0)
    fderiv ℝ R 0 v=v := by
  intro v
  let i := fun r : ℝ => (r,(0:ℝ))
  let a := fun r : ℝ => fderiv ℝ X (i r) (1,0)
  have inc : HasDerivAt i (1,0) 0 := (hasDerivAt_id (0:ℝ)).prodMk (hasDerivAt_const 0 0)
  have aa : AnalyticAt ℝ a 0 :=
    ((ContinuousLinearMap.apply ℝ D ((1,0):ℝ×ℝ)).analyticAt _).comp (an.fderiv.comp (f:=i) (analyticAt_id.prod analyticAt_const))
  have eq : (fun r : ℝ => r • a r) =ᶠ[𝓝 0] (fun r => R (X (i r))) := by
    filter_upwards [inc.continuousAt.tendsto.eventually rad] with r h
    have dir : ((i r).1,-(i r).2)=r • ((1,0):ℝ×ℝ) := by simp [i]
    simpa only [dir,map_smul,a] using h
  have left : HasDerivAt (fun r : ℝ => r • a r) v 0 := by
    simpa [v,a,i] using (hasDerivAt_id (0:ℝ)).smul aa.differentiableAt.hasDerivAt
  have inner : HasDerivAt (fun r => X (i r)) v 0 :=
    an.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 inc rfl
  have right : HasDerivAt (fun r => R (X (i r))) (fderiv ℝ R 0 v) 0 :=
    ar.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 inner mark.symm
  exact right.unique (left.congr_of_eventuallyEq eq.symm)

/-- At a mixed mark the first derivative of the analytic inward trace is a +1 radial
mode annihilated by the actual axial linearization on the ideal tangent. -/
theorem physical_inward_first_mode {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l a b h c : ℝ} {o} (mem : o∈actualLocus d G H k l) (slope : k≠0 ∨ l≠0)
    (block : cylindricalMatrix d G o=mixedStrainBlock a b h c) (mix : h≠0) (zf : stateField d G 1 o=0)
    (C : IdealTangentChart (actualLocus d G H k l) o) {X : ℝ×ℝ → idealTangent (actualLocus d G H k l) o}
    (an : AnalyticAt ℝ X 0) (mark : X 0=0)
    (rad : ∀ᶠ q in 𝓝 (0:ℝ×ℝ),fderiv ℝ X q (q.1,-q.2)=chartField C (stateField d G 0) (X q)) :
    let v := fderiv ℝ X 0 (1,0)
    fderiv ℝ (chartField C (stateField d G 0)) 0 v=v ∧ fderiv ℝ (chartField C (stateField d G 1)) 0 v=0 := by
  intro v
  have rf := actual_axial_zero_radial pos inj mem slope zf
  obtain ⟨ar,_,lin,_⟩ := physical_chart_field_laws pos inj C 0 rf
  have first := inward_central_weight an mark ar rad
  have second := (physical_mixed_tangent_modes pos inj mem block mix rf zf v).2.1 (Or.inr ((lin v).symm.trans first))
  exact ⟨first,((physical_chart_field_laws pos inj C 1 zf).2.2.1 v).trans second⟩

end
end Ericksen.Plane.CylinderModes
