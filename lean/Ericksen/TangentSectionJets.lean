import Ericksen.TangentSections
import Ericksen.SmoothStateJets

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame
open scoped ContDiff

private theorem cartesian_differential_smooth (d : Vec 3) : ContDiff ℝ ∞ (cartesianDifferential d) := by
  apply ContDiff.sum; intro i _
  have reg : ContDiff ℝ ∞ (cartesianRate d i):=contDiff_iff_contDiffAt.mpr fun x => (cartesianRate_analytic d i x trivial).contDiffAt
  exact (ContinuousLinearMap.smulRightL ℝ V RulerData (ContinuousLinearMap.proj i)).contDiff.comp reg

/-- On any fixed bounded label disk lying in the common ruler box, the two
constructed sections have uniform directional jets of every finite order. -/
theorem finite_slice_jets {d box g s t} (q : AnalyticTranslationTangent (d:=d) box g s t)
    (pos : ∀ i,0<d i) (distinct : Function.Injective d) (nz : ∀ n,brackets (g n).state≠0)
    {c : Chart} (m : MarkedCylinder c) {r : ℝ} (inside : ∀ z∈ball m.label r,m.targetOffset z∈box.domain) (k : ℕ) :
    UniformJets k (ball m.label r) (fun n => (sourceOrbitSlice q m n).position) ∧
    UniformJets k (ball m.label r) (fun n => (targetOrbitSlice q m n).position) := by
  let X:=m.targetOffset
  let Z (n : ℕ) (z : P) : P × RulerData:=(z,(q.extension n).map (X z))
  let J (p : P × RulerData):=(cartesianDifferential d p.2).comp (fderiv ℝ X p.1)
  let B (p : P × RulerData) : P →L[ℝ] P × RulerData:=
    (ContinuousLinearMap.inl ℝ P RulerData)+(ContinuousLinearMap.inr ℝ P RulerData).comp (J p)
  have sX : ContDiff ℝ ∞ X:=m.offsets_smooth.2
  have sJ : ContDiff ℝ ∞ J:=((cartesian_differential_smooth d).comp contDiff_snd).clm_comp ((sX.fderiv_right (by simp)).comp contDiff_fst)
  have sB : ContDiff ℝ ∞ B:=contDiff_const.add (contDiff_const.clm_comp sJ)
  have values : UniformValues (ball m.label r) Z := by
    let L:=max (r+‖m.label‖) (box.flow.speed*box.flow.time+box.bound)
    refine ⟨max 0 L,le_max_left _ _,fun n z hz => le_trans ?_ (le_max_right _ _)⟩
    have dz : ‖z-m.label‖<r:=by simpa only [mem_ball,dist_eq_norm] using hz
    have le : ‖z‖≤r+‖m.label‖:=calc
      _=‖z-m.label+m.label‖ := by rw [sub_add_cancel]
      _≤_:= (norm_add_le _ _).trans (add_le_add_right dz.le _)
    have lim:=endpoint_bound box ((g (q.index n)).initial_mem pos distinct (nz _)) (inside z hz)
    rw [←(q.extension n).eq_endpoint pos distinct (nz _) (inside z hz)] at lim
    exact max_le_max le lim
  have sm (n z) (hz : z∈ball m.label r) : ContDiffAt ℝ ∞ (Z n) z :=
    contDiffAt_id.prodMk (((q.extension n).analytic (X z) (inside z hz)).contDiffAt.comp z sX.contDiffAt)
  have law (n z) (hz : z∈ball m.label r) : HasFDerivAt (Z n) (B (Z n z)) z := by
    have dg:=(derivative_of_spatialLaw ((q.extension n).law pos distinct (nz _) _ (inside z hz))).comp z (sX.contDiffAt.differentiableAt (by simp)).hasFDerivAt
    exact ((hasFDerivAt_id z).prodMk dg).congr_fderiv (by ext v <;> simp [Z,B,J,X])
  constructor
  · exact jets_of_bounded_state isOpen_ball values sm B sB law k (inverseProjection ∘ Prod.snd) (inverseProjection.contDiff.comp contDiff_snd)
  · exact jets_of_bounded_state isOpen_ball values sm B sB law k (X ∘ Prod.fst) (sX.comp contDiff_fst)

end
end Ericksen.Plane
