import Ericksen.TransportedMetricWork
import Ericksen.MaterialTranslationDevelopment

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes

/-- If a centered Euler field and a centered material rotation are both
related to target fields, the target Killing generator fixes the specified
target dilation center. The center need not belong to the chart. -/
theorem related_rotation_center {F : V → V} (p q A x : V) (h : Generator 0)
    (reg : ContDiffAt ℝ 2 F x) (eu : ∀ᶠ y in 𝓝 x,fderiv ℝ F y (y-p)=F y-q)
    (push : ∀ᶠ y in 𝓝 x,fderiv ℝ F y ((sphereRotation p A).field y)=h.field (F y)) :
    h.field q=0 := by
  let g:=sphereRotation p A
  have df (s : Generator 0) (z : V) : HasFDerivAt s.field s.rotation z:=by simpa using similarity_field_derivative s z
  have idp (a z : V) : HasFDerivAt (fun w : V=>w-a) (ContinuousLinearMap.id ℝ V) z:=(hasFDerivAt_id _).sub_const _
  have br:=bracket_of_related_fields F (fun y=>y-p) g.field (fun y=>y-q) h.field x reg
    (idp _ _).differentiableAt (df _ _).differentiableAt (idp _ _).differentiableAt (df _ _).differentiableAt eu push
  rw [(df _ _).fderiv,(df _ _).fderiv,(idp _ _).fderiv,(idp _ _).fderiv] at br
  have eq : g.rotation (x-p)=g.field x:=by
    rw [g.rotation_eq_cross,sphere_rotation_field];change crossProduct (KillingData.generator (A,-crossProduct A p)).spin _=_;rw [killingData_spin]
  rw [ContinuousLinearMap.id_apply,ContinuousLinearMap.id_apply,eq,sub_self,map_zero] at br
  simp only [Generator.field,zero_smul,zero_add,map_sub] at br ⊢
  abel_nf at br ⊢
  exact neg_eq_zero.mp (by simpa [neg_add_rev,add_comm] using br)

/-- A nonvanishing material velocity with injective placement derivative
rules out a zero target spin. The actual target generator is the centered
rotation with this spin on the entire target ruler. -/
theorem specified_target_rotation {F : V → V} (p q A x : V) (h : Generator 0)
    (reg : ContDiffAt ℝ 2 F x) (inj : Function.Injective (fderiv ℝ F x)) (moves : (sphereRotation p A).field x≠0)
    (eu : ∀ᶠ y in 𝓝 x,fderiv ℝ F y (y-p)=F y-q)
    (push : ∀ᶠ y in 𝓝 x,fderiv ℝ F y ((sphereRotation p A).field y)=h.field (F y)) :
    h.spin≠0 ∧ ∀ z,h.field z=(sphereRotation q h.spin).field z := by
  have center:=related_rotation_center p q A x h reg eu push
  have tr : h.rotation q+h.translation=0:=by simpa [Generator.field] using center
  have field (z : V) : h.field z=(sphereRotation q h.spin).field z:=by
    rw [sphere_rotation_field,map_sub,←h.rotation_eq_cross,←h.rotation_eq_cross,Generator.field,
      eq_neg_of_add_eq_zero_right tr];simp [sub_eq_add_neg]
  refine ⟨?_,field⟩
  intro no
  apply moves;apply inj
  rw [push.self_of_nhds,field,sphere_rotation_field,no,LinearMap.map_zero₂,map_zero]

/-- A source rotation killing the pulled-back metric develops on the
rebased physical chart, with its target center and nonzero spin determined
by centered homogeneity and injectivity. -/
theorem develop_centered_rotation (c : Chart) (x : V) (hx : x∈c.source) (p q A : V)
    (moves : (sphereRotation p A).field x≠0)
    (eu : ∀ᶠ y in 𝓝 x,fderiv ℝ (placed c) y (y-p)=placed c y-q)
    (lie : ∀ᶠ y in 𝓝 x,Tilt.kills (Tilt.derivativeMetric (placed c)) (sphereRotation p A).field y) :
    ∃ C : V,C≠0 ∧ ∀ᶠ y in 𝓝 x,
      fderiv ℝ (placed c) y ((sphereRotation p A).field y)=(sphereRotation q C).field (placed c y) := by
  let g:=sphereRotation p A
  obtain ⟨h,push⟩:=develop_local_metric_killing (c.rebase x hx) g.field (lie.mono fun y law=>⟨(similarity_field_derivative g y).differentiableAt,law⟩)
  have placedReg : ContDiffAt ℝ 2 (placed c) x:=(c.smooth.contDiffAt (c.openSource.mem_nhds hx)).of_le (by decide)
  obtain ⟨nz,field⟩:=specified_target_rotation p q A x h placedReg (placed_derivative_injective c hx) moves eu push
  exact ⟨h.spin,nz,push.mono fun y law=>law.trans (field _)⟩

end
end Ericksen.Plane.Dilation
