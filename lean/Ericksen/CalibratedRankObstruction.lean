import Ericksen.CylinderAxialMatch
import Ericksen.PhysicalLogarithmicGerm

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Local Phase Frame Compatibility Cartesian Matrix Meridian OrbitPair

/-- Undo both independent Cartesian poses of a logarithmic cylinder
germ. A target rigid rotation absorbs its constant angular origin. -/
theorem marked_cylinder_of_posed_profile (c : Chart) (s t : SourcePose)
    {a k σ b δ : ℝ} {q : V} (ha : 0<a) (vol : k*a^2*b=1) (hr : 0<q 0)
    (mark : s.act (F3.source q)=c.base.coords)
    (form : posedPlacement s t (placed c) ∘ F3.source =ᶠ[𝓝 q] cylinderProfile a k σ b δ (fun _ => 0)) :
    ∃ m : MarkedCylinder c,m.A=a ∧ m.M=k ∧ m.K=σ ∧ m.E=b ∧ m.R=1 := by
  let g : Motion := ⟨s.Q,s.unit,s.shift⟩
  let h : Motion := ⟨t.Q*F3.rotation δ,by
    simp only [transpose_mul,Matrix.mul_assoc,←Matrix.mul_assoc t.Q.transpose,t.unit,one_mul,F3.rotation_transpose_mul],t.shift⟩
  have shift (r θ z : ℝ) : (F3.rotation δ).mulVec (cyl r θ z)=cyl r (θ+δ) z := by
    ext i; fin_cases i <;> simp [F3.rotation,cyl,mulVec,dotProduct,Fin.sum_univ_three,Real.cos_add,Real.sin_add] <;> ring
  refine ⟨{A:=a,M:=k,K:=σ,E:=b,R:=1,positive:=ha,radius:=one_pos,volume:=by linear_combination vol,
           g:=g,h:=h,o:=q,regular:=hr,mark:=mark,row:=?_},rfl,rfl,rfl,rfl,rfl⟩
  filter_upwards [form] with w eq
  change t.back (placed c (s.act (F3.source w)))=_ at eq
  have back := congrArg t.act eq
  rw [t.act_back] at back
  change placed c (s.act (F3.source w))=_
  rw [back]
  simp only [h,Motion.act,SourcePose.act,cylinderProfile,div_one,add_zero,←mulVec_mulVec,shift]

/-- One original rank-one physical patch whose intrinsic quotient has
the two local scales gives a marked F5 germ in its original coordinates. -/
theorem physical_patch_marked_cylinder {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G : P → P} {k a b : ℝ} {p : P} (B : PhysicalSimilarityPatch d G k p) (ha : 0<a)
    (scales : ∀ᶠ y in 𝓝 p,G y=![a*y 0,b*y 1]) :
    ∃ m : MarkedCylinder B.frame.chart,m.A=a ∧ m.M=k ∧ m.E=b := by
  obtain ⟨S,T,u,hr,mark,_,m,row,_⟩ := rank_one_realized_meridian_mark B.frame pos inj
    B.sourceSimilarity B.targetSimilarity B.sourceRotation B.targetRotation B.proper_rate B.spin B.off B.dimension B.sim B.rot
  have atp : u=p := (centered_reading_meridian S B.proper_rate hr.le).symm.trans (mark.symm ▸ B.mark)
  have rate : pairedAngularRatio S T=k := by simpa only [pairedAngularRatio,physicalAngularRatio,centered_pose_speed] using B.ratio
  have eq := quotient_section_of_centered_agreement S T B.proper_rate _ G hr (mark.symm ▸ B.quotient)
  rw [←atp] at scales
  obtain ⟨vol,_,_,δ,form⟩ := physical_logarithmic_germ m hr ha (eq.symm.trans scales)
  rw [row] at form
  obtain ⟨C,h₁,h₂,_,h₃,_⟩ := marked_cylinder_of_posed_profile B.frame.chart S.pose T.pose ha vol hr
    ((congrArg S.pose.act (source_meridian_section u)).trans mark) form
  exact ⟨C,h₁,h₂.trans rate,h₃⟩

/-- A locally calibrated intrinsic quotient is impossible on an original
off-axis rank-one patch with a positive simple spatial spectrum. -/
theorem no_calibrated_rank_one_patch {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G : P → P} {k a b : ℝ} {p : P} (B : PhysicalSimilarityPatch d G k p) (ha : 0<a)
    (scales : ∀ᶠ y in 𝓝 p,G y=![a*y 0,b*y 1]) : False := by
  obtain ⟨m,_⟩ := physical_patch_marked_cylinder pos inj B ha scales
  have lower := marked_cylinder_rank_lower_bound m B.sourceRotation B.targetRotation B.spin B.rot
  rw [B.dimension] at lower
  omega

/-- A common meridian realized by normalized physical marks throughout
the open half-plane excludes even one original off-axis rank-one patch
with that intrinsic quotient and angular rate at a positive-radius mark. -/
theorem open_meridian_excludes_original_patch {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G : P → P} {k : ℝ} (marks : ∀ y : P,0<y 0 → Nonempty (RealizedMeridianMark d G k y))
    {p : P} (hp : 0<p 0) (B : PhysicalSimilarityPatch d G k p) : False := by
  have hk := (physical_similarity_patch_realizes pos inj B).1
  obtain ⟨α,hα,eq⟩ := open_realized_meridian_scales G k hk marks
  apply no_calibrated_rank_one_patch pos inj B (Real.sqrt_pos.mpr hα) (b:=1/(k*α))
  filter_upwards [(continuousAt_apply (x:=p) (i:=0)).eventually (lt_mem_nhds hp)] with y hy
  simpa [div_eq_mul_inv,mul_comm] using eq y hy

/-- A fixed positive simple spectrum admits no common centered meridian
and angular rate realized by original rank-one patches at every interior point. -/
theorem no_global_physical_rank_one_meridian {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (G : P → P) (k : ℝ) :
    ¬ ∀ p : P,0<p 0 → Nonempty (PhysicalSimilarityPatch d G k p) := by
  intro patches
  have hp : 0<(![1,0]:P) 0 := by norm_num
  exact open_meridian_excludes_original_patch pos inj
    (fun y hy => (physical_similarity_patch_realizes pos inj (patches y hy).some).2) hp (patches _ hp).some

end
end Ericksen.Plane
