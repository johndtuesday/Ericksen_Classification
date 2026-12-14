import Ericksen.ProperPosePressure

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix OrbitPair Meridian ScrewExterior

/-- A proper rotation pose identifies the full generator field at every
Cartesian point, together with the source radius and a positive signed rate. -/
theorem pure_generator_axial_pose (s : Generator 0) (o : V) (spin : s.spin≠0)
    (pure : dot s.spin s.translation=0) (off : s.field o≠0) :
    ∃ (p : SourcePose) (w r : ℝ),0<w ∧ 0<r ∧ p.act (meridianEmbedding ![r,0])=o ∧
      ∀ z,p.Q.mulVec ((axisRotation w).field z)=s.field (p.act z) := by
  obtain ⟨p,w,r,pw,pr,mark,_,gen⟩ := pure_rotation_pose s o spin pure off
  refine ⟨p,w,r,pw,pr,mark,fun z => ?_⟩
  have one : angularGenerator.field z=(axisRotation 1).field z := by
    rw [angular_model,axis_rotation_field]; simp [model]
  rw [gen,one,←mulVec_smul,axial_rate_smul,mul_one]

/-- Rigid poses on both sides turn a matched physical pair into the two
standard axial generators with their actual rates. -/
theorem paired_pose_matches {d : V} (f : BasedFrame d) (s t : Generator 0) (p q : SourcePose)
    (w v : ℝ) (o : V) (mark : p.act o=f.chart.base.coords)
    (source : ∀ z,p.Q.mulVec ((axisRotation w).field z)=s.field (p.act z))
    (target : ∀ z,q.Q.mulVec ((axisRotation v).field z)=t.field (q.act z))
    (push : forwardMatch f s t) :
    let F := posedPlacement p q (placed f.chart)
    ∀ᶠ z in 𝓝 o,fderiv ℝ F z ((axisRotation w).field z)=(axisRotation v).field (F z) := by
  intro F
  have ct : Tendsto p.act (𝓝 o) (𝓝 f.chart.base.coords) :=
    mark ▸ ((Cartesian.linear p.Q).hasFDerivAt.add_const p.shift (x:=o)).continuousAt.tendsto
  filter_upwards [ct.eventually push,ct.eventually (f.chart.openSource.mem_nhds f.chart.hasBase)] with z eq hz
  have df : DifferentiableAt ℝ (placed f.chart) (p.act z) :=
    (f.chart.smooth.contDiffAt (f.chart.openSource.mem_nhds hz)).differentiableAt (by norm_num)
  have same : q.act (F z)=placed f.chart (p.act z) := q.act_back _
  have tgt := target (F z)
  rw [same] at tgt
  change fderiv ℝ (posedPlacement p q _) z _=_
  rw [posed_placement_derivative _ _ _ _ _ df,source,eq,←tgt,mulVec_mulVec,q.unit,one_mulVec]

/-- Proper Cartesian poses for both sides of an actual marked pure pair.
The based physical chart has its original spectrum. Both marks are on
positive radial rays, and the material force slope is preserved exactly. -/
structure RotationPoses {d : V} (m : RotationMark d) where
  source : SourcePose
  target : SourcePose
  w : ℝ
  v : ℝ
  radius : ℝ
  targetRadius : ℝ
  sourceRate : 0<w
  targetRate : 0<v
  off : 0<radius
  targetOff : 0<targetRadius
  frame : BasedFrame d
  base : frame.chart.base.coords=meridianEmbedding ![radius,0]
  original : source.act (meridianEmbedding ![radius,0])=m.frame.chart.base.coords
  image : frame.point=meridianEmbedding ![targetRadius,0]
  placement : placed frame.chart=posedPlacement source target (placed m.frame.chart)
  matched : forwardMatch frame (axisRotation w) (axisRotation v)
  pressure : forceSlope (placed frame.chart) (axisRotation w) frame.chart.base.coords=
    forceSlope (placed m.frame.chart) m.source m.frame.chart.base.coords

/-- Every matched physical off-axis pure-rotation germ admits independently
aligned proper poses on an actual based chart, with unchanged material pressure. -/
theorem rotation_poses_exist {d : V} (m : RotationMark d) : Nonempty (RotationPoses m) := by
  obtain ⟨p,w,r,hw,hr,base,sp⟩ := pure_generator_axial_pose m.source _ m.sourceSpin m.sourcePure m.sourceOff
  obtain ⟨q,v,a,hv,ha,image,tp⟩ := pure_generator_axial_pose m.target _ m.targetSpin m.targetPure m.targetOff
  obtain ⟨f,mk,row⟩ := based_paired_pose m.frame m.positive m.simple p q _ base
  have atBase : f.point=meridianEmbedding ![a,0] := by
    change placed f.chart f.chart.base.coords=_
    rw [mk,row]; change q.back (placed m.frame.chart (p.act _))=_
    rw [base]; change q.back m.frame.point=_; rw [←image,q.back_act]
  refine ⟨⟨p,q,w,v,r,a,hw,hv,hr,ha,f,mk,base,atBase,row,?_,?_⟩⟩
  · unfold forwardMatch; rw [mk,row]; exact paired_pose_matches m.frame m.source m.target p q w v _ base sp tp m.motionMatch
  · rw [mk,row,←base]
    apply paired_pose_force_slope p q _ _ _ _ _ (sp _)
    rw [base]
    exact (m.frame.chart.smooth.contDiffAt (m.frame.chart.openSource.mem_nhds m.frame.chart.hasBase)).of_le (by decide)

end
end Ericksen.Plane.CylinderModes
