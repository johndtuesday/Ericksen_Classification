import Ericksen.PhysicalSimilarityBracket
import Ericksen.MarkedRotationPose

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Local Phase Frame Compatibility Cartesian Matrix OrbitPair

/-- A nonzero Killing spin in a vanishing mixed bracket forces the
skew part of the similarity to be a multiple of that same rotation. -/
theorem commuting_similarity_spin {a : ℝ} (D : Generator a) (Y : Generator 0) (spin : Y.spin≠0)
    (comm : similarityKillingBracket D Y=0) :
    ∃ b : ℝ,D.spin=b • Y.spin ∧ ∀ z : V,D.rotation z=b • Y.rotation z := by
  have co : crossProduct Y.spin D.spin=0 := congrArg Prod.fst comm
  have par : ∃ b : ℝ,D.spin=b • Y.spin := by
    by_contra! no
    exact (crossProduct_ne_zero_iff_linearIndependent.mpr ((LinearIndependent.pair_iff' spin).mpr (fun k e => no k e.symm))) co
  obtain ⟨b,h⟩ := par
  exact ⟨b,h,fun z => by rw [D.rotation_eq_cross,Y.rotation_eq_cross,h,map_smul,LinearMap.smul_apply]⟩

/-- A commuting Killing field fixes the proper similarity center.
This includes Killing fields whose skew part vanishes. -/
theorem commuting_killing_fixes_center {a : ℝ} (D : Generator a) (Y : Generator 0)
    (rate : a≠0) (comm : similarityKillingBracket D Y=0) {c : V} (hc : D.field c=0) : Y.field c=0 := by
  obtain ⟨o,_,uniq,shift⟩ := D.unique_center rate
  have atc := uniq c hc
  subst o
  have br := (similarity_killing_bracket_field D Y c).symm
  rw [comm] at br
  have vanish : bracket D.field Y.field c=0 := br.trans (by simp [KillingData.field])
  rw [bracket,hc,map_zero,zero_sub,neg_eq_zero,(similarity_field_derivative D c).fderiv] at vanish
  have atAxis := uniq (c+Y.field c) ((shift _).trans vanish)
  exact add_eq_left.mp atAxis

/-- The unique center of the proper similarity lies on the rotation's
axis. It may lie outside the physical chart. Both field formulas hold
on ambient Cartesian space. -/
theorem commuting_similarity_center {a : ℝ} (D : Generator a) (Y : Generator 0) (rate : a≠0)
    (spin : Y.spin≠0) (comm : similarityKillingBracket D Y=0) :
    ∃ (c : V) (b : ℝ),D.field c=0 ∧ (∀ q,D.field q=0 → q=c) ∧ Y.field c=0 ∧ D.spin=b • Y.spin ∧
      (∀ z,Y.field (c+z)=Y.rotation z) ∧ (∀ z,D.field (c+z)=a • z+b • Y.field (c+z)) := by
  obtain ⟨c,hc,uniq,shift⟩ := D.unique_center rate
  obtain ⟨b,spinD,rot⟩ := commuting_similarity_spin D Y spin comm
  have axis := commuting_killing_fixes_center D Y rate comm hc
  have move (z : V) : Y.field (c+z)=Y.rotation z := by
    have h : Y.rotation c+Y.translation=0 := by simpa [Generator.field] using axis
    simp only [Generator.field,zero_smul,zero_add,map_add]; rw [add_right_comm,h,zero_add]
  exact ⟨c,b,hc,uniq,axis,spinD,move,fun z => by rw [shift,move,rot]⟩

/-- The normalized axial Killing field is cross product with the
third basis vector. Signed rates are allowed. -/
theorem axial_field_cross (v : ℝ) (z : V) :
    (Meridian.axisRotation v).field z=v • crossProduct (basisVector 2) z := by
  rw [Meridian.axis_rotation_field]; ext i; fin_cases i <;> simp [basisVector,crossProduct]

/-- Both fields in a single proper orthonormal pose with the true
similarity center as origin. The angular speed is strictly positive. -/
structure CenteredSimilarityPose {a : ℝ} (D : Generator a) (Y : Generator 0) where
  pose : SourcePose
  speed : ℝ
  speed_pos : 0<speed
  screw : ℝ
  spin_axis : Y.spin=speed • pose.Q.mulVec (basisVector 2)
  skew_ratio : D.spin=screw • Y.spin
  center : D.field pose.shift=0
  axis : Y.field pose.shift=0
  rotate : ∀ z,Y.field (pose.act z)=pose.Q.mulVec ((Meridian.axisRotation speed).field z)
  dilate : ∀ z,D.field (pose.act z)=a • pose.Q.mulVec z+screw • Y.field (pose.act z)

/-- Build a centered proper pose from an arbitrary nonzero commuting
rotation and proper similarity. -/
theorem centered_similarity_pose {a : ℝ} (D : Generator a) (Y : Generator 0) (rate : a≠0)
    (spin : Y.spin≠0) (comm : similarityKillingBracket D Y=0) : Nonempty (CenteredSimilarityPose D Y) := by
  obtain ⟨c,b,hc,_,axis,spinD,move,dil⟩ := commuting_similarity_center D Y rate spin comm
  obtain ⟨g,n,pn,ax⟩ := align_source_axis Y.spin spin
  let p : SourcePose := {g with shift:=c}
  have act (z : V) : p.act z=c+g.Q.mulVec z := add_comm _ _
  refine ⟨⟨p,n,pn,b,ax.symm,spinD,hc,axis,fun z => ?_,fun z => by rw [act,dil]⟩⟩
  rw [act,move,Y.rotation_eq_cross,←ax,map_smul,LinearMap.smul_apply,proper_cross_image g.Q g.unit g.proper,axial_field_cross,mulVec_smul]

end
end Ericksen.Plane
