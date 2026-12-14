import Ericksen.SimilarityMeridianMark

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix OrbitPair

/-- The physical center in the ambient Euclidean space, irrespective of
whether it lies in the chart domain. -/
def properSimilarityCenter {a : ℝ} (D : Generator a) (rate : a≠0) : V := (D.unique_center rate).choose

/-- Radius is the orbit speed divided by angular speed. Height is
the signed axial projection measured from the physical similarity center. -/
def centeredOrbitReading {a : ℝ} (D : Generator a) (Y : Generator 0) (rate : a≠0) (x : V) : P :=
  let n := Real.sqrt (dotProduct Y.spin Y.spin)
  ![Real.sqrt (speedSq Y x)/n,dotProduct Y.spin (x-properSimilarityCenter D rate)/n]

/-- The center is independent of the choice of a centered proper pose. -/
theorem centered_pose_origin {a : ℝ} {D : Generator a} {Y : Generator 0}
    (S : CenteredSimilarityPose D Y) (rate : a≠0) : S.pose.shift=properSimilarityCenter D rate :=
  (D.unique_center rate).choose_spec.2.1 _ S.center

private theorem dot_pose (p : SourcePose) (u v : V) :
    dotProduct (p.Q.mulVec u) (p.Q.mulVec v)=dotProduct u v := by
  rw [dotProduct_mulVec,←mulVec_transpose,mulVec_mulVec,p.unit,one_mulVec]

/-- Intrinsic centered readings agree with the ordinary cylindrical
projection in every admissible pose, including at the axis. -/
theorem centered_orbit_reading_act {a : ℝ} {D : Generator a} {Y : Generator 0}
    (S : CenteredSimilarityPose D Y) (rate : a≠0) (z : V) :
    centeredOrbitReading D Y rate (S.pose.act z)=cylindricalReading z := by
  have length : speedSq Y (S.pose.act z)=S.speed^2*((z 0)^2+(z 1)^2) := by
    change dotProduct (Y.field _) (Y.field _)=_
    rw [S.rotate,dot_pose,Meridian.axis_rotation_field]
    simp [dotProduct,Fin.sum_univ_three]; ring
  have d : S.pose.act z-properSimilarityCenter D rate=S.pose.Q.mulVec z := by
    rw [←centered_pose_origin S rate]; exact add_sub_cancel_right _ _
  have h : dotProduct Y.spin (S.pose.act z-properSimilarityCenter D rate)=S.speed*z 2 := by
    rw [d,S.spin_axis,smul_dotProduct,dot_pose]; simp [dotProduct,basisVector]
  ext i; fin_cases i
  · change Real.sqrt (speedSq Y (S.pose.act z))/Real.sqrt (dotProduct Y.spin Y.spin)=_
    rw [←centered_pose_speed S,length,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq S.speed_pos.le]
    field_simp [S.speed_pos.ne']; rfl
  · change dotProduct Y.spin (S.pose.act z-properSimilarityCenter D rate)/Real.sqrt (dotProduct Y.spin Y.spin)=_
    rw [h,←centered_pose_speed S,mul_div_cancel_left₀ _ S.speed_pos.ne']; rfl

/-- The angular rate ratio and the residual Euler drift depend only
on the original pair of generators, even across different local poses. -/
theorem paired_gauge_independent {a : ℝ} {D E : Generator a} {s t : Generator 0}
    (S S' : CenteredSimilarityPose D s) (T T' : CenteredSimilarityPose E t) (ns : s.spin≠0) (nt : t.spin≠0) :
    pairedAngularRatio S T=pairedAngularRatio S' T' ∧ pairedEulerDrift S T=pairedEulerDrift S' T' := by
  simp only [pairedAngularRatio,pairedEulerDrift,centered_pose_speed,centered_pose_skew_ratio _ ns,centered_pose_skew_ratio _ nt]
  trivial

/-- Intrinsic source readings on the positive meridian give its actual
radius and height in precisely the coordinates of a normalized mark. -/
theorem centered_reading_meridian {a : ℝ} {D : Generator a} {s : Generator 0}
    (S : CenteredSimilarityPose D s) (rate : a≠0) {p : P} (hr : 0≤p 0) :
    centeredOrbitReading D s rate (S.pose.act (meridianEmbedding p))=p := by
  rw [centered_orbit_reading_act]
  ext i; fin_cases i <;> simp [cylindricalReading,meridianEmbedding,Real.sqrt_sq hr]

end
end Ericksen.Plane
