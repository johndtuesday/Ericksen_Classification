import Ericksen.SimilarityAxisCenter

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Local Phase Frame Compatibility Cartesian Matrix OrbitPair

/-- Centering the rotations at the actual similarity centers implies
zero pitch on each side, regardless of where the marked point lies. -/
theorem pure_of_rotation_center (s : Generator 0) {c : V} (zero : s.field c=0) :
    dot s.spin s.translation=0 := by
  have h : crossProduct s.spin c+s.translation=0 := by simpa only [Generator.field,zero_smul,zero_add,s.rotation_eq_cross] using zero
  change dotProduct s.spin s.translation=0
  rw [eq_neg_of_add_eq_zero_right h,dotProduct_neg,dot_self_cross,neg_zero]

/-- The source pose can also put an off-axis mark on the positive
meridian while keeping the proper similarity center as origin. -/
theorem centered_meridian_pose {a : ℝ} (D : Generator a) (s : Generator 0) (x : V)
    (rate : a≠0) (spin : s.spin≠0) (comm : similarityKillingBracket D s=0) (off : s.field x≠0) :
    ∃ (S : CenteredSimilarityPose D s) (p : P),0<p 0 ∧ S.pose.act (meridianEmbedding p)=x := by
  obtain ⟨c,b,hc,_,axis,spinD,mv,dl⟩ := commuting_similarity_center D s rate spin comm
  obtain ⟨g,n,R,hn,hR,atx,ax,ang⟩ := pure_rotation_pose s x spin (pure_of_rotation_center s axis) off
  let A : SourcePose := {g with shift:=c}
  have act (z : V) : A.act z=c+g.Q.mulVec z := add_comm _ _
  have rot (z : V) : s.field (A.act z)=A.Q.mulVec ((Meridian.axisRotation n).field z) := by
    rw [act,mv,s.rotation_eq_cross,ax,map_smul,LinearMap.smul_apply,proper_cross_image g.Q g.unit g.proper,axial_field_cross,mulVec_smul]
  let S : CenteredSimilarityPose D s := ⟨A,n,hn,b,ax,spinD,hc,axis,rot,fun z => by rw [act,dl]⟩
  let w := g.back c
  have center : g.act w=c := g.act_back c
  have atc := ang w
  rw [center,axis] at atc
  have v : g.Q.mulVec (angularGenerator.field w)=0 := (smul_eq_zero.mp atc.symm).resolve_left hn.ne'
  have zero := congrArg g.Q.transpose.mulVec v
  rw [mulVec_mulVec,g.unit,one_mulVec,mulVec_zero] at zero
  have h0 := congrFun zero 1
  have h1 := congrFun zero 0
  rw [angular_model] at h0 h1
  have z0 : w 0=0 := by simpa [model] using h0
  have z1 : w 1=0 := by simpa [model] using h1
  let p : P := ![R,-w 2]
  have loc : meridianEmbedding p=ray 0 R-w := by
    ext i; fin_cases i <;> simp [p,meridianEmbedding,ray,z0,z1]
  refine ⟨S,p,hR,?_⟩
  change g.Q.mulVec (meridianEmbedding p)+c=x
  rw [loc,mulVec_sub,←center,←atx]; unfold SourcePose.act; abel

/-- Azimuthal rate normalization for the displayed axis fields. -/
theorem axial_rate_smul (r k : ℝ) (z : V) :
    r • (Meridian.axisRotation k).field z=(Meridian.axisRotation (r*k)).field z := by
  rw [axial_field_cross,axial_field_cross,smul_smul]

/-- The two ratios are determined by the chosen centered poses. Removing
the source rotational component leaves the residual target drift. -/
def pairedAngularRatio {a : ℝ} {D E : Generator a} {s t : Generator 0}
    (S : CenteredSimilarityPose D s) (T : CenteredSimilarityPose E t) := T.speed/S.speed

def pairedEulerDrift {a : ℝ} {D E : Generator a} {s t : Generator 0}
    (S : CenteredSimilarityPose D s) (T : CenteredSimilarityPose E t) := (T.screw-S.screw)*S.speed/a

/-- Linear matching of the original two fields gives both normalized
physical identities after the same speed scaling and removal of the
same source rotational component. -/
theorem normalize_paired_linear_map {a : ℝ} {D E : Generator a} {s t : Generator 0}
    (S : CenteredSimilarityPose D s) (T : CenteredSimilarityPose E t) (ha : a≠0)
    (L : V →L[ℝ] V) (z y : V)
    (rot : L (s.field (S.pose.act z))=t.field (T.pose.act y))
    (dil : L (D.field (S.pose.act z))=E.field (T.pose.act y)) :
    L (S.pose.Q.mulVec ((Meridian.axisRotation 1).field z))=
      T.pose.Q.mulVec ((Meridian.axisRotation (pairedAngularRatio S T)).field y) ∧
    L (S.pose.Q.mulVec z)=T.pose.Q.mulVec y+
      pairedEulerDrift S T • T.pose.Q.mulVec ((Meridian.axisRotation (pairedAngularRatio S T)).field y) := by
  let k := pairedAngularRatio S T
  have ratio : S.speed*k=T.speed := by dsimp [k,pairedAngularRatio]; field_simp [S.speed_pos.ne']
  have src : s.field (S.pose.act z)=S.speed • S.pose.Q.mulVec ((Meridian.axisRotation 1).field z) := by
    rw [S.rotate,←mulVec_smul,axial_rate_smul,mul_one]
  have tgt : t.field (T.pose.act y)=S.speed • T.pose.Q.mulVec ((Meridian.axisRotation k).field y) := by
    rw [T.rotate,←mulVec_smul,axial_rate_smul,ratio]
  constructor
  · rw [src,tgt,map_smul] at rot
    exact (smul_right_injective _ S.speed_pos.ne') rot
  · rw [S.dilate,T.dilate,map_add,map_smul,map_smul,rot,tgt,smul_smul,smul_smul] at dil
    apply smul_right_injective _ ha
    dsimp only
    rw [smul_add,smul_smul]
    have coeff : a*pairedEulerDrift S T=T.screw*S.speed-S.screw*S.speed := by
      unfold pairedEulerDrift; field_simp [ha]; ring
    rw [coeff,sub_smul]
    have h := eq_sub_of_add_eq dil
    rw [←add_sub_assoc]; exact h

end
end Ericksen.Plane
