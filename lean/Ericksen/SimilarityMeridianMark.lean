import Ericksen.SimilarityPosedGerm

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix OrbitPair

/-- The positive scalar multiplying the unit rotation in a proper
pose is determined by the original Cartesian spin. -/
theorem centered_pose_speed {a : ℝ} {D : Generator a} {Y : Generator 0}
    (S : CenteredSimilarityPose D Y) : S.speed=Real.sqrt (dotProduct Y.spin Y.spin) := by
  have oq : dotProduct (S.pose.Q.mulVec (basisVector 2)) (S.pose.Q.mulVec (basisVector 2))=1 := by
    rw [dotProduct_mulVec,←mulVec_transpose,mulVec_mulVec,S.pose.unit,one_mulVec]
    simp [dotProduct,basisVector]
  rw [S.spin_axis,smul_dotProduct,dotProduct_smul,oq]
  simpa [sq] using (Real.sqrt_sq S.speed_pos.le).symm

/-- The skew coefficient of the homothety in rotation units is intrinsic. -/
theorem centered_pose_skew_ratio {a : ℝ} {D : Generator a} {Y : Generator 0}
    (S : CenteredSimilarityPose D Y) (spin : Y.spin≠0) :
    S.screw=dotProduct D.spin Y.spin/dotProduct Y.spin Y.spin := by
  rw [S.skew_ratio,smul_dotProduct,smul_eq_mul,mul_div_cancel_right₀ _ (fun h => spin (dotProduct_self_eq_zero.mp h))]

/-- The chart derivative is injective on its physical source, so a
nonzero source orbit is also nonzero at the actual target mark. -/
theorem placed_derivative_injective (c : Chart) {x : V} (hx : x∈c.source) : Function.Injective (fderiv ℝ (placed c) x) := by
  have det : (jac (placed c) x).det≠0 := (c.oriented x hx).ne'
  have mat : (jac (placed c) x).mulVec=fderiv ℝ (placed c) x := funext (mat_action _ _)
  rw [←mat]
  exact Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr det))

/-- A nonzero off-axis matched orbit and a vanishing target bracket
force the target spin to be nonzero. -/
theorem target_spin_of_proper_match {a : ℝ} (E : Generator a) (t : Generator 0) (rate : a≠0)
    (comm : similarityKillingBracket E t=0) {y : V} (off : t.field y≠0) : t.spin≠0 := by
  obtain ⟨c,ec,_,_⟩ := E.unique_center rate
  have axis := commuting_killing_fixes_center E t rate comm ec
  intro zero
  apply off
  simpa [Generator.field,t.rotation_eq_cross,zero] using axis

private theorem off_axis_of_field (k : ℝ) (y : V) (off : (Meridian.axisRotation k).field y≠0) :
    0<(y 0)^2+(y 1)^2 := by
  by_contra! bad
  have h0 : (y 0)^2=0 := by linarith only [bad,sq_nonneg (y 0),sq_nonneg (y 1)]
  have h1 : (y 1)^2=0 := by linarith only [bad,sq_nonneg (y 0),sq_nonneg (y 1)]
  apply off
  rw [Meridian.axis_rotation_field,sq_eq_zero_iff.mp h0,sq_eq_zero_iff.mp h1]
  ext i; fin_cases i <;> simp

/-- One off-axis physical based frame with a matched proper similarity
and rotation in a rank-one Killing algebra produces the earlier release's
normalized meridian mark for its actual reposed radius-height map. Neither
center is required to belong to the physical domain. -/
theorem rank_one_realized_meridian_mark {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {a : ℝ} (D E : Generator a) (s t : Generator 0) (rate : a≠0) (spin : s.spin≠0)
    (off : s.field f.chart.base.coords≠0) (rank : Module.finrank ℝ (matchedKillingSpace f.chart)=1)
    (sim : ∀ᶠ z in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) z (D.field z)=E.field (placed f.chart z))
    (rot : ∀ᶠ z in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) z (s.field z)=t.field (placed f.chart z)) :
    ∃ (S : CenteredSimilarityPose D s) (T : CenteredSimilarityPose E t) (p : P),0<p 0 ∧
      S.pose.act (meridianEmbedding p)=f.chart.base.coords ∧ 0<pairedAngularRatio S T ∧
      let F := posedPlacement S.pose T.pose (placed f.chart)
      ∃ m : RealizedMeridianMark d (cylindricalReading ∘ F ∘ meridianEmbedding) (pairedAngularRatio S T) p,
        placed m.frame.chart=F ∧ m.drift=pairedEulerDrift S T := by
  obtain ⟨bs,bt⟩ := rank_one_matched_similarity_commutes f.chart D E s t spin rank sim rot
  have toff : t.field f.point≠0 := by
    intro bad
    have eq := rot.self_of_nhds
    change _=t.field f.point at eq
    rw [bad] at eq
    exact off (placed_derivative_injective f.chart f.chart.hasBase (eq.trans (map_zero _).symm))
  obtain ⟨S,p,pr,mark⟩ := centered_meridian_pose D s _ rate spin bs off
  obtain ⟨T⟩ := centered_similarity_pose E t rate (target_spin_of_proper_match E t rate bt toff) bt
  obtain ⟨h,hmark,hf⟩ := based_paired_pose f pos inj S.pose T.pose _ mark
  let F := posedPlacement S.pose T.pose (placed f.chart)
  have law := normalized_posed_germs f.chart S T rate mark rot sim
  have same : T.pose.act (F (meridianEmbedding p))=f.point := by
    rw [show T.pose.act (F (meridianEmbedding p))=_ from T.pose.act_back _,Function.comp_apply,mark]; rfl
  have nt : (Meridian.axisRotation T.speed).field (F (meridianEmbedding p))≠0 := by
    intro bad
    apply toff
    rw [←same,T.rotate,bad,mulVec_zero]
  refine ⟨S,T,p,pr,mark,div_pos T.speed_pos S.speed_pos,?_⟩
  let m : RealizedMeridianMark d (cylindricalReading ∘ F ∘ meridianEmbedding) (pairedAngularRatio S T) p := {
    frame:=h, drift:=pairedEulerDrift S T, mark:=hmark
    offAxis:=by rw [hf]; exact off_axis_of_field _ _ nt
    rotation:=by rw [hmark,hf]; exact law.mono fun z h => h.1
    dilation:=by rw [hmark,hf]; exact law.mono fun z h => h.2
    agreement:=by rw [hf] }
  exact ⟨m,hf,rfl⟩

end
end Ericksen.Plane
