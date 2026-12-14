import Ericksen.SphericalCartesianSeed

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame
open scoped ContDiff
noncomputable section

/-- Fixed orthogonal poses preserve the surjectivity of the physical
Cartesian derivative. The positive Jacobian used here belongs to the original chart. -/
theorem spherical_aligned_regular {c:Chart} (g h:Motion) {Q:Mat} (orth:Q.transpose*Q=1)
    {x:V} (hx:g.act x∈c.source) (af:AnalyticAt ℝ (placed c) (g.act x)) :
    AnalyticAt ℝ (sphericalAligned c g h Q) x ∧ Function.Surjective (fderiv ℝ (sphericalAligned c g h Q) x) := by
  have ag : AnalyticAt ℝ g.act x:=by simpa only [Motion.act,←linear_apply] using ((Cartesian.linear g.Q).analyticAt x).add (analyticAt_const (v:=g.offset))
  have ah : AnalyticAt ℝ h.undo (placed c (g.act x)):=by
    simpa only [Motion.undo,←linear_apply] using ((Cartesian.linear h.Q.transpose).analyticAt _).comp (analyticAt_id.sub (analyticAt_const (v:=h.offset)))
  have aq (y:V) : AnalyticAt ℝ Q.transpose.mulVec y:=by simpa only [←linear_apply] using (Cartesian.linear Q.transpose).analyticAt y
  refine ⟨(aq _).comp (f:=h.undo ∘ placed c ∘ g.act) (ah.comp (f:=placed c ∘ g.act) (af.comp ag)),?_⟩
  have unit {A:Mat} (o:A.transpose*A=1) : A.det≠0:=by
    have e:=congrArg Matrix.det o;rw [det_mul,det_transpose,det_one] at e;intro z;simp [z] at e
  have det : (jac (sphericalAligned c g h Q) x).det≠0:=by
    change (jac (Q.transpose.mulVec ∘ h.undo ∘ placed c ∘ g.act) x).det≠0
    rw [jac_comp _ _ _ (aq _).differentiableAt (ah.comp (f:=placed c ∘ g.act) (af.comp ag)).differentiableAt,
      jac_comp h.undo (placed c ∘ g.act) x ah.differentiableAt (af.comp ag).differentiableAt,
      jac_comp _ _ _ af.differentiableAt ag.differentiableAt,jac_linear,h.jac_undo,g.jac_act]
    simp only [det_mul,det_transpose];exact mul_ne_zero (unit orth) (mul_ne_zero (unit h.orthogonal) (mul_ne_zero (c.oriented _ hx).ne' (unit g.orthogonal)))
  intro y
  obtain ⟨a,eq⟩:=(Matrix.mulVec_surjective_iff_isUnit.mpr ((isUnit_iff_isUnit_det _).mpr det.isUnit)) y
  exact ⟨a,(mat_action _ _ _).symm.trans eq⟩
end
end Ericksen.Variable
