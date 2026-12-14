import Ericksen.NormalSecondVariation
import Ericksen.NormalTangentComparison
namespace Ericksen.Repeated
open Filter Topology Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane
open scoped ContDiff
noncomputable section

/-- Equality of the two horizontal Gram matrices on the normal-coordinate germ. -/
def sharedLeafGram (X H : V → V) (z : V) : Prop :=
  ∀ᶠ y in 𝓝 z,∀ i j : Fin 3,i≠0 → j≠0 → dot (pd i X y) (pd j X y) = dot (pd i H y) (pd j H y)

/-- A constant scale passes through a coordinate derivative. -/
theorem normal_pd_scale (t : ℝ) {f : V → ℝ} {z : V} (df : DifferentiableAt ℝ f z) (i : Fin 3) :
    pd i (fun y=>t*f y) z=t*pd i f z := by
  unfold pd; rw [(df.hasFDerivAt.const_mul t).fderiv]; rfl

/-- Comparing the derivatives of the common leaf metric gives the exact reciprocal scaling
of the second form on a neighborhood. -/
theorem compared_second_forms {X H N M : V → V} {L : V → ℝ} {z : V} {t : ℝ}
    (sx : ContDiffAt ℝ 2 X z) (sh : ContDiffAt ℝ 2 H z) (sn : ContDiffAt ℝ 2 N z)
    (sm : ContDiffAt ℝ 2 M z) (sl : ContDiffAt ℝ 2 L z)
    (cx : normalChart X N L z) (ch : normalChart H M (fun y=>t*L y) z) (gr : sharedLeafGram X H z)
    {i j : Fin 3} (hi : i≠0) (hj : j≠0) :
    leafII X N i j =ᶠ[𝓝 z] fun y=>t*leafII H M i j y := by
  have g : metricEntry X i j =ᶠ[𝓝 z] metricEntry H i j := gr.mono fun _ h=>h i j hi hj
  filter_upwards [sx.eventually (by decide),sh.eventually (by decide),sn.eventually (by decide),
    sm.eventually (by decide),sl.eventually (by decide),eventually_eventually_nhds.mpr cx,
    eventually_eventually_nhds.mpr ch,g.eventuallyEq_nhds] with y x h n m l c d eq
  have e := pd_congr eq 0
  rw [normal_leaf_metric_rate x (n.differentiableAt (by decide)) (l.differentiableAt (by decide)) c hi hj,
    normal_leaf_metric_rate h (m.differentiableAt (by decide)) ((l.differentiableAt (by decide)).const_mul t) d hi hj] at e
  exact mul_left_cancel₀ (ne_of_gt (mul_pos (by norm_num : (0:ℝ)<2) c.self_of_nhds.1)) (by linarith only [e] : 2*L y*_=2*L y*(t*_))

/-- The two contractions needed in normal evolution follow from horizontal metric
and connection readings, without choosing principal or orthogonal leaf coordinates. -/
theorem compared_normal_contractions {X H N M : V → V} {L : V → ℝ} {z : V} {t : ℝ}
    (sx : ContDiffAt ℝ 2 X z) (sh : ContDiffAt ℝ 2 H z) (sn : ContDiffAt ℝ 2 N z)
    (sm : ContDiffAt ℝ 2 M z) (sl : ContDiffAt ℝ 2 L z)
    (cx : normalChart X N L z) (ch : normalChart H M (fun y=>t*L y) z) (gr : sharedLeafGram X H z)
    (jx : Function.Injective (fderiv ℝ X z)) (jh : Function.Injective (fderiv ℝ H z))
    {i j : Fin 3} (hi : i≠0) (hj : j≠0) :
    t * dot (pd 0 N z) (pd i (pd j X) z) = dot (pd 0 M z) (pd i (pd j H) z) ∧
    dot (pd i N z) (pd j N z) = t^2 * dot (pd i M z) (pd j M z) := by
  have dn:=sn.differentiableAt (by decide)
  have dm:=sm.differentiableAt (by decide)
  have dl:=sl.differentiableAt (by decide)
  have scaled (v w : V) : dot (t • v) w=t*dot v w := smul_dotProduct ..
  have scales (a k : Fin 3) (ha : a≠0) (hk : k≠0) : dot (pd a N z) (pd k X z)=dot (t • pd a M z) (pd k H z) := by
    rw [scaled];exact (compared_second_forms sx sh sn sm sl cx ch gr ha hk).self_of_nhds
  constructor
  · have a : dot (t • pd 0 N z) (N z)=0 := by rw [scaled,normal_derivative_tangent dn cx,mul_zero]
    have eq:=matched_tangent_pairing cx ch jx jh gr.self_of_nhds a (normal_derivative_tangent dm ch 0)
      (B:=pd i (pd j X) z) (D:=pd i (pd j H) z)
      (fun k hk=>by rw [scaled,normal_rate_reading sx dn dl cx k hk,normal_rate_reading sh dm (dl.const_mul t) ch k hk,normal_pd_scale t dl];ring)
      (fun k hk=>matched_leaf_connection sx sh gr hi hj hk)
    rwa [scaled] at eq
  · have a : dot (t • pd i M z) (M z)=0 := by rw [scaled,normal_derivative_tangent dm ch,mul_zero]
    have eq:=matched_tangent_pairing cx ch jx jh gr.self_of_nhds (normal_derivative_tangent dn cx i) a (scales i · hi ·) (scales j · hj ·)
    rw [scaled,show dot (pd i M z) (t • pd j M z)=t*dot (pd i M z) (pd j M z) from dotProduct_smul ..] at eq
    linarith only [eq]

end
end Ericksen.Repeated
