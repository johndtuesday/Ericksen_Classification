import Ericksen.PhysicalCylinderProfiles
import Ericksen.FixedMetric
namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame Ericksen.Repeated
open scoped ContDiff
noncomputable section

/-- The B.4 conjugate of a current Euclidean motion preserving the actual
inverse metric on a germ agrees with one reference-space Euclidean motion.
Both charts may be shrunk around the original and displaced particles. -/
theorem inverse_motion_of_preserved_metric {c : Chart} {z : V} (φ : Motion)
    (hz : z∈c.target) (hm : φ.act z∈c.target)
    (preserve : ∀ᶠ x in 𝓝 z,φ.Q.transpose*pullMetric (inverseCoord c) (φ.act x)*φ.Q=pullMetric (inverseCoord c) x) :
    ∃ ψ : Motion,(inverseCoord c ∘ φ.act ∘ placed c =ᶠ[𝓝 (inverseCoord c z)] ψ.act) ∧
      ∀ᶠ x in 𝓝 z,inverseCoord c (φ.act x)=ψ.act (inverseCoord c x) := by
  let f:=inverseCoord c;let g:=placed c;let o:=f z
  let H:=f ∘ φ.act ∘ g
  have sf {y : V} (hy : y∈c.target) : ContDiffAt ℝ ∞ f y:=c.smoothInverse.contDiffAt (c.openTarget.mem_nhds hy)
  have sg {y : V} (hy : y∈c.source) : ContDiffAt ℝ ∞ g y:=c.smooth.contDiffAt (c.openSource.mem_nhds hy)
  have sp : ContDiff ℝ ∞ φ.act:=(linear φ.Q).contDiff.add contDiff_const
  have ho : o∈c.source:=c.inverseMapsTo _ hz
  have go : g o=z:=congrArg Current.coords (c.rightInv _ hz)
  have gt : Tendsto g (𝓝 o) (𝓝 z):=by simpa only [go] using (sg ho).continuousAt.tendsto
  have pt:=sp.continuous.tendsto z
  have localdata:=gt.eventually (preserve.and ((pt.eventually (c.openTarget.mem_nhds hm)).and (c.openTarget.mem_nhds hz)))
  have gs : ContDiffAt ℝ ∞ H o := ((sf (go.symm ▸ hm : φ.act (g o)∈c.target)).comp (g o) sp.contDiffAt).comp o (sg ho)
  have gram : pullMetric H =ᶠ[𝓝 o] fun _=>1:=by
    filter_upwards [localdata,c.openSource.mem_nhds ho] with y h hy
    obtain ⟨inv,pm,gy⟩:=h
    let J:=jac g y;let K:=jac f (g y);let L:=jac f (φ.act (g y))
    have dg:=(sg hy).differentiableAt (by decide)
    have df:=(sf gy).differentiableAt (by decide)
    have dl:=(sf pm).differentiableAt (by decide)
    have dφ:=(φ.act_deriv (g y)).differentiableAt
    have back : f (g y)=y:=congrArg Material.coords (c.leftInv _ hy)
    have cancel : K*J=1:=mul_eq_one_comm.mp (by simpa only [show inverseCoord c (g y)=y from back] using chart_forward_inverse_matrix c gy)
    have preserve' : φ.Q.transpose*(L.transpose*L)*φ.Q=K.transpose*K:=by
      unfold pullMetric at inv;rw [chartJac_eq dl,chartJac_eq df] at inv;exact inv
    have jacH : jac H y=L*(φ.Q*J):=by
      change jac (f ∘ φ.act ∘ g) y=_
      rw [jac_comp f (φ.act ∘ g) y dl (dφ.comp y dg),jac_comp φ.act g y dφ dg,Motion.jac_act];rfl
    unfold pullMetric;rw [chartJac_eq (dl.comp y (dφ.comp y dg)),jacH,transpose_mul,transpose_mul]
    calc
      _=J.transpose*(φ.Q.transpose*(L.transpose*L)*φ.Q)*J:=by simp only [Matrix.mul_assoc]
      _=(K*J).transpose*(K*J):=by rw [preserve',transpose_mul];simp only [Matrix.mul_assoc]
      _=1:=by rw [cancel,transpose_one,one_mul]
  obtain ⟨ψ,act⟩:=rigid_of_unit_gram (gs.of_le (by decide)) gram
  refine ⟨ψ,act,?_⟩
  filter_upwards [(sf hz).continuousAt.tendsto.eventually act,c.openTarget.mem_nhds hz] with x eq hx
  have back : g (f x)=x:=congrArg Current.coords (c.rightInv _ hx)
  simpa only [H,Function.comp_apply,back] using eq
end
end Ericksen.Variable
