import Ericksen.PhysicalRulingAlternative
namespace Ericksen.Repeated
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Phase Ericksen.Plane
open scoped ContDiff
noncomputable section


/-- Differentiate a Euclidean scalar product of two vector readings in
an arbitrary constant Cartesian direction. -/
theorem cone_pair_derivative {A B : V→V} {x : V} (da : DifferentiableAt ℝ A x)
    (db : DifferentiableAt ℝ B x) (w : V) :
    fderiv ℝ (fun q=>dot (A q) (B q)) x w=dot (fderiv ℝ A x w) (B x)+dot (A x) (fderiv ℝ B x w) :=
  Tilt.dot_derivative (fun _=>w) A B da db

/-- The bilinear pullback Gram is constant along each radius at first
order when the stretching director is parallel on that radius. -/
theorem cone_metric_radial_rate {F n : V→V} {x c : V} {t : ℝ}
    (sf : ContDiffAt ℝ 2 F x) (dn : DifferentiableAt ℝ n x)
    (metric : ∀ᶠ q in 𝓝 x,pullMetric F q=1+(t^2-1) • vecMulVec (n q) (n q))
    (flat : fderiv ℝ n x (x-c)=0) (u v : V) :
    let J:=fderiv ℝ F x;let H:=fderiv ℝ (fderiv ℝ F) x
    dot (H (x-c) u) (J v)+dot (J u) (H (x-c) v)=0 := by
  let B (w : V) (q : V):=fderiv ℝ F q w
  let N (w : V) (q : V):=axisForm w (n q)
  have dJ:=(sf.fderiv_right (m:=1) (by decide)).differentiableAt (by decide)
  have dB (w : V) : DifferentiableAt ℝ (B w) x:=dJ.clm_apply (differentiableAt_const _)
  have jet (w : V) : fderiv ℝ (B w) x (x-c)=fderiv ℝ (fderiv ℝ F) x (x-c) w:=by
    unfold B;rw [fderiv_clm_apply dJ (differentiableAt_const _)];simp
  have dN (w : V) : DifferentiableAt ℝ (N w) x:=(axisForm w).differentiableAt.comp x dn
  have zero (w : V) : fderiv ℝ (N w) x (x-c)=0:=by
    change fderiv ℝ (axisForm w ∘ n) x (x-c)=_
    rw [fderiv_comp x (axisForm w).differentiableAt dn,(axisForm w).fderiv,ContinuousLinearMap.comp_apply,flat,map_zero]
  have eq : (fun q=> dot (B u q) (B v q)) =ᶠ[𝓝 x] fun q=>dot u v+((t^2-1)*(N u q*N v q)):=by
    filter_upwards [metric,sf.eventually (by decide)] with q m rf
    rw [show dot (B u q) (B v q)=_ from normal_developed_pair (rf.differentiableAt (by decide)) m u v]
    simp only [N,axisForm_apply,show dot u (n q)=dot (n q) u from dotProduct_comm u _,show dot v (n q)=dot (n q) v from dotProduct_comm v _,mul_assoc]
  have h:=DFunLike.congr_fun (eq.fderiv_eq (𝕜:=ℝ)) (x-c)
  rw [cone_pair_derivative (dB u) (dB v),jet,jet] at h
  have d:=((((dN u).hasFDerivAt.mul (dN v).hasFDerivAt).const_mul (t^2-1)).const_add (dot u v))
  rw [d.fderiv] at h
  simpa only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,zero,smul_zero,add_zero] using h

/-- For a normalized flat development of a radially invariant angular
metric the mixed radial Hessian vanishes. This establishes that its
Euclidean Euler field has the correct derivative in all three directions. -/
theorem cone_development_radial_hessian {F n : V→V} {x c : V} {t : ℝ}
    (sf : ContDiffAt ℝ 2 F x) (dn : DifferentiableAt ℝ n x)
    (sur : Function.Surjective (fderiv ℝ F x))
    (g : ∀ᶠ q in 𝓝 x,pullMetric F q=1+(t^2-1) • vecMulVec (n q) (n q) ∧ dot (n q) (q-c)=0)
    (flat : fderiv ℝ n x (x-c)=0) (w : V) : fderiv ℝ (fderiv ℝ F) x w (x-c)=0 := by
  let J:=fderiv ℝ F x
  let H:=fderiv ℝ (fderiv ℝ F) x
  let T (q : V):=fderiv ℝ F q (q-c)
  let B (v : V) (q : V):=fderiv ℝ F q v
  have dJ:=(sf.fderiv_right (m:=1) (by decide)).differentiableAt (by decide)
  have dR : DifferentiableAt ℝ (fun q : V=>q-c) x:=differentiableAt_id.sub_const _
  have dt : DifferentiableAt ℝ T x:=dJ.clm_apply dR
  have bt (v : V) : DifferentiableAt ℝ (B v) x:=dJ.clm_apply (differentiableAt_const _)
  have rt (v : V) : fderiv ℝ T x v=J v+H v (x-c):=by
    unfold T;rw [fderiv_clm_apply dJ dR,show fderiv ℝ (fun q : V=>q-c) x=_ from ((hasFDerivAt_id x).sub_const c).fderiv];simp [J,H]
  have bv (v z : V) : fderiv ℝ (B v) x z=H z v:=by unfold B;rw [fderiv_clm_apply dJ (differentiableAt_const _)];simp [H]
  have hs (u v : V) : H u v=H v u:=sf.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField]) u v
  have pair (u v : V) : dot (H u (x-c)) (J v)+dot (J u) (J v)+dot (T x) (H u v)=dot u v:=by
    have eq : (fun q=>dot (T q) (B v q)) =ᶠ[𝓝 x] fun q=>axisForm v (q-c):=by
      filter_upwards [g,sf.eventually (by decide)] with q h r
      simpa only [T,B,axisForm_apply,show dot v (q-c)=dot (q-c) v from dotProduct_comm ..,h.2,mul_zero,zero_mul,add_zero,dotProduct_comm] using normal_developed_pair (r.differentiableAt (by decide)) h.1 (q-c) v
    have z:=DFunLike.congr_fun (eq.fderiv_eq (𝕜:=ℝ)) u
    rw [cone_pair_derivative dt (bt v),rt,bv,show fderiv ℝ (fun q=>axisForm v (q-c)) x=_ from ((axisForm v).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const c)).fderiv] at z
    change dotProduct (_+_) (J v)+_=axisForm v u at z
    rw [add_dotProduct,axisForm_apply,show dot v u=dot u v from dotProduct_comm v u] at z
    change dotProduct (H u (x-c)) (J v)+dotProduct (J u) (J v)+dot (T x) (H u v)=_
    linarith only [z]
  have vanish (v : V) : dot (H w (x-c)) (J v)=0:=by
    have a:=pair w v;have b:=pair v w
    rw [hs v w,show dot (J v) (J w)=dot (J w) (J v) from dotProduct_comm ..,show dot v w=dot w v from dotProduct_comm ..] at b
    have rad:=cone_metric_radial_rate sf dn (g.mono fun _ h=>h.1) flat w v
    change dot (H (x-c) w) (J v)+dot (J w) (H (x-c) v)=0 at rad
    rw [hs (x-c) w,hs (x-c) v,show dot (J w) (H v (x-c))=dot (H v (x-c)) (J w) from dotProduct_comm ..] at rad
    linarith only [a,b,rad]
  obtain ⟨v,hv⟩:=sur (H w (x-c))
  exact dotProduct_self_eq_zero.mp (by simpa only [show J v=H w (x-c) from hv] using vanish v)

end
end Ericksen.Repeated
