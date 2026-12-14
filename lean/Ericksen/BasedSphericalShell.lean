import Ericksen.SphericalShellContinuation
import Ericksen.SphericalAlignedDerivative

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame
open scoped ContDiff
noncomputable section

set_option maxHeartbeats 900000

/-- A positive-radius germ of the aligned radial formula gives a regular
spherical chart at the physical mark, including a pole of the original angles.
Only a proper rotation of the spherical parameter axes is used. -/
theorem based_spherical_shell {c:Chart} (g h:Motion) {Q:Mat} (orth:Q.transpose*Q=1) {C:ℝ}
    {w:V} (mark:g.act w=c.base.coords)
    (law:∀ᶠ x in 𝓝 w,let R:=normRadius x;0<R ∧ 0<Q.det*R^3+C ∧
      sphericalAligned c g h Q x=(F4.radius Q.det C R/R) • x) :
    ∃ (P:Mat) (po:P.transpose*P=1),P.det=Q.det ∧ listedFamily c (.sphereSphere P C po) := by
  let R:=normRadius w
  have pos:0<R:=law.self_of_nhds.1
  have nw:w≠0:=by intro z;change 0<normRadius w at pos;simp [z,normRadius,dot] at pos
  obtain ⟨S,os,ds,eq⟩:=marked_equatorial_frame nw
  let P:=Q*S
  have po : P.transpose*P=1:=by simp [P,transpose_mul,Matrix.mul_assoc,←Matrix.mul_assoc Q.transpose Q,orth,os]
  have dp : P.det=Q.det:=by simp [P,det_mul,ds]
  let G:Motion:=⟨g.Q*S,by simp [transpose_mul,Matrix.mul_assoc,←Matrix.mul_assoc g.Q.transpose g.Q,g.orthogonal,os],g.offset⟩
  have pose (z:V) : G.act z=g.act (S.mulVec z):=by simp only [G,Motion.act,mulVec_mulVec]
  let f:=Family.sphereSphere P C po
  let t:V:=![R,Real.pi/2,Real.pi/2]
  have ang:Real.sin (t 1)≠0:=by change Real.sin (Real.pi/2)≠0;rw [Real.sin_pi_div_two];norm_num
  have st:S.mulVec (f.source t)=w:=eq
  have base:G.act (f.source t)=c.base.coords:=by rw [pose,st,mark]
  have sf : ContDiffAt ℝ 2 F4.source t:=spherical_parameters_measure.1.contDiffAt.of_le (by decide)
  have sm : ContDiffAt ℝ 2 (G.act ∘ f.source) t:=by
    have sg:ContDiff ℝ 2 G.act:=by simpa only [Motion.act,←linear_apply] using (Cartesian.linear G.Q).contDiff.add (contDiff_const (c:=G.offset))
    exact sg.contDiffAt.comp t sf
  have det : (jac (G.act ∘ f.source) t).det≠0:=by
    change (jac (G.act ∘ F4.source) t).det≠0
    rw [jac_comp _ _ _ (G.act_deriv _).differentiableAt (sf.differentiableAt (by decide)),G.jac_act,det_mul]
    have GG:=congrArg Matrix.det G.orthogonal;rw [det_mul,det_transpose,det_one] at GG
    exact mul_ne_zero (by intro z;simp [z] at GG) (isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp (F4.source_unit t pos ang)))
  have lim : Tendsto (fun q=>S.mulVec (f.source q)) (𝓝 t) (𝓝 w):=by
    rw [←st];simpa only [←linear_apply] using ((Cartesian.linear S).continuous.continuousAt.comp (f:=F4.source) (x:=t) sf.continuousAt).tendsto
  have positive : ∀ᶠ q:V in 𝓝 t,0<q 0 := (continuous_apply (0:Fin 3)).continuousAt.tendsto.eventually (eventually_gt_nhds pos)
  have sine : ∀ᶠ q:V in 𝓝 t,Real.sin (q 1)≠0 := (Real.continuous_sin.comp (continuous_apply (1:Fin 3))).continuousAt.eventually_ne ang
  have data:∀ᶠ q in 𝓝 t,f.regular q ∧ placed c (G.act (f.source q))=h.act (f.current q):=by
    filter_upwards [lim.eventually law,positive,sine] with q row qr qs
    let z:=S.mulVec (f.source q)
    let m:Motion:=⟨S,os,0⟩
    have sq:dot z z=(q 0)^2:=(motion_column_pair m _ _).trans (spherical_parameters_measure.2 ..).2
    have len:normRadius z=q 0:=by rw [normRadius,sq,Real.sqrt_sq qr.le]
    change 0<normRadius z ∧ 0<Q.det*(normRadius z)^3+C ∧ sphericalAligned c g h Q z=_ at row
    rw [len] at row
    refine ⟨⟨qr,by rw [dp];exact row.2.1,qs⟩,?_⟩
    have un : h.undo (placed c (g.act z))=Q.mulVec (sphericalAligned c g h Q z):=by
      dsimp only [sphericalAligned];rw [mulVec_mulVec,mul_eq_one_comm.mpr orth,one_mulVec]
    rw [row.2.2] at un
    rw [pose,←h.act_undo (placed c (g.act (S.mulVec (f.source q))))]
    apply congrArg h.act
    rw [un];change Q.mulVec ((F4.radius Q.det C (q 0)/q 0) • S.mulVec (spherical (q 0) (q 1) (q 2)))=P.mulVec (spherical (F4.radius P.det C (q 0)) (q 1) (q 2))
    rw [dp,(spherical_parameters_measure.2 (q 0) ..).1,(spherical_parameters_measure.2 (F4.radius Q.det C (q 0)) ..).1]
    simp only [mulVec_smul,smul_smul,div_mul_cancel₀ _ qr.ne',mulVec_mulVec,P]
  exact ⟨P,po,dp,listed_of_parameter_germ c f G h t base sm det (data.mono fun _ j=>j.1) (data.mono fun _ j=>j.2)⟩
end
end Ericksen.Variable
