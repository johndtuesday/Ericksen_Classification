import Ericksen.PhysicalRulingAlternative
import Ericksen.SphereCurvature
namespace Ericksen.Repeated
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Phase Ericksen.Plane
open scoped ContDiff
noncomputable section

open Ericksen.Compatibility
open Ericksen.Plane.Dilation (coneRadius)

/-- Differential of physical radius off the vertex, in the manuscript's
Euclidean metric on the Cartesian coordinates. -/
theorem cone_radius_derivative {c q : V} (h : 0<coneRadius c q) :
    HasFDerivAt (coneRadius c) ((coneRadius c q)⁻¹ • axisForm (q-c)) q := by
  let f (y : V):=y-c
  have d : HasFDerivAt f (ContinuousLinearMap.id ℝ V) q:=(hasFDerivAt_id q).sub_const c
  have sq : HasFDerivAt (fun y=>dot (f y) (f y)) ((2:ℝ) • axisForm (q-c) : V→L[ℝ]ℝ) q:=by
    have diff : DifferentiableAt ℝ (fun y=>dot (f y) (f y)) q:=DifferentiableAt.sum (u:=Finset.univ) fun i _=>(differentiableAt_pi.mp d.differentiableAt i).mul (differentiableAt_pi.mp d.differentiableAt i)
    apply diff.hasFDerivAt.congr_fderiv
    ext w
    change along (fun _=>w) (fun z=>dot (f z) (f z)) q=_
    rw [Tilt.dot_derivative (fun _=>w) f f d.differentiableAt d.differentiableAt]
    change dot (fderiv ℝ f q w) (q-c)+dot (q-c) (fderiv ℝ f q w)=2*axisForm (q-c) w
    rw [d.fderiv,ContinuousLinearMap.id_apply,axisForm_apply,show dot w (q-c)=dot (q-c) w from dotProduct_comm ..];ring
  have nz : dot (f q) (f q)≠0:= (Real.sqrt_pos.mp h).ne'
  apply ((Real.hasDerivAt_sqrt nz).comp_hasFDerivAt q sq).congr_fderiv
  change (1/(2*coneRadius c q)) • ((2:ℝ) • axisForm (q-c)) = _
  rw [smul_smul]
  congr 1
  change 1/(2*coneRadius c q)*2=(coneRadius c q)⁻¹
  field_simp

/-- Divergence of the simple unit director equals the curved principal
value. The radial null direction has zero contribution to the trace. -/
theorem cone_principal_divergence {e : Fin 3→V→V} {q : V} {k : ℝ}
    (d : ∀ i,DifferentiableAt ℝ (e i) q) (gr : ∀ᶠ z in 𝓝 q,gram (fun i=>e i z) (fun _=>1))
    (ker : Tilt.dir (e 0) (e 2) q=0) (curv : Tilt.dir (e 1) (e 2) q=k • e 1 q) :
    vectorDiv (e 2) q=k := by
  let T:=e 1 q;let N:=e 2 q;let J:=fderiv ℝ (e 2) q
  have read (w : V) : J w=dot w T • (k • T)+dot w N • J N:=by
    conv_lhs => rw [ruling_frame_expansion gr.self_of_nhds w,map_add,map_add,map_smul,map_smul,map_smul,show J (e 0 q)=0 from ker,
      show J (e 1 q)=k • T from curv,smul_zero,zero_add]
  have comp (i : Fin 3) : partialD i (fun z=>e 2 z i) q=k*(T i*T i)+N i*J N i:=by
    have r:=congrFun (read (basisVector i)) i
    have proj (v : V) : dot (basisVector i) v=v i:=by fin_cases i <;> simp [dot,basisVector,Fin.sum_univ_three]
    rw [proj,proj] at r
    have jet:=DFunLike.congr_fun ((hasFDerivAt_pi'.mp (d 2).hasFDerivAt i).fderiv) (basisVector i)
    change partialD i (fun z=>e 2 z i) q=J (basisVector i) i at jet
    rw [jet,r];simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul];ring
  have zero:=ruling_frame_skew d gr (e 2) 2 2
  change dot (J N) N+dot (J N) N=0 at zero
  have z : dot N (J N)=0:=by rw [show dot N (J N)=dot (J N) N from dotProduct_comm ..];linarith only [zero]
  have tt : dot T T=1:=gr.self_of_nhds 1 1
  unfold vectorDiv; simp only [comp,Fin.sum_univ_three]
  simp only [dot,Fin.sum_univ_three] at z tt
  linear_combination k*tt+z

/-- Angular connection of an orthonormal tangent pair. Here h is the
coefficient of the simple director in the derivative of the transverse
unit tangent along the simple director. -/
theorem cone_transverse_normal_rate {e : Fin 3→V→V} {q : V} {b : ℝ}
    (d : ∀ i,DifferentiableAt ℝ (e i) q) (gr : ∀ᶠ z in 𝓝 q,gram (fun i=>e i z) (fun _=>1))
    (bend : Tilt.dir (e 2) (e 0) q=b • e 2 q) :
    Tilt.dir (e 2) (e 1) q= -dot (Tilt.dir (e 2) (e 2) q) (e 1 q) • e 2 q := by
  let w:=Tilt.dir (e 2) (e 1) q
  have z:=ruling_frame_skew d gr (e 2) 1 0
  rw [bend,show dot (b • e 2 q) (e 1 q)=b*dot (e 2 q) (e 1 q) from smul_dotProduct ..,show dot (e 2 q) (e 1 q)=0 from gr.self_of_nhds 2 1,mul_zero,add_zero] at z
  have g:=ruling_frame_skew d gr (e 2) 1 1
  have t : dot w (e 1 q)=0:=by change dot w (e 1 q)+dot w (e 1 q)=0 at g;linarith
  have n:=ruling_frame_skew d gr (e 2) 1 2
  have h:=ruling_frame_expansion gr.self_of_nhds w
  simpa only [show dot w (e 0 q)=0 from z,t,zero_smul,zero_add,show dot w (e 2 q)=_ from eq_neg_of_add_eq_zero_left n] using h

/-- Angular pressure and bracket readings lifted to the physical shell.
The pressure potential is the original equilibrating pressure. -/
theorem cone_lifted_readings {e : Fin 3→V→V} {p : V→ℝ} {c q : V} {k b : ℝ}
    (d : ∀ i,DifferentiableAt ℝ (e i) q) (gr : ∀ᶠ z in 𝓝 q,gram (fun i=>e i z) (fun _=>1))
    (pr : pressureBalances (Tilt.tensor (e 2) (e 2)) p q)
    (rt : dot (q-c) (e 1 q)=0) (rn : dot (q-c) (e 2 q)=0) (rp : 0<coneRadius c q)
    (ker : Tilt.dir (e 0) (e 2) q=0) (curv : Tilt.dir (e 1) (e 2) q=k • e 1 q) (bend : Tilt.dir (e 2) (e 0) q=b • e 2 q) :
    let r:=coneRadius c;let v:=fun z=>r z • e 1 z;let m:=fun z=>r z • e 2 z
    let K:=r q*k;let B:= -r q*dot (Tilt.dir (e 2) (e 2) q) (e 1 q)
    along v p q= -B ∧ along m p q=K ∧ bracket v m q=K • v q-B • m q := by
  intro r v m K B
  have dp:=(pressure_reads_force pr).self_of_nhds.2
  have div:=cone_principal_divergence d gr ker curv
  have press (w : V) : fderiv ℝ p q w=dot (Tilt.dir (e 2) (e 2) q) w+k*dot (e 2 q) w:=by
    rw [dp,Tilt.tensor_force _ _ (d 2) (d 2),div];change dotProduct (_+_) _=_
    rw [add_dotProduct,smul_dotProduct];rfl
  have unit : dot (Tilt.dir (e 2) (e 2) q) (e 2 q)=0:=by have h:=ruling_frame_skew d gr (e 2) 2 2;linarith only [h]
  have dr:=cone_radius_derivative rp
  have r0 (i : Fin 3) (h : dot (q-c) (e i q)=0) : along (e i) r q=0:=by
    unfold along;rw [show fderiv ℝ r q=_ from dr.fderiv];change _*axisForm (q-c) (e i q)=0;rw [axisForm_apply,h,mul_zero]
  have der (i j : Fin 3) (h : dot (q-c) (e i q)=0) :
      fderiv ℝ (fun z=>r z • e j z) q (r q • e i q)=r q • (r q • Tilt.dir (e i) (e j) q):=by
    rw [map_smul];change _ • Tilt.dir (e i) (fun z=>r z • e j z) q=_
    rw [Tilt.dir_smul _ _ _ dr.differentiableAt (d j),r0 i h,zero_smul,add_zero]
  constructor
  · change fderiv ℝ p q (r q • e 1 q)= -B
    rw [map_smul,press,show dot (e 2 q) (e 1 q)=0 from gr.self_of_nhds 2 1];dsimp [B];ring
  constructor
  · change fderiv ℝ p q (r q • e 2 q)=K
    rw [map_smul,press,unit,show dot (e 2 q) (e 2 q)=1 from gr.self_of_nhds 2 2];simp [K,smul_eq_mul]
  · unfold bracket v m
    rw [der 1 2 rt,der 2 1 rn,curv,cone_transverse_normal_rate d gr bend]
    ext i;simp only [K,B,v,m,Pi.sub_apply,Pi.smul_apply,smul_eq_mul];ring

/-- Closed angular pressure work directly on the punctured physical shell,
using the two measured derivatives and the lifted frame bracket. -/
theorem cone_angular_pressure_closure {v m : V→V} {K B p : V→ℝ} {x : V}
    (reg : ContDiffAt ℝ 2 p x) (dv : DifferentiableAt ℝ v x) (dm : DifferentiableAt ℝ m x)
    (br : bracket v m x=K x • v x-B x • m x) (db : DifferentiableAt ℝ B x)
    (readings : ∀ᶠ q in 𝓝 x,along v p q= -B q ∧ along m p q=K q) :
    along v K x+along m B x+2*K x*B x=0 := by
  have h:=commutes_on_scalar v m p x reg dv dm
  have one:=Filter.EventuallyEq.fderiv_eq (𝕜:=ℝ) (show along v p =ᶠ[𝓝 x] (fun q=> -B q) from readings.mono fun _ z=>z.1)
  have two:=Filter.EventuallyEq.fderiv_eq (𝕜:=ℝ) (show along m p =ᶠ[𝓝 x] K from readings.mono fun _ z=>z.2)
  have a:=readings.self_of_nhds
  rw [br,map_sub,map_smul,map_smul] at h
  change _=K x*along v p x-B x*along m p x at h
  rw [a.1,a.2] at h
  change fderiv ℝ (along m p) x (v x)-fderiv ℝ (along v p) x (m x)=_ at h
  rw [one,two,db.hasFDerivAt.neg.fderiv] at h
  change _ - -(fderiv ℝ B x (m x))=_ at h
  unfold along;linarith only [h]

end
end Ericksen.Repeated
