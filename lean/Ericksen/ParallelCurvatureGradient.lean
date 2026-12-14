import Ericksen.ParallelPairedReadings
namespace Ericksen.Repeated
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Phase Ericksen.Plane Ericksen.Compatibility
open scoped ContDiff
noncomputable section

/-- Divergence commutes with differentiation along a fixed Cartesian
direction. A director constant along that direction has constant divergence
along it, even when the other derivatives vary. -/
theorem divergence_constant_direction {n : V→V} {x d : V} (sn : ContDiffAt ℝ 2 n x)
    (ker : ∀ᶠ q in 𝓝 x,axisJet d n q=0) : axisJet d (vectorDiv n) x=0 := by
  let v (i : Fin 3) : V→ℝ:=fun q=>n q i
  have s (i) : ContDiffAt ℝ 2 (v i) x:=contDiffAt_pi.mp sn i
  have reg (i) :=(axis_jet_regular (k:=1) (s i) (basisVector i)).differentiableAt le_rfl
  have each (i) : axisJet d (axisJet (basisVector i) (v i)) x=0:=by
    have zero : axisJet d (v i) =ᶠ[𝓝 x] fun _=>0:=by
      filter_upwards [ker,sn.eventually (by decide)] with q h z
      have e:=hasFDerivAt_pi'.mp (z.differentiableAt (by decide)).hasFDerivAt i
      exact (DFunLike.congr_fun e.fderiv d).trans (congrFun h i)
    rw [axis_jet_commute (s i)]
    exact (DFunLike.congr_fun zero.fderiv_eq _).trans (by simp)
  have der:=HasFDerivAt.sum (u:=Finset.univ) (fun i _=>(reg i).hasFDerivAt)
  change fderiv ℝ (fun q=>∑ i,axisJet (basisVector i) (v i) q) x d=0
  rw [der.fderiv,ContinuousLinearMap.sum_apply]
  exact Finset.sum_eq_zero fun i _=>each i

/-- On the measured parallel frame the full Cartesian gradient of the
principal curvature is proportional to that curvature. Its coefficient uses
only the simple director and its first derivative. -/
theorem parallel_curvature_gradient {F D T n : V→V} {k p : V→ℝ} {x : V} {t : ℝ}
    (pt : 0<t) (dt : t≠1) (sf : ContDiffAt ℝ 3 F x) (sd : ContDiffAt ℝ 2 D x)
    (st : ContDiffAt ℝ 2 T x) (sn : ContDiffAt ℝ 4 n x) (sk : ContDiffAt ℝ 2 k x)
    (pr : pressureBalances (Tilt.tensor n n) p x)
    (g : ∀ᶠ z in 𝓝 x,gram ![D z,T z,n z] (fun _=>1) ∧ D z=D x ∧
      Tilt.dir D n z=0 ∧ Tilt.dir T n z=k z • T z ∧ pullMetric F z=1+(t^2-1) • vecMulVec (n z) (n z)) :
    k x=vectorDiv n x ∧ ∀ w : V, fderiv ℝ (vectorDiv n) x w=
      vectorDiv n x*(dot (Tilt.dir n n x) w-vectorDiv n x*dot (n x) w) := by
  let e : Fin 3→V→V:=![D,T,n]
  let B:=fun z=> -dot (Tilt.dir n n z) (T z)
  have n2:=sn.of_le (by decide : (2:WithTop ℕ∞)≤4)
  have se (i) : ContDiffAt ℝ 2 (e i) x:=by fin_cases i <;> first | exact sd | exact st | exact n2
  have sB : ContDiffAt ℝ 2 B x:=by
    have a : ContDiffAt ℝ 2 (Tilt.dir n n) x:=(sn.fderiv_right (m:=2) (by decide)).clm_apply n2
    exact (ContDiffAt.sum (s:=Finset.univ) fun i _=>(contDiffAt_pi.mp a i).mul (contDiffAt_pi.mp st i)).neg
  have gr : ∀ᶠ q in 𝓝 x,gram (fun i=>e i q) (fun _=>1):=by
    filter_upwards [g] with q h
    convert h.1 using 1;funext i;fin_cases i <;> rfl
  have flat : ∀ᶠ q in 𝓝 x,fderiv ℝ D q=0:=by
    filter_upwards [(g.mono fun _ h=>h.2.1).eventually_nhds] with q h
    exact (Filter.EventuallyEq.fderiv_eq (𝕜:=ℝ) (show D =ᶠ[𝓝 q] fun _=>D x from h)).trans (by simp)
  have data : ∀ᶠ q in 𝓝 x,k q=vectorDiv n q ∧ bracket T n q=k q • T q-B q • n q ∧
      along T p q= -B q ∧ along n p q=k q:=by
    filter_upwards [g,gr.eventually_nhds,flat,Filter.eventually_all.mpr (fun i=>(se i).eventually (by decide)),eventually_eventually_nhds.mpr pr] with q z gram0 zero reg prq
    have d i:=(reg i).differentiableAt (by decide : (1:WithTop ℕ∞)≤2)
    have div:=cone_principal_divergence d gram0 z.2.2.1 z.2.2.2.1
    have bend : Tilt.dir (e 2) (e 0) q=(0:ℝ) • e 2 q:=by change fderiv ℝ D q _=_;rw [zero];simp
    have rate:=cone_transverse_normal_rate d gram0 bend
    have dp:=(pressure_reads_force prq).self_of_nhds.2
    have force (w : V) : fderiv ℝ p q w=dot (Tilt.dir n n q) w+k q*dot (n q) w:=by
      rw [dp,Tilt.tensor_force n n (d 2) (d 2),show vectorDiv n q=k q from div];change dotProduct (_+_) _=_
      rw [add_dotProduct,smul_dotProduct];rfl
    have un : dot (Tilt.dir n n q) (n q)=0:=by have h:=ruling_frame_skew d gram0 (e 2) 2 2;change dot (Tilt.dir n n _) (n _)+dot (Tilt.dir n n _) (n _)=0 at h;linarith only [h]
    refine ⟨div.symm,congrArg₂ (·-·) z.2.2.2.1 rate,?_,?_⟩
    · change fderiv ℝ p q (T q)=_;rw [force,show dot (n q) (T q)=0 from z.1 2 1];simp [B]
    · change fderiv ℝ p q (n q)=_;rw [force,un,show dot (n q) (n q)=1 from z.1 2 2];ring
  have read : k =ᶠ[𝓝 x] vectorDiv n:=data.mono fun _ h=>h.1
  have sk3 : ContDiffAt ℝ 3 k x:=by
    apply ContDiffAt.congr_of_eventuallyEq _ read
    exact ContDiffAt.sum (s:=Finset.univ) fun i _=>((contDiffAt_pi.mp sn i).fderiv_right (m:=3) (by decide)).clm_apply contDiffAt_const
  have pr2:=Dilation.director_pressure_regular n2 pr
  have br:=data.mono fun _ h=>h.2.1
  have laws : ∀ᶠ q in 𝓝 x,along n k q= -(k q)^2 ∧ along T B q= -(B q)^2 ∧ along n B q= -2*k q*B q-along T k q:=by
    filter_upwards [g.eventually_nhds,data.eventually_nhds,pr2.eventually (by decide),sf.eventually (by decide),st.eventually (by decide),n2.eventually (by decide),sk.eventually (by decide),sB.eventually (by decide)] with q z h pp f tt nn kk bb
    have gm:=z.mono fun y l=>show gram ![D y,T y,n y] (fun _=>1) ∧ D y=D q ∧ _ from ⟨l.1,l.2.1.trans z.self_of_nhds.2.1.symm,l.2.2.2.2⟩
    have s:=parallel_paired_readings pt dt f tt nn (kk.differentiableAt (by decide)) gm (h.mono fun _ j=>j.2.1)
    have clos:=cone_angular_pressure_closure pp (tt.differentiableAt (by decide)) (nn.differentiableAt (by decide)) h.self_of_nhds.2.1 (bb.differentiableAt (by decide)) (h.mono fun _ j=>j.2.2)
    exact ⟨s.1,s.2,by linarith only [clos]⟩
  have TK:=parallel_work_transport ((sk3.eventually (by decide)).and ((sB.eventually (by decide)).and ((st.eventually (by decide)).and ((n2.eventually (by decide)).mono fun _ h=>h.differentiableAt (by decide))))) br laws
  have DK:=divergence_constant_direction (d:=D x) n2 (g.mono fun q h=>by change fderiv ℝ n q (D x)=_;rw [←h.2.1];exact h.2.2.1)
  have d i:=(se i).differentiableAt (by decide : (1:WithTop ℕ∞)≤2)
  have skw:=ruling_frame_skew d gr
  have aD : dot (Tilt.dir n n x) (D x)=0:=by
    have h:=skw (e 2) 2 0
    have z : Tilt.dir (e 2) (e 0) x=0:=by change fderiv ℝ D x _=0;rw [flat.self_of_nhds];rfl
    simpa [z,dot] using h
  have aN : dot (Tilt.dir n n x) (n x)=0:=by have h:=skw (e 2) 2 2;change dot (Tilt.dir n n _) (n _)+dot (Tilt.dir n n _) (n _)=0 at h;linarith only [h]
  refine ⟨read.self_of_nhds,?_⟩
  intro w
  have exp:=ruling_frame_expansion gr.self_of_nhds w
  rw [exp,map_add,map_add,map_smul,map_smul,map_smul]
  change _ • (axisJet (D x) (vectorDiv n) x)+_ • (fderiv ℝ (vectorDiv n) x (T x))+_ • (fderiv ℝ (vectorDiv n) x (n x))=_
  rw [DK,←read.fderiv_eq,show fderiv ℝ k x (T x)=_ from TK,show fderiv ℝ k x (n x)=_ from laws.self_of_nhds.1,←read.self_of_nhds]
  have eval (z : V) : dot (Tilt.dir n n x) z=dot z (T x)*dot (Tilt.dir n n x) (T x):=by
    conv_lhs=>rw [ruling_frame_expansion gr.self_of_nhds z]
    change dotProduct _ (_+_+_)=_
    simp only [dotProduct_add,dotProduct_smul,smul_eq_mul,show e 0 x=D x from rfl,show e 1 x=T x from rfl,show e 2 x=n x from rfl,aD,aN,mul_zero,zero_add,add_zero]
    change _*dot (Tilt.dir n n x) (D x)+_*dot (Tilt.dir n n x) (T x)+_*dot (Tilt.dir n n x) (n x)=_
    rw [aD,aN];ring
  rw [←exp,eval,show dot (n x) w=dot w (n x) from dotProduct_comm ..]
  change dot w (D x)*(0:ℝ)+dot w (T x)*(-(k x*(-dot (Tilt.dir n n x) (T x))))+dot w (n x)*(-(k x)^2)=_
  ring

end
end Ericksen.Repeated
