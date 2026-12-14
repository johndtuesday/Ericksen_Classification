import Ericksen.RadialConeCenter
import Ericksen.ConeAngularReadings
namespace Ericksen.Repeated
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Phase Ericksen.Plane Ericksen.Compatibility
open Ericksen.Plane.Dilation (coneRadius)
open scoped ContDiff
noncomputable section

/-- The measured angular metric, frame, and pressure on a local punctured
shell, with centers in both normalized developments. All angular rates
are taken at actual physical points; the mark may have any positive radius. -/
def coneShellGerm (F T n : V→V) (k p : V→ℝ) (t : ℝ) (x c c' : V) : Prop :=
  let r:=coneRadius c
  let v:=fun q=>r q • T q
  let m:=fun q=>r q • n q
  let K:=fun q=>r q*k q
  let B:=fun q=> -r q*dot (Tilt.dir n n q) (T q)
  ∀ᶠ q in 𝓝 x,let J:=fderiv ℝ F q
    0<r q ∧ K q≠0 ∧ dot (q-c) (T q)=0 ∧ dot (q-c) (n q)=0 ∧
    F q-c'=J (q-c) ∧ coneRadius c' (F q)=r q ∧
    (∀ w,dot (F q-c') (J w)=dot (q-c) w) ∧ (∀ w,fderiv ℝ (fderiv ℝ F) q w (q-c)=0) ∧
    dot (J (T q)) (J (T q))=1 ∧ dot (J (n q)) (J (n q))=t^2 ∧ dot (J (n q)) (J (T q))=0 ∧
    along v p q= -B q ∧ along m p q=K q ∧ bracket v m q=K q • v q-B q • m q ∧
    along v K q+along m B q+2*K q*B q=0

/-- The radial ruling, physical projector pressure, and normalized
uniaxial metric give all shell measurements, including closed angular work. -/
theorem cone_shell_of_radial_frame {e : Fin 3→V→V} {F : V→V} {k b p : V→ℝ} {t : ℝ} {x c : V}
    (se : ∀ i,ContDiffAt ℝ 2 (e i) x) (sf : ContDiffAt ℝ 2 F x) (pt : 0<t)
    (pr : pressureBalances (Tilt.tensor (e 2) (e 2)) p x)
    (frame : ∀ᶠ q in 𝓝 x,gram (fun i=>e i q) (fun _=>1) ∧ k q≠0 ∧
      Tilt.dir (e 0) (e 2) q=0 ∧ Tilt.dir (e 1) (e 2) q=k q • e 1 q ∧
      ∀ w : V,fderiv ℝ (e 0) q w=b q • (w-dot w (e 0 q) • e 0 q))
    (rad : ∀ᶠ q in 𝓝 x,0<coneRadius c q ∧ b q≠0 ∧ e 0 q=b q • (q-c))
    (metric : ∀ᶠ q in 𝓝 x,pullMetric F q=1+(t^2-1) • vecMulVec (e 2 q) (e 2 q)) :
    ∃ c',coneShellGerm F (e 1) (e 2) k p t x c c' := by
  let r:=coneRadius c;let v:=fun q=>r q • e 1 q;let m:=fun q=>r q • e 2 q
  let K:=fun q=>r q*k q;let B:=fun q=> -r q*dot (Tilt.dir (e 2) (e 2) q) (e 1 q)
  have tang : ∀ᶠ q in 𝓝 x,dot (q-c) (e 1 q)=0 ∧ dot (q-c) (e 2 q)=0 ∧ fderiv ℝ (e 2) q (q-c)=0 ∧ Tilt.dir (e 2) (e 0) q=b q • e 2 q:=by
    filter_upwards [frame,rad] with q f h
    have de : q-c=(b q)⁻¹ • e 0 q:=by rw [h.2.2,smul_smul,inv_mul_cancel₀ h.2.1,one_smul]
    have orth (i : Fin 3) (z : dot (e 0 q) (e i q)=0) : dot (q-c) (e i q)=0:=by
      rw [de];change dotProduct (_ • _) _=0;rw [smul_dotProduct,show dotProduct (e 0 q) (e i q)=0 from z,smul_zero]
    refine ⟨orth 1 (f.1 0 1),orth 2 (f.1 0 2),?_,?_⟩
    · rw [de,map_smul,show fderiv ℝ (e 2) q (e 0 q)=0 from f.2.2.1,smul_zero]
    · simpa only [show dot (e 2 q) (e 0 q)=0 from f.1 2 0,zero_smul,sub_zero] using f.2.2.2.2 (e 2 q)
  obtain ⟨c',center⟩:=cone_development_center sf ((se 2).of_le (by decide)) pt (by
    filter_upwards [tang,frame,metric] with q a f g
    exact ⟨g,(dotProduct_comm ..).trans a.2.1,f.1 2 2,a.2.2.1⟩)
  have preg:=Dilation.director_pressure_regular (se 2) pr
  have smooth:=Filter.eventually_all.mpr fun i=>(se i).eventually (by decide)
  have reads : ∀ᶠ q in 𝓝 x,along v p q= -B q ∧ along m p q=K q ∧ bracket v m q=K q • v q-B q • m q := by
    filter_upwards [smooth,tang,rad,frame,(frame.mono fun _ h=>h.1).eventually_nhds,eventually_eventually_nhds.mpr pr] with q se a h f gr pp
    exact cone_lifted_readings (fun i=>(se i).differentiableAt (by decide)) gr pp a.1 a.2.1 h.1 f.2.2.1 f.2.2.2.1 a.2.2.2
  refine ⟨c',?_⟩
  filter_upwards [frame,rad,tang,center,reads,reads.eventually_nhds,metric,smooth,sf.eventually (by decide),preg.eventually (by decide)] with q f h a ctr rd near met se sF sP
  have gr:=f.1
  have angular:=cone_angular_pair (sF.differentiableAt (by decide)) met (gr 2 1) (gr 1 1) (gr 2 2) a.1 a.2.1
  have dr:=(cone_radius_derivative h.1).differentiableAt
  have dn:=((se 2).fderiv_right (m:=1) (by decide)).clm_apply ((se 2).of_le (by decide : (1:WithTop ℕ∞)≤2))
  have dotdiff : DifferentiableAt ℝ (fun y=>dot (Tilt.dir (e 2) (e 2) y) (e 1 y)) q:=
    DifferentiableAt.sum (u:=Finset.univ) fun i _=>(differentiableAt_pi.mp (dn.differentiableAt (by decide)) i).mul (differentiableAt_pi.mp ((se 1).differentiableAt (by decide)) i)
  exact ⟨h.1,mul_ne_zero h.1.ne' f.2.1,a.1,a.2.1,ctr.1,ctr.2.1,ctr.2.2.1,ctr.2.2.2,angular.1,angular.2.1,angular.2.2.1,rd.1,rd.2.1,rd.2.2,
    cone_angular_pressure_closure sP (dr.smul ((se 1).differentiableAt (by decide))) (dr.smul ((se 2).differentiableAt (by decide))) rd.2.2 (dr.neg.mul dotdiff) (near.mono fun _ z=>⟨z.1,z.2.1⟩)⟩

end
end Ericksen.Repeated
