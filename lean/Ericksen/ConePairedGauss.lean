import Ericksen.ConeDevelopedCurvature
import Ericksen.RepeatedSphereRates
namespace Ericksen.Repeated
open Set Filter Topology Matrix Ericksen.Local Ericksen.Frame Ericksen.Phase Ericksen.Plane Ericksen.Compatibility
open Ericksen.Plane.Dilation (coneRadius)
open scoped ContDiff
noncomputable section

/-- At any point of the physical shell the source and developed
sphere metrics have curvature one. Subtracting their equations gives
the two separated angular rate identities in Lemma C.4. -/
theorem cone_paired_gauss {F T n : V→V} {k p : V→ℝ} {t : ℝ} {x c c' : V}
    (pt : 0<t) (dt : t≠1) (sf : ContDiffAt ℝ 3 F x) (st : ContDiffAt ℝ 2 T x)
    (sn : ContDiffAt ℝ 2 n x) (sk : ContDiffAt ℝ 2 k x)
    (g : ∀ᶠ z in 𝓝 x,dot (T z) (T z)=1 ∧ dot (n z) (n z)=1 ∧ dot (n z) (T z)=0)
    (shell : coneShellGerm F T n k p t x c c') :
    let r:=coneRadius c;let v:=fun z=>r z • T z;let m:=fun z=>r z • n z
    let K:=fun z=>r z*k z;let B:=fun z=> -r z*dot (Tilt.dir n n z) (T z)
    ∀ᶠ q in 𝓝 x,1= -(along v B q+(B q)^2)-(along m K q+(K q)^2) ∧
      1= -(along v B q+(B q)^2)-(along m K q+(K q)^2)/t^2 ∧
      along m K q= -(K q)^2 ∧ along v B q= -1-(B q)^2 := by
  intro r v m K B
  have sq (a z : V) : dot (z-a) (z-a)=(coneRadius a z)^2:=(Real.sq_sqrt (Finset.sum_nonneg (fun i _=>mul_self_nonneg ((z-a) i)))).symm
  have rad : ∀ᶠ z in 𝓝 x,0<r z:=shell.mono fun _ h=>h.1
  have bracketLaw : ∀ᶠ z in 𝓝 x,bracket v m z=K z • v z-B z • m z:=by
    filter_upwards [shell] with z ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,b,_⟩;exact b
  have base : ∀ᶠ z in 𝓝 x,let R:=z-c
      0<r z ∧ dot R R=(r z)^2 ∧ dot (T z) (T z)=1 ∧ dot (n z) (n z)=(1:ℝ)^2 ∧
      dot R (T z)=0 ∧ dot R (n z)=0 ∧ dot (n z) (T z)=0 ∧
      dot R (T z)=0 ∧ dot R (n z)=0 ∧ Tilt.dir T (fun y=>y-c) z=T z ∧ Tilt.dir n (fun y=>y-c) z=n z:=by
    filter_upwards [shell,g] with z h un
    have d:=(hasFDerivAt_id (𝕜:=ℝ) z).sub_const c
    exact ⟨h.1,sq c z,un.1,by simpa using un.2.1,h.2.2.1,h.2.2.2.1,un.2.2,h.2.2.1,h.2.2.2.1,DFunLike.congr_fun d.fderiv _,DFunLike.congr_fun d.fderiv _⟩
  let R:=fun z=>F z-c';let U:=fun z=>fderiv ℝ F z (T z);let N:=fun z=>fderiv ℝ F z (n z)
  have target : ∀ᶠ z in 𝓝 x,0<r z ∧ dot (R z) (R z)=(r z)^2 ∧ dot (U z) (U z)=1 ∧ dot (N z) (N z)=t^2 ∧
      dot (R z) (U z)=0 ∧ dot (R z) (N z)=0 ∧ dot (N z) (U z)=0 ∧ dot (z-c) (T z)=0 ∧ dot (z-c) (n z)=0 ∧
      Tilt.dir T R z=U z ∧ Tilt.dir n R z=N z:=by
    filter_upwards [shell,sf.eventually (by decide)] with z h d
    rcases h with ⟨pos,_,rt,rn,_,len,pair,_,uu,nn,nu,_⟩
    have dR:=((d.differentiableAt (by decide)).hasFDerivAt.sub_const c').fderiv
    exact ⟨pos,(sq c' (F z)).trans (congrArg (fun a : ℝ=>a^2) len),uu,nn,(pair _).trans rt,(pair _).trans rn,nu,rt,rn,DFunLike.congr_fun dR _,DFunLike.congr_fun dR _⟩
  filter_upwards [rad,bracketLaw.eventually_nhds,base.eventually_nhds,target.eventually_nhds,sf.eventually (by decide),st.eventually (by decide),sn.eventually (by decide),sk.eventually (by decide)] with q pos br src tgt f tt nn kk
  have dK:=((Dilation.cone_radial_regular c q pos).1.mul kk).differentiableAt (by decide)
  have dJ:=f.fderiv_right (m:=2) (by decide)
  have first:=cone_developed_curvature (B:=B) (by norm_num : 0<(1:ℝ)) (contDiffAt_id.sub contDiffAt_const) tt nn (tt.of_le (by decide)) (nn.of_le (by decide)) dK src br
  have second:=cone_developed_curvature pt ((f.of_le (by decide : (2:WithTop ℕ∞)≤3)).sub contDiffAt_const) (dJ.clm_apply tt) (dJ.clm_apply nn)
    (tt.of_le (by decide)) (nn.of_le (by decide)) dK tgt br
  have orig : 1= -(along v B q+(B q)^2)-(along m K q+(K q)^2):=by simpa using first
  exact ⟨orig,second,separate_spherical_curvatures pt dt orig second⟩

end
end Ericksen.Repeated
