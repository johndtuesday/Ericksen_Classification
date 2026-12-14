import Ericksen.ProperPoleCartesianStrain
import Ericksen.ProperPoleArea
import Ericksen.ProperPoleRayProfiles
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane
noncomputable section

/-- The original time recovered by the inverse chart is a single analytic
function of the normalized time on the image neighborhood. -/
theorem proper_inverse_clock {t p : V} {L : Fin 3 → V → ℝ} {X : V → V} {n i j : Fin 3}
    {e f g : ℝ} {h T : ℝ → ℝ} {K : PartialHomeomorph V V}
    (chart : centeredPoleChart L t X n i j p e f g h T K) :
    ∃ θ : ℝ → ℝ,AnalyticAt ℝ θ (K p 0) ∧ θ (K p 0)=p n ∧
      ∀ᶠ z in 𝓝 (K p),K.symm z n=θ (z 0) := by
  let q:=fun z : V=>K.symm z n
  have back:=chart.2.2.2.1
  have aq : AnalyticAt ℝ q (K p):=((ContinuousLinearMap.proj n : V →L[ℝ] ℝ).analyticAt _).comp back
  have zero (k : Fin 3) (nk : k≠0) : pd k q =ᶠ[𝓝 (K p)] 0 := by
    filter_upwards [centered_pole_inverse_tangents chart,back.eventually_analyticAt] with z obs a
    have v:=(obs.2 (basisVector k) (by simp [basisVector,nk,nk.symm])).1
    exact (DFunLike.congr_fun ((hasFDerivAt_pi'.mp a.differentiableAt.hasFDerivAt n).fderiv) _).trans v
  obtain ⟨aθ,eq⟩:=null_leaf_constant aq (zero 1 (by decide)) (zero 2 (by decide))
  refine ⟨_,aθ,?_,eq⟩
  exact eq.self_of_nhds.symm.trans (congrFun (K.left_inv chart.2.1) n)

/-- The derived Cartesian transport data used before the fixed-time
profile reduction. All velocities and shape entries refer to the same
time-normalized chart and the same original physical net. -/
def properDevelopedTransport (d : V) (L : Fin 3 → V → ℝ) (X : V → V) (n i j : Fin 3)
    (p : V) (e f g : ℝ) (h T : ℝ → ℝ) (K : PartialHomeomorph V V) : Prop :=
  let t:=fun m=>d m-d n
  let U:=properMaterialVelocity n h K
  let B:=fun a b : Fin 3=>fun z=>properShapePair L t n i j K z (basisVector a) (basisVector b)
  let z:=K p
  properPhysicalPoleRows d L X n i j p ∧ centeredPoleChart L t X n i j p e f g h T K ∧
  (∀ᶠ q in 𝓝 z,e*pd 1 (U 1) q=q 1*B 1 1 q ∧
    e*pd 2 (U 1) q+f*pd 1 (U 2) q=2*q 1*B 1 2 q ∧ f*pd 2 (U 2) q=q 1*B 2 2 q) ∧
  (∃ κ : ℝ → ℝ,AnalyticAt ℝ κ (z 0) ∧ ∀ᶠ q in 𝓝 z,pd 1 (U 1) q+pd 2 (U 2) q+U 1 q/q 1=κ (q 0)) ∧
  ∃ a b l u : ℝ,0<a ∧ z 1∈Ioo a b ∧ z 2/z 1∈Ioo l u ∧
    ∀ k : Fin 2,∀ r∈Ioo a b,∀ ξ∈Ioo l u,U (![1,2] k) ![z 0,r,r*ξ]=r*(U (![1,2] k) ![z 0,z 1,z 1*ξ]/z 1)

/-- The original proper-tangency data give (N7), the centered Euler
generator, and common local radial profiles for both Cartesian velocities,
at points arbitrarily close to the fully coupled mark and for every pole. -/
theorem physical_proper_tangency_transport {d : V} {f : BasedFrame d} {F J : Chart}
    {L : Fin 3 → V → ℝ} {X : V → V} (pos : ∀ k,0<d k) (inj : Function.Injective d)
    (lo : d 2<d 1) (hi : d 1<d 0) (net : physicalPrincipalNet f F J L)
    (law : ∀ᶠ y in 𝓝 F.base.coords,netCommonRate L (fun i=>(d i)⁻¹) X 1 y)
    (coupled : ∀ k m,k≠m → netD L k (L m) F.base.coords≠0) {n i j : Fin 3}
    (ij : i≠j) (ni : n≠i) (nj : n≠j) (tangent : ∀ᶠ y in 𝓝 F.base.coords,X y n=0) :
    ∃ᶠ p in 𝓝 F.base.coords,∃ e f g h T K,properDevelopedTransport d L X n i j p e f g h T K := by
  apply (physical_centered_pole_frequent pos inj lo hi net law coupled ij ni nj tangent).mono
  rintro p ⟨phys,e,f,g,h,T,K,c⟩
  have src:=c.2.1
  have lim : Tendsto K.symm (𝓝 (K p)) (𝓝 p) := by simpa only [K.left_inv src] using c.2.2.2.1.continuousAt.tendsto
  refine ⟨e,f,g,h,T,K,phys,c,proper_cartesian_strain_entries phys c,?_,centered_pole_velocity_profiles phys c⟩
  obtain ⟨θ,aθ,θp,read⟩:=proper_inverse_clock c
  have volume := centered_pole_volume ij ni nj phys c
  obtain ⟨_,_,_,_,_,_,_,_,ah,_,time,_⟩:=c
  have kt : AnalyticAt ℝ (fun s=> -deriv h s/(h s)^2) (p n) :=
    ah.deriv.neg.div (ah.pow 2) (pow_ne_zero 2 time.self_of_nhds.1.ne')
  refine ⟨_,(by rw [θp]; exact kt : AnalyticAt ℝ (fun s=> -deriv h s/(h s)^2) (θ (K p 0))).comp aθ,?_⟩
  filter_upwards [K.open_target.mem_nhds (K.map_source src),lim.eventually volume,read] with z inside eq old
  simpa only [K.right_inv inside,old,Function.comp_apply] using eq

end
end Ericksen.OneTwist
