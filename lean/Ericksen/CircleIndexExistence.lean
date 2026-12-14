import Ericksen.CircleIndexHomotopy
import Mathlib.Topology.Instances.AddCircle

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology

/-- A continuous argument on one compact fiber propagates across a
preconnected parameter space when the complex family is everywhere nonzero.
The lift is asserted separately on each fiber. -/
theorem compact_fiber_argument {X K : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    [TopologicalSpace K] [CompactSpace K] (H : X × K → ℂ) (cH : Continuous H) (nz : ∀ p,H p≠0)
    (a b : X) (init : ∃ B : K → ℝ,Continuous B ∧ ∀ z,circleMap 0 ‖H (a,z)‖ (B z)=H (a,z)) :
    ∃ B : K → ℝ,Continuous B ∧ ∀ z,circleMap 0 ‖H (b,z)‖ (B z)=H (b,z) := by
  let P (x : X) := ∃ B : K → ℝ,Continuous B ∧ ∀ z,circleMap 0 ‖H (x,z)‖ (B z)=H (x,z)
  have transfer (x y : X) (slit : ∀ z,H (y,z)/H (x,z)∈Complex.slitPlane) : P x → P y := by
    rintro ⟨B,cB,lift⟩
    let G (z : K) := H (y,z)/H (x,z)
    have continuousSlice (v : X) : Continuous (fun z=>H (v,z)):=cH.comp (continuous_const.prodMk continuous_id)
    have cG : Continuous G:=(continuousSlice y).div (continuousSlice x) (fun z=>nz _)
    have carg : Continuous (fun z=>(G z).arg) := continuous_iff_continuousAt.mpr fun z=>
      (Complex.continuousAt_arg (show G z∈Complex.slitPlane from slit z)).comp (f:=G) cG.continuousAt
    refine ⟨fun z=>B z+(G z).arg,cB.add carg,fun z=>?_⟩
    have eq : H (x,z)*G z=H (y,z):=mul_div_cancel₀ _ (nz _)
    rw [←eq,norm_mul,←circleMap_zero_mul,lift,circleMap_zero,Complex.norm_mul_exp_arg_mul_I]
  have loc : IsLocallyConstant P := (IsLocallyConstant.iff_eventually_eq _).mpr (fun x=>
    (compact_family_slit H cH nz x).mono fun y h=>propext
      ⟨transfer y x (fun z=>(h z).2),transfer x y (fun z=>(h z).1)⟩)
  exact Eq.mp (loc.apply_eq_of_preconnectedSpace a b) init

/-- A nonzero continuous path admits a continuous argument on a closed interval. -/
theorem interval_argument (f : ℝ → ℂ) (cf : Continuous f) (nz : ∀ t,f t≠0)
    (T : ℝ) (pos : 0<T) : ∃ B : ℝ → ℝ,Continuous B ∧ ∀ t∈Icc 0 T,circleMap 0 ‖f t‖ (B t)=f t := by
  let K:=Icc (0:ℝ) T
  let H (p : ℝ × K) := f (p.1*p.2.val)
  have ch : Continuous H:=cf.comp (continuous_fst.mul (continuous_subtype_val.comp continuous_snd))
  obtain ⟨B,cB,hB⟩:=compact_fiber_argument H ch (fun _=>nz _) 0 1
    ⟨fun _=>(f 0).arg,continuous_const,fun z=>by simp [H,circleMap_zero,Complex.norm_mul_exp_arg_mul_I]⟩
  refine ⟨fun t=>B (projIcc 0 T pos.le t),cB.comp continuous_projIcc,fun t ht=>?_⟩
  simpa [projIcc_of_mem pos.le ht,H] using hB ⟨t,ht⟩

/-- Every continuous nonvanishing periodic loop has exactly one winding
integer in the manuscript's lift convention, with increment at every base time. -/
theorem circle_index_exists_unique (f : ℝ → ℂ) (cf : Continuous f)
    (pf : Function.Periodic f (2*Real.pi)) (nz : ∀ t,f t≠0) : ∃! k : ℤ,hasCircleIndex f k := by
  let T:=2*Real.pi
  have pos : 0<T:=Real.two_pi_pos
  letI : Fact (0<T):=⟨pos⟩
  obtain ⟨B,cB,hB⟩:=interval_argument f cf nz T pos
  have endval : f T=f 0:=by simpa [T] using pf 0
  have ends : circleMap 0 ‖f 0‖ (B T)=circleMap 0 ‖f 0‖ (B 0) := by
    rw [hB 0 ⟨le_rfl,pos.le⟩,←endval];exact hB T ⟨pos.le,le_rfl⟩
  obtain ⟨k,angle⟩:=(circleMap_eq_circleMap_iff 0 (norm_ne_zero_iff.mpr (nz 0))).mp ends
  have inc : B T=B 0+T*k := by
    have v:=congrArg Complex.im angle
    simpa [T,Complex.mul_im,Complex.mul_re,mul_comm,mul_assoc,mul_left_comm] using v
  let residual (t : ℝ):=B t-t*k
  have agree : residual 0=residual T:=by simp [residual,inc]
  let lifted:=AddCircle.liftIco T 0 residual
  let correction (t : ℝ):=lifted (t : AddCircle T)
  have ccor : Continuous correction:=
    (AddCircle.liftIco_zero_continuous agree (cB.sub (continuous_id.mul continuous_const)).continuousOn).comp
      (AddCircle.continuous_mk' T)
  have pc : Function.Periodic correction T:=fun t=>congrArg lifted (AddCircle.coe_add_period T t)
  let L (t : ℝ):=correction t+t*k
  have shift (t : ℝ) : L (t+T)=L t+T*k:=by simp only [L,pc t];ring
  let g (t : ℝ):=circleMap 0 ‖f t‖ (L t)
  have pg : Function.Periodic g T:=by
    intro t;change circleMap 0 ‖f (t+T)‖ (L (t+T))=_
    rw [pf t,shift,mul_comm T,←zsmul_eq_mul]
    exact (periodic_circleMap 0 ‖f t‖).zsmul k (L t)
  have localLift (t : ℝ) (ht : t∈Ico 0 T) : g t=f t := by
    have eq : correction t=residual t:=AddCircle.liftIco_zero_coe_apply ht
    simpa only [g,L,eq,residual,sub_add_cancel] using hB t ⟨ht.1,ht.2.le⟩
  have allLift (t : ℝ) : g t=f t := by
    let v:=toIcoMod pos 0 t
    let n:=toIcoDiv pos 0 t
    have rep : v+n • T=t:=toIcoMod_add_toIcoDiv_zsmul pos 0 t
    rw [←rep,pg.zsmul n,pf.zsmul n]
    exact localLift v (by simpa [v] using toIcoMod_mem_Ico pos 0 t)
  have hk : hasCircleIndex f k:=⟨cf,pf,nz,L,ccor.add (continuous_id.mul continuous_const),allLift,shift⟩
  exact ⟨k,hk,fun _ h=>circle_index_unique h hk⟩

end
end Ericksen.Plane.Dilation
