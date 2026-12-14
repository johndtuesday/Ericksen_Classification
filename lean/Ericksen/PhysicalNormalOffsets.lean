import Ericksen.InvariantDistanceNormal
import Ericksen.ClockLocalFlow
namespace Ericksen.Variable
open Set Filter Topology Metric Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame Ericksen.Repeated
open scoped ContDiff
noncomputable section

/-- A smooth Euclidean eikonal germ has a common interval of straight
normal trajectories for all starting points on a smaller neighborhood.
The distance increases by exactly the signed translation parameter. -/
theorem distance_normal_lines {d : V → ℝ} {z : V} (sd : ContDiffAt ℝ ∞ d z)
    (unit : ∀ᶠ y in 𝓝 z,dot (invariantGradient d y) (invariantGradient d y)=1) :
    let n:=invariantGradient d
    ∀ᶠ q : ℝ × V in 𝓝 (0,z),n (q.2+q.1 • n q.2)=n q.2 ∧ d (q.2+q.1 • n q.2)=d q.2+q.1 := by
  intro n
  have sn : ContDiffAt ℝ ∞ n z:=contDiffAt_pi.mpr fun i=>pd_smooth sd i
  obtain ⟨F,sF,zero,flow⟩:=clock_local_flow (sn.of_le (by decide))
  have tend : Tendsto F (𝓝 ((0:ℝ),z)) (𝓝 z):=by simpa only [zero] using sF.continuousAt.tendsto
  have law:=((sd.of_le (show (2:WithTop ℕ∞)≤∞ by decide)).eventually (by decide)).and
    (((sn.of_le (show (1:WithTop ℕ∞)≤∞ by decide)).eventually (by decide)).and (eventually_eventually_nhds.mpr unit))
  obtain ⟨I,mi,U,mu,sub⟩:=mem_nhds_prod_iff.mp (flow.and (tend.eventually law))
  obtain ⟨r,pr,inside⟩:=Metric.mem_nhds_iff.mp mi
  let T:=ball (0:ℝ) r
  have ht : (0:ℝ)∈T:=mem_ball_self pr
  filter_upwards [prod_mem_nhds (ball_mem_nhds (0:ℝ) pr) mu] with q h
  obtain ⟨t,x⟩:=q
  let f:=fun s : ℝ=>F (s,x)
  have jet (s : ℝ) (hs : s∈T) :
      HasDerivAt f (n (f s)) s ∧ HasDerivAt (n ∘ f) 0 s ∧ HasDerivAt (d ∘ f) 1 s := by
    obtain ⟨df,dd,dn,const⟩:=sub (show (s,x)∈I ×ˢ U from ⟨inside hs,h.2⟩)
    have acc:=distance_normal_straight dd const
    refine ⟨df,acc ▸ (dn.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt s df,?_⟩
    exact ((dd.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt s df).congr_deriv
      ((invariant_differential d _ _).trans const.self_of_nhds)
  have freeze {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {a : ℝ → E}
      (da : ∀ s∈T,HasDerivAt a 0 s) (s : ℝ) (hs : s∈T) : a s=a 0 :=
    isOpen_ball.is_const_of_deriv_eq_zero (convex_ball _ _).isPreconnected
      (fun k hk=>(da _ hk).differentiableAt.differentiableWithinAt) (fun k hk=>(da _ hk).deriv) hs ht
  have same (s : ℝ) (hs : s∈T) : n (f s)=n x := by
    simpa only [Function.comp_apply,f,zero] using freeze (E:=V) (a:=n ∘ f) (fun k hk=>(jet k hk).2.1) s hs
  have pos:=freeze (E:=V) (a:=fun v=>f v-v • n x) (fun s hs=>by
    have j:=(jet s hs).1;rw [same s hs] at j
    simpa using j.sub ((hasDerivAt_id s).smul_const (n x))) t h.1
  have val:=freeze (E:=ℝ) (a:=fun v=>d (f v)-v) (fun s hs=>by
    simpa using (jet s hs).2.2.sub (hasDerivAt_id s)) t h.1
  have at0 : f 0=x:=zero x
  simp only [at0,zero_smul,sub_zero] at pos val
  have offset:=sub_eq_iff_eq_add.mp pos
  exact ⟨offset ▸ same t h.1,offset ▸ sub_eq_iff_eq_add.mp val⟩

/-- All sufficiently nearby physical levels are genuine signed normal
offsets of the marked invariant level. The displayed foot map fixes the
base particle and the unit normal is the same at the particle and its foot. -/
theorem physical_base_level_offsets {c : Chart} {u : V → ℝ} {m : V → V} {p : ℝ → ℝ} {z : V}
    (patch : repeatedDirectorPatch c u m p z) :
    ∃ R : ℝ → ℝ, R (u z)=0 ∧ ContDiffAt ℝ ∞ R (u z) ∧
      let d:=R ∘ u;let n:=invariantGradient d;let foot:=fun x=>x-d x • n x
      foot z=z ∧ ContinuousAt foot z ∧ (∀ᶠ x in 𝓝 z,n x=(Real.sqrt (dot (invariantGradient u x) (invariantGradient u x)))⁻¹ • invariantGradient u x) ∧ ∀ᶠ x in 𝓝 z,u (foot x)=u z ∧ n (foot x)=n x ∧
        dot (n x) (n x)=1 ∧ x=foot x+d x • n (foot x) := by
  obtain ⟨R,base,sR,⟨I,mi,mono⟩,data⟩:=physical_repeated_distance patch
  let d:=R ∘ u;let n:=invariantGradient d;let foot:=fun x=>x-d x • n x
  have sd : ContDiffAt ℝ ∞ d z:=sR.comp z patch.2.1
  have sn : ContDiffAt ℝ ∞ n z:=contDiffAt_pi.mpr fun i=>pd_smooth sd i
  have bz : d z=0:=base
  have cf : ContinuousAt foot z:=continuousAt_id.sub (sd.continuousAt.smul sn.continuousAt)
  have fz : foot z=z:=by simp [foot,bz]
  have go : Tendsto (fun y=>(-d y,y)) (𝓝 z) (𝓝 ((0:ℝ),z)) := by
    simpa only [bz,neg_zero] using (sd.continuousAt.neg.prodMk continuousAt_id).tendsto
  have along:=go.eventually (distance_normal_lines sd (data.mono fun _ h=>h.2.1))
  have lim : Tendsto foot (𝓝 z) (𝓝 z):=by simpa only [fz] using cf.tendsto
  refine ⟨R,base,sR,fz,cf,data.mono (fun _ h=>h.1),?_⟩
  filter_upwards [along,data,lim.eventually (patch.2.1.continuousAt.tendsto.eventually mi)] with x h data hx
  have back : x+(-d x) • n x=foot x:=by simp [foot,sub_eq_add_neg]
  have same : n (foot x)=n x:=back ▸ h.1
  have eq : d (foot x)=0:=by rw [←back];exact h.2.trans (add_neg_cancel _)
  exact ⟨mono.injOn hx (mem_of_mem_nhds mi) (eq.trans base.symm),same,data.2.1,by change x=foot x+d x • n (foot x);rw [same];simp [foot]⟩
end
end Ericksen.Variable
