import Ericksen.RegularLevelRigidity
import Ericksen.SimpleNormalSpacing
namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame Ericksen.Repeated
open scoped ContDiff
noncomputable section

/-- Local constancy on each horizontal rectangle gives one section that
represents every nearby level, even when the initial radii vary by point. -/
theorem horizontal_reading_section {F : V → ℝ} {b : V}
    (germ : ∀ᶠ y in 𝓝 b,∃ r : ℝ,0<r ∧ ∀ v∈Metric.ball (y 0) r,∀ w∈Metric.ball (y 1) r,
      F ![v,w,y 2]=F y) : ∀ᶠ y in 𝓝 b,F y=F ![b 0,b 1,y 2] := by
  obtain ⟨r,pr,sub⟩:=Metric.mem_nhds_iff.mp germ
  filter_upwards [Metric.ball_mem_nhds b pr] with y hy
  have coords := (dist_pi_lt_iff pr).mp hy
  let U:=Metric.ball (b 0) r;let T:=Metric.ball (b 1) r
  let f:=fun s t : ℝ=>F ![s,t,y 2]
  have flat (s : ℝ) (hs : s∈U) (t : ℝ) (ht : t∈T) :
      HasDerivAt (fun v=>f v t) 0 s ∧ HasDerivAt (f s) 0 t := by
    have mem : (![s,t,y 2] : V)∈Metric.ball b r := by
      apply (dist_pi_lt_iff pr).mpr;intro i;fin_cases i
      exact hs
      exact ht
      exact coords 2
    obtain ⟨a,pa,constant⟩:=sub mem
    constructor
    · apply (hasDerivAt_const s (f s t)).congr_of_eventuallyEq
      filter_upwards [Metric.ball_mem_nhds s pa] with v hv;exact constant v hv t (Metric.mem_ball_self pa)
    · apply (hasDerivAt_const t (f s t)).congr_of_eventuallyEq
      filter_upwards [Metric.ball_mem_nhds t pa] with v hv;exact constant s (Metric.mem_ball_self pa) v hv
  have bs : b 0∈U:=Metric.mem_ball_self pr
  have bt : b 1∈T:=Metric.mem_ball_self pr
  have py : y=![y 0,y 1,y 2] := by ext i;fin_cases i <;> rfl
  calc
    F y=f (y 0) (y 1) := congrArg F py
    _=f (b 0) (y 1) := Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball _ _).isPreconnected
      (fun v hv=>(flat v hv _ (coords 1)).1.differentiableAt.differentiableWithinAt)
      (fun v hv=>(flat v hv _ (coords 1)).1.deriv) (coords 0) bs
    _=f (b 0) (b 1) := Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball _ _).isPreconnected
      (fun v hv=>(flat _ bs v hv).2.differentiableAt.differentiableWithinAt)
      (fun v hv=>(flat _ bs v hv).2.deriv) (coords 1) bt

/-- On the actual current domain the regular repeated-normal gradient speed
is one smooth positive function of the invariant. The equality holds on an
ambient neighborhood, uniformly across its nearby levels. -/
theorem physical_level_speed_profile {c : Chart} {u : V → ℝ} {m : V → V} {p : ℝ → ℝ} {z : V}
    (patch : repeatedDirectorPatch c u m p z) :
    ∃ g : ℝ → ℝ,ContDiffAt ℝ ∞ g (u z) ∧ 0<g (u z) ∧
      ∀ᶠ x in 𝓝 z,Real.sqrt (dot (invariantGradient u x) (invariantGradient u x))=g (u x) := by
  obtain ⟨X,hb,mark,_,si,sg,_,_,rigid⟩:=physical_regular_leaf_rigidity patch
  let G:=fun y : V=>Real.sqrt (dot (invariantGradient u (X y)) (invariantGradient u (X y)))
  let sec:=fun t : ℝ=>(![0,0,t] : V)
  have smooth : ContDiff ℝ ∞ sec := by
    apply contDiff_pi.mpr;intro i;fin_cases i;exact contDiff_const;exact contDiff_const;exact contDiff_id
  have fact:=horizontal_reading_section (F:=G) (rigid.mono fun y h=>by
    obtain ⟨r,pr,hr⟩:=h.2.2.2.2.2;exact ⟨r,pr,fun a ha b hb=>(hr a ha b hb).1⟩)
  have ht : z∈X.target:=mark ▸ X.map_source hb
  have back : X.symm z=sec (u z) := by simpa only [mark] using X.left_inv hb
  have lim : Tendsto X.symm (𝓝 z) (𝓝 (sec (u z))) := back ▸ si.continuousAt.tendsto
  refine ⟨G ∘ sec,ContDiffAt.comp (g:=G) (f:=sec) (u z) sg smooth.contDiffAt,rigid.self_of_nhds.2.2.1,?_⟩
  filter_upwards [lim.eventually fact,lim.eventually rigid,X.open_target.mem_nhds ht] with x eq data hx
  have value : u x=(X.symm x) 2 := by simpa only [X.right_inv hx] using data.1
  change Real.sqrt _=G (sec (u x))
  rw [value];simpa only [G,X.right_inv hx] using eq

/-- The physical twist of the current director is one scalar profile of the
invariant on the same type of ambient neighborhood as in B.14. -/
theorem physical_level_twist_profile {c : Chart} {u : V → ℝ} {m : V → V} {p : ℝ → ℝ} {z : V}
    (patch : repeatedDirectorPatch c u m p z) :
    ∃ a : ℝ → ℝ,∀ᶠ x in 𝓝 z,dot (m x) (directorCurl m x)=a (u x) := by
  obtain ⟨X,hb,mark,_,si,_,_,_,rigid⟩:=physical_regular_leaf_rigidity patch
  let H:=pd 1 (fun t=>dot (pd 0 (X : V → V) t) (pd 2 (X : V → V) t))
  have fact:=horizontal_reading_section (F:=H) (rigid.mono fun y h=>by
    obtain ⟨r,pr,hr⟩:=h.2.2.2.2.2;exact ⟨r,pr,fun a ha b hb=>(hr a ha b hb).2.1⟩)
  have back : X.symm z=![0,0,u z] := by simpa only [mark] using X.left_inv hb
  have lim : Tendsto X.symm (𝓝 z) (𝓝 (![0,0,u z] : V)) := back ▸ si.continuousAt.tendsto
  refine ⟨fun t=>H ![0,0,t],?_⟩
  filter_upwards [lim.eventually fact,lim.eventually rigid,X.open_target.mem_nhds (mark ▸ X.map_source hb)] with x eq data hx
  have value : u x=(X.symm x) 2 := by simpa only [X.right_inv hx] using data.1
  have twist : H (X.symm x)=dot (m x) (directorCurl m x) := by simpa only [X.right_inv hx] using data.2.1
  rw [←twist,value];exact eq

end
end Ericksen.Variable
