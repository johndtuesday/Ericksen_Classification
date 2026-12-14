import Ericksen.SeededRotationResonance

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Metric Local Phase Frame Cartesian Compatibility
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Endpoints joined by a single finite segment of the original autonomous
equation in the physical set. The endpoint time can have either sign. -/
def ClockSegment (A : Set E) (F : E → E) (x y : E) : Prop :=
  ∃ (t : ℝ) (f : ℝ → E),f 0=x ∧ f t=y ∧
    ∀ s∈uIcc 0 t,f s∈A ∧ HasDerivAt f (F (f s)) s

/-- Local physical existence supplies the length-zero segment. -/
theorem clock_segment_self {A : Set E} {F : E → E} {x : E}
    (germ : ∃ f : ℝ → E,f 0=x ∧ ∀ᶠ s in 𝓝 0,f s∈A ∧ HasDerivAt f (F (f s)) s) :
    ClockSegment A F x x := by
  obtain ⟨f,h,near⟩ := germ
  exact ⟨0,f,h,h,fun s hs => (by simpa using hs : s=(0:ℝ)) ▸ near.self_of_nhds⟩
variable [CompleteSpace E]
/-- A cutoff complete flow actually solves the original equation at all
times if a compactly controlled set contains every finite physical endpoint
from this start. Local physical solutions and closedness prevent loss of
realizability at a finite stopping time. -/
theorem continue_finite_clock {A K : Set E} {F : E → E} (W : CompactFieldCutoff K F)
    (closed : IsClosed A) (cont : Continuous F) (x : E) (hx : x∈A)
    (germ : ∀ y∈A,∀ t : ℝ,∃ a : ℝ → E,a t=y ∧ ∀ᶠ s in 𝓝 t,a s∈A ∧ HasDerivAt a (F (a s)) s)
    (trap : ∀ y,ClockSegment A F x y → y∈K) :
    ∀ t : ℝ, let y := cutoffFlow W (t,x)
      ClockSegment A F x y ∧ y∈A ∧ y∈K ∧ HasDerivAt (fun s => cutoffFlow W (s,x)) (F y) t := by
  let f := fun t : ℝ => cutoffFlow W (t,x)
  have vf (t : ℝ) : HasDerivAt f (W.field (f t)) t := cutoff_flow_time_derivative W t x
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun t => (vf t).continuousAt
  let B := {t | f t∈A ∧ W.field (f t)=F (f t)}
  have cb : IsClosed B := (closed.preimage cf).inter (isClosed_eq (W.smooth.continuous.comp cf) (cont.comp cf))
  have start : f 0=x := cutoff_flow_zero W x
  have at0 : 0∈B := ⟨start ▸ hx,start ▸ (W.agrees x (trap x (clock_segment_self (germ x hx 0)))).self_of_nhds⟩
  let T := connectedComponentIn B 0
  have zero : 0∈T := mem_connectedComponentIn at0
  have sub : T⊆B := connectedComponentIn_subset B 0
  have pc : IsPreconnected T := isPreconnected_connectedComponentIn
  have seg (t : ℝ) (ht : t∈T) : ClockSegment A F x (f t) := by
    refine ⟨t,f,start,rfl,fun s hs => ?_⟩
    obtain ⟨phys,same⟩ := sub (pc.ordConnected.uIcc_subset zero ht hs)
    exact ⟨phys,same ▸ vf s⟩
  have closedT : IsClosed T := isClosed_of_closure_subset
    (pc.closure.subset_connectedComponentIn (subset_closure zero) (closure_minimal sub cb))
  have openT : IsOpen T := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    obtain ⟨phys,_⟩ := sub ht
    have agree := W.agrees (f t) (trap _ (seg t ht))
    obtain ⟨a,base,near⟩ := germ (f t) phys t
    have ca := near.self_of_nhds.2.continuousAt
    have onA : ∀ᶠ s in 𝓝 t,W.field (a s)=F (a s) := ca.eventually (base ▸ agree)
    obtain ⟨L,U,hood,lip⟩ := ((W.smooth.of_le (by simp) : ContDiff ℝ 1 W.field).contDiffAt (x:=f t)).exists_lipschitzOnWith
    have eq := ODE_solution_unique_of_eventually (v:=fun _ => W.field) (s:=fun _ => U) (Eventually.of_forall fun _ => lip)
      ((Eventually.of_forall vf).and ((vf t).continuousAt.eventually hood))
      (((near.and onA).mono fun s h => (show HasDerivAt a (W.field (a s)) s by rw [h.2]; exact h.1.2)).and (ca.eventually (base ▸ hood))) base.symm
    change connectedComponentIn B 0∈𝓝 t
    rw [connectedComponentIn_eq ht]
    apply connectedComponentIn_mem_nhds
    filter_upwards [eq,near,onA] with s same aphys afield
    exact ⟨same ▸ aphys.1,same ▸ afield⟩
  have all := (show IsClopen T from ⟨closedT,openT⟩).eq_univ ⟨0,zero⟩
  intro t
  have ht : t∈T := all ▸ mem_univ t
  have st := seg t ht
  obtain ⟨phys,same⟩ := sub ht
  exact ⟨st,phys,trap _ st,same ▸ vf t⟩

end
end Ericksen.Plane.CylinderModes
