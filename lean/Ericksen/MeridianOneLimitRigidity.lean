import Ericksen.TrappedPhysicalRay
import Ericksen.CompactRadialIsolation

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Metric Local Frame Cartesian Compatibility

set_option maxHeartbeats 1800000 in
/-- Within one compact meridian closure a mixed axial-stationary mark is
isolated. The stable-chart estimate, two-sided classification and first exits
supply isolation for arbitrary varying-label and varying-radius approaches. -/
theorem mixed_mark_isolated_in_meridian_closure {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l a b h δ : ℝ} {o} (slope : k≠0 ∨ l≠0)
    (block : cylindricalMatrix d G o=mixedStrainBlock a b h δ) (mix : h≠0) (zf : stateField d G 1 o=0)
    {z : ℝ → ℝ → AugmentedIndex → ℝ} (C : MeridianClosureClocks d G z) (compact : IsCompact (meridianStateClosure z))
    (actual : meridianStateClosure z ⊆ actualLocus d G H k l) (lim : o∈meridianStateClosure z) :
    o∉closure (meridianStateClosure z \ {o}) := by
  have mem := actual lim
  have rf := actual_axial_zero_radial pos inj mem slope zf
  obtain ⟨ρ,pr,trap⟩ := forward_trapped_physical_ray pos inj mem block mix rf zf
  have fixed (t : ℝ) : cutoffFlow C.R (t,o)=o := by
    have eq := (C.R.agrees _ lim).self_of_nhds.trans rf
    exact congrFun (complete_curves_agree C.R.field (C.R.smooth.of_le (by simp)) _ (fun _ => o)
      (fun s => cutoff_flow_time_derivative C.R s o) (fun s => by simpa [eq] using hasDerivAt_const s o)
      (cutoff_flow_zero C.R o)) t
  have ends := @closure_clock_end_rigidity d G z pos inj H k l a b h δ slope o block mix zf C actual
  apply compact_radial_isolation compact (cutoff_flow_continuous C.R) (cutoff_flow_zero C.R)
    (fun s t x => (cutoff_flow_add C.R s t x).symm) (fun t => (closure_clock_invariance C t).1) fixed pr _
    (fun x hx hlim => ends hx (Or.inl hlim))
  intro x hx confined
  obtain ⟨mark,stay,rad,_⟩ := rebased_meridian_equations C hx
  let w := rebasedClosureMeridian C x
  have central (r : ℝ) : w 0 r=cutoffFlow C.R (Real.log r,x) := by simp [w,rebasedClosureMeridian,cutoff_flow_zero]
  have tend := trap (w 0) (fun r hr => ⟨actual (stay r (by linarith) 0),by
    rw [central]; exact confined _ (Real.log_nonneg hr),rad r (by linarith) 0⟩)
  apply ends hx (Or.inr ?_)
  exact (tend.comp Real.tendsto_exp_atTop).congr (fun t => by simp [Function.comp_apply,central])

/-- A mixed axial-stationary state anywhere in the compact closure of a complete
measured meridian forces all twenty coordinates to equal that state everywhere,
with a regular physical cylinder at every mark. No fixed-ray limit is assumed. -/
theorem compact_meridian_one_limit_rigidity {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l a b h δ : ℝ} {o} (slope : k≠0 ∨ l≠0)
    (block : cylindricalMatrix d G o=mixedStrainBlock a b h δ) (mix : h≠0) (zf : stateField d G 1 o=0)
    {j r₀ : ℝ} (pr : 0<r₀) (z : ℝ → ℝ → AugmentedIndex → ℝ) (seed : z j r₀∈actualLocus d G H k l)
    (compact : IsCompact (meridianStateClosure z)) (lim : o∈meridianStateClosure z)
    (rad : ∀ r : ℝ,0<r → ∀ i,HasDerivAt (z i) (r⁻¹ • stateField d G 0 (z i r)) r)
    (ax : ∀ r : ℝ,0<r → ∀ i,HasDerivAt (fun t => z t r) (r⁻¹ • stateField d G 1 (z i r)) i) :
    ∀ r : ℝ,0<r → ∀ i,z i r=o ∧ cylinderWitnessMark d G H k l (z i r) := by
  have actual := closed_meridian_actual pos inj pr seed rad ax
  obtain ⟨C⟩ := meridian_closure_clocks compact rad ax
  have iso := mixed_mark_isolated_in_meridian_closure pos inj slope block mix zf C compact actual lim
  have hit : ∃ i r : ℝ,0<r ∧ z i r=o := by
    by_contra missed
    apply iso
    apply closure_mono _ lim
    rintro x ⟨i,r,p,rfl⟩
    exact ⟨subset_closure ⟨i,r,p,rfl⟩,fun eq => missed ⟨i,r,p,eq⟩⟩
  obtain ⟨i,r,p,hit⟩ := hit
  have flat := inward_attained_mark pos inj slope p (actual lim) hit zf rad ax
  have cyl := actual_axial_slots_cylinder pos inj (actual lim) slope (fun u => congrFun zf (.inl u))
  exact fun u hu v => ⟨flat u hu v,(flat u hu v).symm ▸ cyl⟩

end
end Ericksen.Plane.CylinderModes
