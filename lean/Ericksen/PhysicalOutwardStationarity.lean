import Ericksen.AxialActualContinuation

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Filter Set Topology Local Frame Cartesian Compatibility

/-- The outward branch has one axial value across every label on a common tail; both former limit inputs are derived. -/
theorem exterior_label_independence {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l a b h c : ℝ} {o} (mem : o∈actualLocus d G H k l)
    (slope : k≠0 ∨ l≠0)
    (block : cylindricalMatrix d G o=mixedStrainBlock a b h c) (mix : h≠0)
    (zf : stateField d G 1 o=0)
    {K : Set ℝ} (cv : Convex ℝ K) {k₀ : ℝ} (band : K∈𝓝 k₀) {D M : ℝ} (width : ∀ j∈K,‖j-k₀‖≤D) (hn : 0≤M)
    (z : ℝ → ℝ → AugmentedIndex → ℝ) (ray : Tendsto (z k₀) atTop (𝓝 o))
    (bd : ∀ᶠ r in atTop,∀ j∈K,DifferentiableAt ℝ (fun y => z y r) j ∧ ‖deriv (fun y => z y r) j‖≤M*r⁻¹)
    (hm : ∀ᶠ r in atTop,z k₀ r∈actualLocus d G H k l)
    (rad : ∀ᶠ r in atTop,∀ j∈K,HasDerivAt (z j) (r⁻¹ • stateField d G 0 (z j r)) r)
    (labels : ∀ᶠ r in atTop,∀ j,AnalyticAt ℝ (fun y => z y r) j)
    (axial : ∀ᶠ r in atTop,∀ j,HasDerivAt (fun y => z y r) (r⁻¹ • stateField d G 1 (z j r)) j)
    : ∀ᶠ r in atTop,∀ j,z j r=z k₀ r := by
  obtain ⟨C⟩ := ideal_tangent_chart_exists _ mem
  have rf := actual_axial_zero_radial pos inj mem slope zf
  have onBand : ∀ᶠ r in atTop,∀ j∈K,z j r∈actualLocus d G H k l := by
    filter_upwards [hm,axial] with r base law j _
    exact actual_entire_axial_orbit pos inj (z:=fun i => z i r) (j:=k₀) base law j
  apply physical_outward_reduction pos inj mem block mix rf zf C cv band width hn z ray bd onBand rad labels axial
  · exact Eventually.of_forall fun x hx _ => actual_moving_limit pos inj hm axial hx
  · filter_upwards [self_mem_nhdsWithin] with x h hz
    exact actual_axial_zero_radial pos inj h slope hz

/-- A zero derivative throughout an eventual exterior interval, together
with its known limit at infinity, identifies the exact constant on a tail. -/
theorem exterior_constant_of_zero_derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {o : E} (lim : Tendsto f atTop (𝓝 o)) (zero : ∀ᶠ r in atTop,HasDerivAt f 0 r) :
    ∀ᶠ r in atTop,f r=o := by
  obtain ⟨a,ha⟩ := eventually_atTop.1 zero
  have base : a+1∈Ioi a := by change a<a+1; linarith
  have eq := isOpen_Ioi.eqOn_of_deriv_eq (f:=f) (g:=fun _ => f (a+1)) (convex_Ioi a).isPreconnected
    (fun r hr => (ha r hr.le).differentiableAt.differentiableWithinAt) (differentiableOn_const _)
    (fun r hr => (ha r hr.le).deriv.trans (deriv_const _ _).symm) base rfl
  have tail : ∀ᶠ r in atTop,f r=f (a+1) := (eventually_gt_atTop a).mono fun r hr => eq hr
  have value : f (a+1)=o := tendsto_nhds_unique (tendsto_const_nhds.congr' (tail.mono fun _ h => h.symm)) lim
  exact tail.mono fun r e => e.trans value

/-- On a label-independent exterior tail the radial ODE makes the actual
central ray stationary, so every label equals its limiting state exactly. -/
theorem exterior_state_of_label_independence {d G H k l} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (slope : k≠0 ∨ l≠0) {z : ℝ → ℝ → AugmentedIndex → ℝ} {o} {j : ℝ}
    (ray : Tendsto (z j) atTop (𝓝 o)) (mem : ∀ᶠ r in atTop,z j r∈actualLocus d G H k l)
    (rad : ∀ᶠ r in atTop,HasDerivAt (z j) (r⁻¹ • stateField d G 0 (z j r)) r)
    (ax : ∀ᶠ r in atTop,HasDerivAt (fun t => z t r) (r⁻¹ • stateField d G 1 (z j r)) j)
    (same : ∀ᶠ r in atTop,∀ t,z t r=z j r) : ∀ᶠ r in atTop,∀ t,z t r=o := by
  have zero : ∀ᶠ r in atTop,HasDerivAt (z j) 0 r := by
    filter_upwards [mem,rad,ax,same,eventually_gt_atTop (0:ℝ)] with r hr dr dz eq pr
    have e : (fun t => z t r)=fun _ => z j r := funext eq
    have df := dz.deriv
    rw [e,deriv_const] at df
    have hz : stateField d G 1 (z j r)=0 :=
      (smul_eq_zero.mp df.symm).resolve_left (inv_ne_zero pr.ne')
    simpa only [actual_axial_zero_radial pos inj hr slope hz,smul_zero] using dr
  filter_upwards [same,exterior_constant_of_zero_derivative ray zero] with r eq h t
  exact (eq t).trans h

/-- In the nonzero-pressure mixed branch, all twenty physical state entries equal the central limiting mark on an exterior half-plane. -/
theorem physical_outward_stationarity {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l a b h c : ℝ} {o} (mem : o∈actualLocus d G H k l)
    (slope : k≠0 ∨ l≠0)
    (block : cylindricalMatrix d G o=mixedStrainBlock a b h c) (mix : h≠0)
    (zf : stateField d G 1 o=0)
    {K : Set ℝ} (cv : Convex ℝ K) {k₀ : ℝ} (band : K∈𝓝 k₀) {D M : ℝ} (width : ∀ j∈K,‖j-k₀‖≤D) (hn : 0≤M)
    (z : ℝ → ℝ → AugmentedIndex → ℝ) (ray : Tendsto (z k₀) atTop (𝓝 o))
    (bd : ∀ᶠ r in atTop,∀ j∈K,DifferentiableAt ℝ (fun y => z y r) j ∧ ‖deriv (fun y => z y r) j‖≤M*r⁻¹)
    (hm : ∀ᶠ r in atTop,z k₀ r∈actualLocus d G H k l)
    (rad : ∀ᶠ r in atTop,∀ j∈K,HasDerivAt (z j) (r⁻¹ • stateField d G 0 (z j r)) r)
    (labels : ∀ᶠ r in atTop,∀ j,AnalyticAt ℝ (fun y => z y r) j)
    (axial : ∀ᶠ r in atTop,∀ j,HasDerivAt (fun y => z y r) (r⁻¹ • stateField d G 1 (z j r)) j)
    : ∀ᶠ r in atTop,∀ j,z j r=o :=
  exterior_state_of_label_independence pos inj slope ray hm
    (rad.mono fun _ h => h k₀ (mem_of_mem_nhds band)) (axial.mono fun _ h => h k₀)
    (exterior_label_independence pos inj mem slope block mix zf cv band width hn z ray bd hm rad labels axial)

end
end Ericksen.Plane.CylinderModes
