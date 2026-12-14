import Ericksen.MeridianClosureClocks

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Frame Cartesian Compatibility
variable {d : V} {G : ℝ} {z : ℝ → ℝ → AugmentedIndex → ℝ}

/-- Rebase at any member of the closed normalized orbit with that member at
label zero, radius one. The radial clock is logarithmic. -/
def rebasedClosureMeridian (C : MeridianClosureClocks d G z) (x : AugmentedIndex → ℝ)
    (i r : ℝ) := cutoffFlow C.R (Real.log r,cutoffFlow C.Z (i,x))

/-- One positive physical seed makes every point in the closed measured orbit
an actual state at the same spectrum, squared spins, and pressure slopes. -/
theorem closed_meridian_actual (pos : ∀ i,0<d i) (inj : Function.Injective d) {H k l j r₀ : ℝ}
    (pr : 0<r₀) (seed : z j r₀∈actualLocus d G H k l)
    (rad : ∀ r : ℝ,0<r → ∀ i,HasDerivAt (z i) (r⁻¹ • stateField d G 0 (z i r)) r)
    (ax : ∀ r : ℝ,0<r → ∀ i,HasDerivAt (fun t => z t r) (r⁻¹ • stateField d G 1 (z i r)) i) :
    meridianStateClosure z ⊆ actualLocus d G H k l := by
  have all := inward_seed_realization pos inj pr seed rad ax
  exact closure_minimal (fun _ ⟨i,r,p,eq⟩ => eq ▸ all r p i) (actual_locus_closed pos inj G H k l)

/-- Every closure point gives an entire rebased solution of both original ODEs
through its own state, and every positive-radius value stays in the same closure. -/
theorem rebased_meridian_equations (C : MeridianClosureClocks d G z) {x} (hx : x∈meridianStateClosure z) :
    let w := rebasedClosureMeridian C x
    w 0 1=x ∧ (∀ r : ℝ,0<r → ∀ i,w i r∈meridianStateClosure z) ∧
    (∀ r : ℝ,0<r → ∀ i,HasDerivAt (w i) (r⁻¹ • stateField d G 0 (w i r)) r) ∧
    (∀ r : ℝ,0<r → ∀ i,HasDerivAt (fun s => w s r) (r⁻¹ • stateField d G 1 (w i r)) i) := by
  intro w
  have stay (i r : ℝ) : w i r∈meridianStateClosure z :=
    (closure_clock_invariance C _).1 ((closure_clock_invariance C _).2 hx)
  refine ⟨by simp [w,rebasedClosureMeridian,cutoff_flow_zero],fun r _ i => stay i r,?_,?_⟩
  · intro r p i
    have h := (cutoff_flow_time_derivative C.R (Real.log r) (cutoffFlow C.Z (i,x))).scomp r (Real.hasDerivAt_log p.ne')
    change HasDerivAt (w i) (r⁻¹ • C.R.field (w i r)) r at h
    rwa [(C.R.agrees _ (stay i r)).self_of_nhds] at h
  · intro r p i
    have eq (s : ℝ) : w s r=cutoffFlow C.Z (r⁻¹*s,cutoffFlow C.R (Real.log r,x)) := by
      simpa only [Real.exp_log p,div_eq_inv_mul] using closure_clock_conjugation C s (Real.log r) hx
    have h := (cutoff_flow_time_derivative C.Z (r⁻¹*i) (cutoffFlow C.R (Real.log r,x))).scomp i
      ((hasDerivAt_id i).const_mul r⁻¹)
    simp only [id_eq,mul_one,Function.comp_def,←eq] at h
    rwa [(C.Z.agrees _ (stay i r)).self_of_nhds] at h

/-- A rebased radial orbit converging in either log-time direction to a mixed
axial-stationary mark must already start there. This applies to limits on an exit sphere. -/
theorem closure_clock_end_rigidity (pos : ∀ i,0<d i) (inj : Function.Injective d) {H k l a b h δ : ℝ}
    (slope : k≠0 ∨ l≠0) {o} (block : cylindricalMatrix d G o=mixedStrainBlock a b h δ)
    (mix : h≠0) (zf : stateField d G 1 o=0) (C : MeridianClosureClocks d G z)
    (actual : meridianStateClosure z ⊆ actualLocus d G H k l) {x} (hx : x∈meridianStateClosure z)
    (lim : Tendsto (fun t => cutoffFlow C.R (t,x)) atBot (𝓝 o) ∨ Tendsto (fun t => cutoffFlow C.R (t,x)) atTop (𝓝 o)) :
    x=o := by
  obtain ⟨mark,_,rad,ax⟩ := rebased_meridian_equations C hx
  have ray : (rebasedClosureMeridian C x 0)=(fun t => cutoffFlow C.R (t,x)) ∘ Real.log := by
    funext r; simp [rebasedClosureMeridian,cutoff_flow_zero]
  have either := either_end_half_plane_rigidity pos inj slope block mix zf (j:=0) one_pos
    (rebasedClosureMeridian C x) (mark.symm ▸ actual hx)
    (by rw [ray]; exact lim.imp (fun h => h.comp Real.tendsto_log_nhdsGT_zero) (fun h => h.comp Real.tendsto_log_atTop))
    rad ax
  exact mark.symm.trans (either 1 one_pos 0).1

end
end Ericksen.Plane.CylinderModes
