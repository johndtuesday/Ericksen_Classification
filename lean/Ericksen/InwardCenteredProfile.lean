import Ericksen.InwardCenteredState

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Frame Cartesian Compatibility

/-- At unit radius the axial derivative of a centered profile is the physical
axial field. The radial field is minus the axial offset times this derivative. -/
theorem inward_profile_field_relation {d : V} {G c : ℝ} {z : ℝ → ℝ → AugmentedIndex → ℝ}
    (rad : ∀ r : ℝ,0<r → ∀ i,HasDerivAt (z i) (r⁻¹ • stateField d G 0 (z i r)) r)
    (ax : ∀ r : ℝ,0<r → ∀ i,HasDerivAt (fun t => z t r) (r⁻¹ • stateField d G 1 (z i r)) i)
    (profile : ∀ i r : ℝ,0<r → z i r=z (c+(i-c)/r) 1) (i : ℝ) :
    HasDerivAt (fun t => z t 1) (stateField d G 1 (z i 1)) i ∧
      stateField d G 0 (z i 1)=(-(i-c)) • stateField d G 1 (z i 1) := by
  have axis (q : ℝ) : HasDerivAt (fun t => z t 1) (stateField d G 1 (z q 1)) q := by simpa using ax 1 one_pos q
  let q := fun r : ℝ => c+(i-c)/r
  have base : q 1=i := by simp [q]
  have dq : HasDerivAt q (-(i-c)) 1 := by
    simpa [q] using (((hasDerivAt_const (1:ℝ) (i-c)).div (hasDerivAt_id 1) one_ne_zero).const_add c)
  have chain := (axis (q 1)).scomp 1 dq
  rw [base] at chain
  have agree : z i =ᶠ[𝓝 1] (fun r => z (q r) 1) := by
    filter_upwards [isOpen_Ioi.mem_nhds (show (1:ℝ)∈Ioi 0 from (one_pos : (0:ℝ)<1))] with r hr; exact profile i r hr
  exact ⟨axis i,(show HasDerivAt (z i) (stateField d G 0 (z i 1)) 1 by simpa using rad 1 one_pos i).unique
    (chain.congr_of_eventuallyEq agree)⟩

/-- A zero of the derivative of the unit-radius axial profile at any label forces the full
meridian to be stationary at its inward limit. Only one actual seed is needed. -/
theorem inward_profile_critical_stationary {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l : ℝ} {o} (slope : k≠0 ∨ l≠0) {j r₀ : ℝ} {z : ℝ → ℝ → AugmentedIndex → ℝ}
    (pr : 0<r₀) (seed : z j r₀∈actualLocus d G H k l) (lim : Tendsto (z j) (𝓝[>] 0) (𝓝 o))
    (rad : ∀ r : ℝ,0<r → ∀ i,HasDerivAt (z i) (r⁻¹ • stateField d G 0 (z i r)) r)
    (ax : ∀ r : ℝ,0<r → ∀ i,HasDerivAt (fun t => z t r) (r⁻¹ • stateField d G 1 (z i r)) i)
    {q : ℝ} (crit : deriv (fun t => z t 1) q=0) :
    ∀ r : ℝ,0<r → ∀ i,z i r=o := by
  have all := inward_seed_realization pos inj pr seed rad ax
  have zero : stateField d G 1 (z q 1)=0 := by simpa using (ax 1 one_pos q).deriv.symm.trans crit
  have flat := inward_attained_mark pos inj slope one_pos (all 1 one_pos q) (z:=z) (j:=q) rfl zero rad ax
  have eq : z j =ᶠ[𝓝[>] (0:ℝ)] fun _ => z q 1 := by filter_upwards [self_mem_nhdsWithin] with r hr; exact flat r hr j
  have mark : z q 1=o := tendsto_nhds_unique (tendsto_const_nhds.congr' eq.symm) lim
  exact fun r hr i => (flat r hr i).trans mark

/-- In the nonstationary branch, every unit-radius profile derivative is
nonzero. The profile obeys the affine relation of the radial and axial fields
at every point, including radial stationarity at its dilation center. -/
theorem inward_centered_profile_obligation {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l a b h δ : ℝ} {o} (slope : k≠0 ∨ l≠0)
    (block : cylindricalMatrix d G o=mixedStrainBlock a b h δ) (mix : h≠0)
    (zf : stateField d G 1 o=0) {j r₀ : ℝ} (pr : 0<r₀) (z : ℝ → ℝ → AugmentedIndex → ℝ)
    (seed : z j r₀∈actualLocus d G H k l) (lim : Tendsto (z j) (𝓝[>] 0) (𝓝 o))
    (rad : ∀ r : ℝ,0<r → ∀ i,HasDerivAt (z i) (r⁻¹ • stateField d G 0 (z i r)) r)
    (ax : ∀ r : ℝ,0<r → ∀ i,HasDerivAt (fun t => z t r) (r⁻¹ • stateField d G 1 (z i r)) i) :
    (∀ r : ℝ,0<r → ∀ i,z i r=o) ∨ ∃ c : ℝ,c≠j ∧
      (∀ i r : ℝ,0<r → z i r=z (c+(i-c)/r) 1) ∧
      ∀ i : ℝ,deriv (fun t => z t 1) i≠0 ∧
        stateField d G 0 (z i 1)=(-(i-c)) • stateField d G 1 (z i 1) := by
  by_cases already : ∀ r : ℝ,0<r → ∀ i,z i r=o
  · exact Or.inl already
  have all := inward_seed_realization pos inj pr seed rad ax
  have mem := (actual_locus_closed pos inj G H k l).mem_of_tendsto lim
    (show ∀ᶠ r in 𝓝[>] (0:ℝ),z j r∈actualLocus d G H k l by filter_upwards [self_mem_nhdsWithin] with r hr; exact all r hr j)
  have diag (i : Fin 3) : 0<mixedStrainBlock a b h δ i i := block ▸ physical_strain_diagonal_pos pos inj mem i
  have nb : b≠0 := (diag 1).ne'
  let p := h/b
  have hp : b*p=h := by dsimp [p]; field_simp
  have form : cylindricalMatrix d G o=mixedStrainBlock ((a-b*p^2)+b*p^2) b (b*p) δ := by simpa [hp] using block
  obtain ⟨c,cj,_,profile,_⟩ := (inward_stationary_or_centered pos inj slope form (hp ▸ mix) zf pr z seed lim rad ax).resolve_left already
  exact Or.inr ⟨c,cj,profile,fun i => ⟨fun crit => already (inward_profile_critical_stationary pos inj slope pr seed lim rad ax crit),
    (inward_profile_field_relation rad ax profile i).2⟩⟩

end
end Ericksen.Plane.CylinderModes
