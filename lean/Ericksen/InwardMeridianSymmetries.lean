import Ericksen.PressureCylindricalDivergence
import Ericksen.MeasuredPressureReduction

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Frame Cartesian Compatibility

/-- The actual five pressure identities on the captured physical strip,
with no additional pressure-jet or squared-speed hypotheses. -/
theorem inward_actual_pressure_jets : InwardMeasuredPressureJets :=
  measured_pressure_from_divergence actual_meridian_speed_divergence

/-- One equality between two affine-related points of the positive-radius
meridian propagates to the whole half-plane. The affine action scales radius
and axial distances by the same positive factor. -/
theorem inward_affine_state_agreement {d : V} {G : ℝ} {z : ℝ → ℝ → AugmentedIndex → ℝ}
    (rad : ∀ r : ℝ,0<r → ∀ i,HasDerivAt (z i) (r⁻¹ • stateField d G 0 (z i r)) r)
    (ax : ∀ r : ℝ,0<r → ∀ i,HasDerivAt (fun t => z t r) (r⁻¹ • stateField d G 1 (z i r)) i)
    {r₀ j κ B : ℝ} (pr : 0<r₀) (pk : 0<κ) (seed : z (κ*j+B) (κ*r₀)=z j r₀) :
    ∀ i r : ℝ,0<r → z (κ*i+B) (κ*r)=z i r := by
  let clock := fun t : ℝ => Real.exp t
  have scaled (u : ℝ) (sc : ℝ) (ps : 0<sc) (t : ℝ) :
      HasDerivAt (fun s => z u (sc*clock s)) (stateField d G 0 (z u (sc*clock t))) t := by
    have p : 0<sc*clock t := mul_pos ps (Real.exp_pos _)
    simpa only [clock,Function.comp_def,smul_smul,mul_inv_cancel₀ p.ne',one_smul] using
      (rad _ p u).scomp t ((Real.hasDerivAt_exp t).const_mul sc)
  have central (r : ℝ) (hr : 0<r) : z (κ*j+B) (κ*r)=z j r := by
    have all := connected_ode_agreement (physical_field_contDiff d G 0) isOpen_univ isPreconnected_univ
      (f:=fun t => z (κ*j+B) (κ*clock t)) (g:=fun t => z j (1*clock t)) (mem_univ (Real.log r₀))
      (by simpa only [clock,Real.exp_log pr,one_mul] using seed)
      (fun t _ => scaled _ _ pk t) (fun t _ => scaled _ _ one_pos t)
    simpa only [clock,Real.exp_log hr,one_mul] using all (mem_univ (Real.log r))
  intro i r hr
  have dir (u) := (ax _ (mul_pos pk hr) (κ*u+B)).scomp u (((hasDerivAt_id u).const_mul κ).add_const B)
  have all := connected_ode_agreement (F:=fun x => r⁻¹ • stateField d G 1 x)
    (contDiff_const.smul (physical_field_contDiff d G 1)) isOpen_univ isPreconnected_univ
    (f:=fun u => z (κ*u+B) (κ*r)) (g:=fun u => z u r) (mem_univ j) (central r hr) (fun u _ => by
      have law := dir u
      change HasDerivAt (fun x => z (κ*x+B) (κ*r)) ((κ*1) • ((κ*r)⁻¹ • stateField d G 1 (z (κ*u+B) (κ*r)))) u at law
      rwa [mul_one,smul_smul,show κ*(κ*r)⁻¹=r⁻¹ by field_simp] at law) (fun u _ => ax r hr u)
  exact all (mem_univ i)

/-- A local reciprocal radial profile produces a single affine symmetry
on the entire positive half-plane for every sufficiently small axial offset. -/
theorem inward_reciprocal_state_action {d : V} {G : ℝ} {z : ℝ → ℝ → AugmentedIndex → ℝ}
    (rad : ∀ r : ℝ,0<r → ∀ i,HasDerivAt (z i) (r⁻¹ • stateField d G 0 (z i r)) r)
    (ax : ∀ r : ℝ,0<r → ∀ i,HasDerivAt (fun t => z t r) (r⁻¹ • stateField d G 1 (z i r)) i)
    {j γ : ℝ} {I : Set ℝ} (near : I∈𝓝 0) {f : ℝ → AugmentedIndex → ℝ}
    (shape : ∀ᶠ r in 𝓝[>] (0:ℝ),∀ w∈I,z (j+w) r=f (r/(1-γ*w))) :
    ∀ᶠ w in 𝓝 (0:ℝ),∀ i r : ℝ,0<r → z (j+w+(1-γ*w)*(i-j)) ((1-γ*w)*r)=z i r := by
  have good : ∀ᶠ w in 𝓝 (0:ℝ),0<1-γ*w := (isOpen_lt continuous_const (continuous_const.sub (continuous_const.mul continuous_id))).mem_nhds (by simp)
  filter_upwards [near,good] with w hw pos
  let κ := 1-γ*w
  let B := j+w-κ*j
  have scaled : Tendsto (fun r : ℝ => κ*r) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨(by simpa using ((continuous_const.mul continuous_id : Continuous (fun r : ℝ => κ*r)).continuousAt (x:=0)).tendsto.mono_left nhdsWithin_le_nhds),
      by filter_upwards [self_mem_nhdsWithin] with r hr; exact mul_pos pos hr⟩
  obtain ⟨r,pr,h₁,h₂⟩ := ((show ∀ᶠ r in 𝓝[>] (0:ℝ),0<r from self_mem_nhdsWithin).and (shape.and (scaled.eventually shape))).exists
  have left := h₂ w hw; have right := h₁ 0 (mem_of_mem_nhds near)
  have seed : z (κ*j+B) (κ*r)=z j r := by
    rw [show κ*j+B=j+w by dsimp [B]; ring,left,show κ*r/(1-γ*w)=r by change κ*r/κ=r; field_simp [pos.ne']]
    simpa using right.symm
  intro i u hu
  rw [show j+w+(1-γ*w)*(i-j)=κ*i+B by dsimp [κ,B]; ring]
  exact inward_affine_state_agreement rad ax pr pos seed i u hu

/-- Local invariance for every sufficiently small shift gives invariance
under all translations of the axial coordinate. -/
theorem inward_all_axial_shifts {z : ℝ → ℝ → AugmentedIndex → ℝ} {j : ℝ}
    (localAction : ∀ᶠ w in 𝓝 (0:ℝ),∀ i r : ℝ,0<r → z (j+w+(1-0*w)*(i-j)) ((1-0*w)*r)=z i r) :
    ∀ i r : ℝ,0<r → z i r=z j r := by
  intro i r hr
  have flat (q : ℝ) : (fun t => z t r) =ᶠ[𝓝 q] fun _ => z q r := by
    have ct : Tendsto (fun t : ℝ => t-q) (𝓝 q) (𝓝 0) := by simpa using ((continuous_id.sub continuous_const : Continuous (fun t : ℝ => t-q)).continuousAt (x:=q)).tendsto
    filter_upwards [ct.eventually localAction] with t h
    simpa only [zero_mul,sub_zero,one_mul,show j+(t-q)+(q-j)=t by ring] using h q r hr
  have derivative (q : ℝ) : HasDerivAt (fun t => z t r) 0 q := (hasDerivAt_const q _).congr_of_eventuallyEq (flat q)
  exact is_const_of_deriv_eq_zero (fun q => (derivative q).differentiableAt) (fun q => (derivative q).deriv) i j

/-- Nonzero reciprocal rate gives a single axial center, and invariance
extends to every positive dilation factor and every physical point. -/
theorem inward_all_centered_dilations {z : ℝ → ℝ → AugmentedIndex → ℝ} {j γ : ℝ} (ng : γ≠0)
    (localAction : ∀ᶠ w in 𝓝 (0:ℝ),∀ i r : ℝ,0<r → z (j+w+(1-γ*w)*(i-j)) ((1-γ*w)*r)=z i r) :
    let c := j+γ⁻¹
    ∀ κ : ℝ,0<κ → ∀ i r : ℝ,0<r → z (c+κ*(i-c)) (κ*r)=z i r := by
  intro c κ pk i r pr
  let f := fun u : ℝ => z (c+u*(i-c)) (u*r)
  have flat (q : ℝ) (pq : 0<q) : f =ᶠ[𝓝 q] fun _ => f q := by
    have ct : ContinuousAt (fun u : ℝ => (1-u/q)/γ) q := by fun_prop
    have tend : Tendsto (fun u : ℝ => (1-u/q)/γ) (𝓝 q) (𝓝 0) := by simpa only [div_self pq.ne',sub_self,zero_div] using ct.tendsto
    filter_upwards [tend.eventually localAction] with u law
    have e := law (c+q*(i-c)) (q*r) (mul_pos pq pr)
    have sc : 1-γ*((1-u/q)/γ)=u/q := by field_simp; ring
    rw [sc,show u/q*(q*r)=u*r by field_simp; ring] at e
    have arg : j+(1-u/q)/γ+u/q*(c+q*(i-c)-j)=c+u*(i-c) := by dsimp [c]; field_simp; ring
    rw [arg] at e; exact e
  have derivative (q : ℝ) (hq : 0<q) : HasDerivAt f 0 q := (hasDerivAt_const q _).congr_of_eventuallyEq (flat q hq)
  have eq := isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi (f:=f)
    (fun u hu => (derivative u hu).differentiableAt.differentiableWithinAt) (fun u hu => (derivative u hu).deriv)
    (show κ∈Ioi (0:ℝ) from pk) (one_pos : (0:ℝ)<1)
  simpa [f] using eq

end
end Ericksen.Plane.CylinderModes
