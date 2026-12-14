import Ericksen.CenteredMeridianRigidity

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Local Phase

/-- Integrate the Euler equation only at positive radius. Continuity
from the half-plane transfers the resulting homogeneity to its axis. -/
theorem meridian_euler_homogeneity (G : P → P) (ct : ContinuousOn G {p | 0≤p 0})
    (euler : ∀ p : P,0<p 0 → DifferentiableAt ℝ G p ∧ fderiv ℝ G p p=G p) :
    ∀ p : P,0≤p 0 → ∀ ρ : ℝ,0<ρ → G (ρ • p)=ρ • G p := by
  have interior (p : P) (hp : 0<p 0) (ρ : ℝ) (hr : 0<ρ) : G (ρ • p)=ρ • G p := by
    let f := fun t : ℝ => t⁻¹ • G (t • p)
    have flat (t : ℝ) (ht : t∈Ioi (0:ℝ)) : HasDerivAt f 0 t := by
      change 0<t at ht
      obtain ⟨df,h⟩ := euler (t • p) (mul_pos ht hp)
      have ray : HasDerivAt (fun s : ℝ => s • p) p t := by simpa using (hasDerivAt_id' t).smul_const p
      have a := df.hasFDerivAt.comp_hasDerivAt t ray
      have prod := (hasDerivAt_inv (ne_of_gt ht)).smul a
      rw [map_smul] at h
      convert prod using 1
      simp only [Function.comp_apply]
      rw [←h,smul_smul]
      ext i
      simp only [Pi.zero_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      field_simp [ne_of_gt ht]; ring
    have eq := isOpen_Ioi.is_const_of_fderiv_eq_zero (𝕜:=ℝ) isPreconnected_Ioi
      (fun t ht => (flat t ht).differentiableAt.differentiableWithinAt)
      (fun {t} ht => by rw [(flat t ht).hasFDerivAt.fderiv]; ext; simp)
      (x:=ρ) (y:=1) hr (show (1:ℝ)∈Ioi (0:ℝ) by exact (zero_lt_one : (0:ℝ)<1))
    change ρ⁻¹ • G (ρ • p)=(1:ℝ)⁻¹ • G ((1:ℝ) • p) at eq
    simpa [hr.ne'] using congrArg (ρ • ·) eq
  intro p hp ρ hr
  by_cases openP : 0<p 0
  · exact interior p openP ρ hr
  have zero : p 0=0 := le_antisymm (le_of_not_gt openP) hp
  let ray := fun t : ℝ => (![t,p 1]:P)
  have c : Continuous ray := by
    apply continuous_pi; intro i; fin_cases i
    exact continuous_id
    exact continuous_const
  have at0 : ray 0=p := by ext i; fin_cases i; exact zero.symm; rfl
  have in1 : MapsTo ray (Icc (0:ℝ) 1) {p : P | 0≤p 0} := fun _ h => h.1
  have in2 : MapsTo (fun t => ρ • ray t) (Icc (0:ℝ) 1) {p : P | 0≤p 0} := fun _ h => mul_nonneg hr.le h.1
  have h : EqOn (fun t => G (ρ • ray t)) (fun t => ρ • G (ray t)) (Ioo (0:ℝ) 1) := fun t h => interior _ h.1 _ hr
  have endpts := h.of_subset_closure (ct.comp (c.const_smul ρ).continuousOn in2) ((ct.comp c.continuousOn in1).const_smul ρ)
    Ioo_subset_Icc_self (by rw [closure_Ioo (by norm_num : (0:ℝ)≠1)])
  simpa only [at0] using (endpts (x:=0) (by constructor <;> norm_num))

/-- The physical unit-meridian readings and the interior Euler equation
force the global radial and axial scales. The axis needs only continuity,
center and axis preservation. -/
theorem euler_physical_meridian_scales {d : V} (G : P → P) (κ : ℝ) (hk : 0<κ)
    (ct : ContinuousOn G {p | 0≤p 0}) (inj : InjOn G {p | 0≤p 0}) (center : G 0=0)
    (half : MapsTo G {p | 0≤p 0} {p | 0≤p 0})
    (axis : ∀ z : ℝ,G ![0,z] 0=0)
    (euler : ∀ p : P,0<p 0 → DifferentiableAt ℝ G p ∧ fderiv ℝ G p p=G p)
    (marks : ∀ u ∈ Ioo (-1:ℝ) 1,Nonempty (PhysicalAngularMark d (meridianNormProfile G) (meridianLatitude G) κ u)) :
    ∃ α : ℝ,0<α ∧ ∀ p : P,0≤p 0 → G p=![Real.sqrt α*p 0,p 1/(κ*α)] :=
  centered_homogeneous_meridian_scales G κ hk ct inj center half axis (meridian_euler_homogeneity G ct euler) marks

end
end Ericksen.Plane
