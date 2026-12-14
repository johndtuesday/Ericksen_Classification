import Ericksen.SimpleSpectralTangents
import Ericksen.PhysicalCylinderMotions
namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame
open scoped ContDiff
noncomputable section

/-- On coaxial levels, the axial component and angular momentum of a smooth tangent
principal director are each smooth functions of the invariant. -/
theorem simple_cylindrical_director_profile {u : V → ℝ} {d : Fin 3 → ℝ → ℝ}
    {P : Fin 3 → V → Mat} {p q : ℝ → ℝ} {z Z C : V} {ρ : ℝ → ℝ}
    (patch : simpleNormalSpectralBalance u d P p q z)
    (simple : ∀ᶠ x in 𝓝 z, Function.Injective (fun i => d i (u x)))
    (i : Fin 3) {m : V → V} (sm : ContDiffAt ℝ ∞ m z)
    (line : ∀ᶠ x in 𝓝 z, P i x = axialTensor 0 1 (m x) ∧ dot (m x) (m x) = 1 ∧
      dot (m x) (increasingLevelNormal u x) = 0) (zz : dot Z Z = 1)
    (cyl : ∀ᶠ x in 𝓝 z, ρ (u x) ≠ 0 ∧ dot Z (increasingLevelNormal u x) = 0 ∧
      ∃ t : ℝ, x = C + t • Z + ρ (u x) • increasingLevelNormal u x) :
    ∃ a b : ℝ → ℝ, ContDiffAt ℝ ∞ a (u z) ∧ ContDiffAt ℝ ∞ b (u z) ∧
      ∀ᶠ x in 𝓝 z, m x = a (u x) • Z + (b (u x) / (ρ (u x))^2) • cylinderTurn Z C x := by
  let n := increasingLevelNormal u
  let W := cylinderTurn Z C
  let A := fun x => dot (m x) Z
  let B := fun x => dot (m x) (W x)
  have sw : ContDiff ℝ ∞ W := (crossProduct Z).toContinuousLinearMap.contDiff.comp (contDiff_id.sub contDiff_const)
  have Wjet := cylinderTurn_jet Z C
  obtain ⟨_, _, norm⟩ := regular_gradient_normalization patch.1 patch.2.1
  have parallel := simple_tangent_principal_parallel patch simple i sm line
  have readings : ∀ᶠ x in 𝓝 z,
      (∀ v : V, fderiv ℝ u x v = 0 → fderiv ℝ A x v = 0) ∧
      (∀ v : V, fderiv ℝ u x v = 0 → fderiv ℝ B x v = 0) := by
    filter_upwards [parallel, cyl, line, norm, (sm.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by decide)).eventually (by decide)]
      with x par cy measured nx dx
    obtain ⟨nr, zn, t, pos⟩ := cy
    obtain ⟨_, mu, mn⟩ := measured
    have dm := dx.differentiableAt (by decide)
    obtain ⟨wn, _⟩ := cylindrical_generator_reading zz nx.2.2 zn mn nr pos
    have tan (v : V) (h : fderiv ℝ u x v = 0) : dot v (n x) = 0 := by
      rw [invariant_differential, nx.2.1] at h
      exact (dotProduct_comm ..).trans ((mul_eq_zero.mp ((smul_dotProduct ..).symm.trans h)).resolve_left nx.1.ne')
    constructor <;> intro v h
    · obtain ⟨s,rate⟩:=par.2 v (tan v h)
      have jet:=Ericksen.Tilt.dot_derivative (fun _=>v) m (fun _=>Z) dm (differentiableAt_const Z)
      change fderiv ℝ A x v=dot (fderiv ℝ m x v) Z+dot (m x) (fderiv ℝ (fun _:V=>Z) x v) at jet
      rw [jet,rate,fderiv_const];change dotProduct (_ • _) _+dotProduct _ 0=_
      rw [smul_dotProduct,dotProduct_zero,add_zero];change _*dot _ _=_;rw [show dot (n x) Z=0 from (dotProduct_comm ..).trans zn,mul_zero]
    · obtain ⟨s,rate⟩:=par.2 v (tan v h)
      have jet:=Ericksen.Tilt.dot_derivative (fun _=>v) m W dm (Wjet x).differentiableAt
      change fderiv ℝ B x v=dot (fderiv ℝ m x v) (W x)+dot (m x) (fderiv ℝ W x v) at jet
      rw [jet,rate,(Wjet x).fderiv];change dotProduct (_ • _) _+dot (m x) (crossProduct Z v)=0
      rw [smul_dotProduct,director_tangent_triple mu nx.2.2 mn zn (tan v h),add_zero]
      change _*dot (n x) (W x)=0;rw [show dot (n x) (W x)=0 from (dotProduct_comm ..).trans wn,mul_zero]
  obtain ⟨a, sa, av⟩ := regular_scalar_factor patch.1 patch.2.1
    ((lower.contDiff.contDiffAt.comp z sm).clm_apply (contDiffAt_const (c := Z))) (readings.mono fun _ h => h.1)
  obtain ⟨b, sb, bv⟩ := regular_scalar_factor patch.1 patch.2.1
    ((lower.contDiff.contDiffAt.comp z sm).clm_apply sw.contDiffAt) (readings.mono fun _ h => h.2)
  refine ⟨a, b, sa, sb, ?_⟩
  filter_upwards [cyl, line, norm, av, bv] with x cy mdata nx aa bb
  obtain ⟨nr, zn, t, pos⟩ := cy
  have dec := (cylindrical_generator_reading zz nx.2.2 zn mdata.2.2 nr pos).2
  change m x = A x • Z + (B x / (ρ (u x))^2) • W x at dec
  exact aa ▸ bb ▸ dec

/-- The whole coaxial column action preserves the invariant and carries the actual
simple principal director by its rotation matrix on one common neighborhood. -/
theorem simple_cylindrical_director_action {u : V → ℝ} {d : Fin 3 → ℝ → ℝ}
    {P : Fin 3 → V → Mat} {p q : ℝ → ℝ} {z Z C : V} {ρ : ℝ → ℝ}
    (patch : simpleNormalSpectralBalance u d P p q z)
    (simple : ∀ᶠ x in 𝓝 z, Function.Injective (fun i => d i (u x)))
    (i : Fin 3) {m : V → V} (sm : ContDiffAt ℝ ∞ m z)
    (line : ∀ᶠ x in 𝓝 z, P i x = axialTensor 0 1 (m x) ∧ dot (m x) (m x) = 1 ∧
      dot (m x) (increasingLevelNormal u x) = 0) (zz : dot Z Z = 1)
    (cyl : ∀ᶠ x in 𝓝 z, ρ (u x) ≠ 0 ∧ dot Z (increasingLevelNormal u x) = 0 ∧
      ∃ t : ℝ, x = C + t • Z + ρ (u x) • increasingLevelNormal u x) :
    ∃ U : Set V, IsOpen U ∧ z ∈ U ∧ ∀ φ : Motion, preservesCylinderColumns φ Z C →
      ∀ x ∈ U, φ.act x ∈ U → u (φ.act x) = u x ∧ m (φ.act x) = φ.Q.mulVec (m x) := by
  let W := cylinderTurn Z C
  have sw : ContDiff ℝ ∞ W := (crossProduct Z).toContinuousLinearMap.contDiff.comp (contDiff_id.sub contDiff_const)
  obtain ⟨_, _, norm⟩ := regular_gradient_normalization patch.1 patch.2.1
  have radial : ∀ᶠ x in 𝓝 z, dot (W x) (W x) = (ρ (u x))^2 := by
    filter_upwards [cyl, norm] with x h nx
    obtain ⟨_, zn, t, pos⟩ := h
    exact cylinderTurn_length zz nx.2.2 zn pos
  have smooth := smooth_profile_of_regular_pullback (H := fun t => (ρ t)^2) (F := fun x => dot (W x) (W x)) patch.1 patch.2.1
    ((lower.contDiff.comp sw).clm_apply sw).contDiffAt radial
  obtain ⟨U, op, hz, fibre⟩ := injective_radius_profile patch.1 smooth radial
    (radial.self_of_nhds ▸ pow_ne_zero 2 cyl.self_of_nhds.1)
  obtain ⟨a, b, _, _, profile⟩ := simple_cylindrical_director_profile patch simple i sm line zz cyl
  obtain ⟨S, sub, os, hs⟩ := mem_nhds_iff.mp (Filter.Eventually.and (p := fun x => x ∈ U) (op.mem_nhds hz) profile)
  refine ⟨S, os, hs, ?_⟩
  intro φ hf x hx hy
  have eq := fibre _ (sub hy).1 _ (sub hx).1
    ((congrArg₂ dot (hf.2 x) (hf.2 x)).trans (motion_column_pair φ _ _))
  refine ⟨eq, ?_⟩
  rw [(sub hy).2, (sub hx).2, eq, mulVec_add, mulVec_smul, mulVec_smul, hf.1, hf.2]
end
end Ericksen.Variable
