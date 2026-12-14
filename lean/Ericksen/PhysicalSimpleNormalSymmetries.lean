import Ericksen.RepeatedTangentActions
import Ericksen.SimpleNormalLevelGeometry
namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame
noncomputable section

/-- One open region of the current chart on which every motion in a specified
class preserves the reference metric wherever both endpoints lie in the region. -/
def inverseRulerAction (c : Chart) (z : V) (G : Motion → Prop) : Prop :=
  ∃ U : Set V, IsOpen U ∧ z ∈ U ∧ U ⊆ c.target ∧ ∀ φ : Motion, G φ →
    ∀ x ∈ U, φ.act x ∈ U →
      φ.Q.transpose * pullMetric (inverseCoord c) (φ.act x) * φ.Q = pullMetric (inverseCoord c) x

/-- Lemmas B.2 and B.3 together on a physical spectral patch of fixed
multiplicity. The actual inverse ruler admits the symmetries of the level
geometry, and the spherical outcome requires equal tangential stretches. -/
theorem simple_normal_physical_symmetries {c : Chart} {u : V → ℝ} {d : Fin 3 → ℝ → ℝ}
    {P : Fin 3 → V → Mat} {p q : ℝ → ℝ} {z : V} (patch : simpleNormalSpectralBalance u d P p q z)
    (physical : spectralInverseRuler c u d P z)
    (multiplicity : (∀ᶠ x in 𝓝 z, Function.Injective (fun i => d i (u x))) ∨
      (∀ᶠ x in 𝓝 z, d 1 (u x) = d 2 (u x))) :
    let n := increasingLevelNormal u
    (∃ N : V, dot N N = 1 ∧ (∀ᶠ x in 𝓝 z, n x = N) ∧
      inverseRulerAction c z (fun φ => φ.Q = 1 ∧ dot N φ.offset = 0)) ∨
    (∃ (C : V) (ρ : ℝ → ℝ), (∀ᶠ x in 𝓝 z, ρ (u x) ≠ 0 ∧ x = C + ρ (u x) • n x) ∧
      (∀ᶠ x in 𝓝 z, d 1 (u x) = d 2 (u x)) ∧ inverseRulerAction c z (fun φ => φ.act C = C)) ∨
    (∃ (Z C : V) (ρ : ℝ → ℝ), dot Z Z = 1 ∧ (∀ᶠ x in 𝓝 z, ρ (u x) ≠ 0 ∧ dot Z (n x) = 0 ∧
      ∃ t : ℝ, x = C + t • Z + ρ (u x) • n x) ∧ inverseRulerAction c z (fun φ => preservesCylinderColumns φ Z C)) := by
  intro n
  rcases simple_normal_level_geometry patch with ⟨N,unit,plane⟩ | ⟨C,ρ,sphere⟩ | ⟨Z,C,ρ,unit,cyl⟩
  · refine Or.inl ⟨N,unit,plane,?_⟩
    rcases multiplicity with simple | double
    · exact simple_plane_inverse_metric patch physical simple unit plane
    · apply repeated_tangent_inverse_metric patch physical double
      obtain ⟨U,op,hz,fib⟩ := planar_invariant_fibres patch.1 patch.2.1 unit plane
      refine ⟨U,op,hz,?_⟩
      intro φ hf x hx hy
      apply fib _ hy _ hx
      rw [Motion.act,hf.1,one_mulVec]
      exact (dotProduct_add ..).trans (by change dot N x + dot N φ.offset = _; rw [hf.2,add_zero])
  · rcases multiplicity with simple | double
    · exact (simple_spherical_levels_impossible patch physical simple sphere).elim
    · exact Or.inr (Or.inl ⟨C,ρ,sphere,double,repeated_tangent_inverse_metric patch physical double
        (spherical_invariant_action patch.1 patch.2.1 sphere)⟩)
  · refine Or.inr (Or.inr ⟨Z,C,ρ,unit,cyl,?_⟩)
    rcases multiplicity with simple | double
    · exact simple_cylinder_inverse_metric patch physical simple unit cyl
    · exact repeated_tangent_inverse_metric patch physical double (cylindrical_invariant_action patch.1 patch.2.1 unit cyl)
end
end Ericksen.Variable
