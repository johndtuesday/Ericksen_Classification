import Ericksen.MaterialProjectorPressures

namespace Ericksen.Repeated
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Frame Ericksen.Plane Ericksen.Plane.Dilation Ericksen.Plane.CylinderModes
noncomputable section

/-- Affine polynomial in the strain selecting the simple eigenline at a double stretch. -/
def simpleLineProjector (m s : ℝ) (A : Mat) : Mat :=
  (s-m)⁻¹ • A + (-(s-m)⁻¹*m) • 1

/-- Its kernel equation is exactly the repeated-eigenvalue equation for a
fixed Cartesian vector. This equivalence needs only distinct eigenvalues. -/
theorem projector_kernel_iff (m s : ℝ) (unequal : m ≠ s) (A : Mat) (v : V) :
    (simpleLineProjector m s A).mulVec v = 0 ↔ A.mulVec v = m • v := by
  have nz : s-m ≠ 0 := sub_ne_zero.mpr unequal.symm
  simp only [simpleLineProjector, add_mulVec, smul_mulVec_assoc, one_mulVec]
  constructor
  · intro h; ext i
    have hi := congrFun h i
    change (s-m)⁻¹ * (A.mulVec v i) + (-(s-m)⁻¹*m) * v i = 0 at hi
    change A.mulVec v i = m * v i
    field_simp [nz] at hi
    linarith
  · intro h; rw [h]; ext i
    change (s-m)⁻¹*(m*v i)+(-(s-m)⁻¹*m)*v i=0
    ring

/-- The constitutive hypothesis supplies pressures for the affine strain
polynomial in the current and material charts at their respective base points. -/
theorem paired_simple_line_pressures (c : Chart) (inc : incompressible c) (m s : ℝ) :
    (∃ p, pressureBalances (fun y => simpleLineProjector m s (spatialB c y)) p (c.place c.base).coords) ∧
    (∃ q, pressureBalances (fun x => simpleLineProjector m s (pullMetric (placed c) x)) q c.base.coords) := by
  let a := (s-m)⁻¹
  let D : Mat := (-a*m) • 1
  obtain ⟨p,q,hp,hq⟩ := Spectrum.linear_pressures c inc
  refine ⟨⟨fun y => a*p y, ?_⟩, ?_⟩
  · have h := Spectrum.pencil_pressure c (c.mapsTo _ c.hasBase) hp hq a 0 D
    change pressureBalances (fun y => Spectrum.pencil c a 0 D y) _ _ at h
    simpa [Spectrum.pencil, simpleLineProjector, a, D] using h
  obtain ⟨p',q',hp',hq'⟩ := paired_material_gram_pressures c inc
  have reg : ∀ᶠ y in 𝓝 c.base.coords,∀ i j,DifferentiableAt ℝ (fun z=>pullMetric (placed c) z i j) y ∧
      DifferentiableAt ℝ (fun z=>(pullMetric (placed c) z).adjugate i j) y := by
    filter_upwards [c.openSource.mem_nhds c.hasBase] with y hy
    exact fun i j => ⟨material_stresses_regular c false hy i j,material_stresses_regular c true hy i j⟩
  exact ⟨fun x => a*p' x,by simpa [simpleLineProjector,a,D] using two_projector_pressure hp' hq' reg a 0 D⟩

end
end Ericksen.Repeated
