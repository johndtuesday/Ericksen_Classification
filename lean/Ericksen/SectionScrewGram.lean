import Ericksen.SectionMaterialJacobian
import Ericksen.ScrewCylindricalReadings

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Frame Phase Cartesian Matrix Compatibility ScrewExterior AmbientGerm

/-- Directional Gram of the true forward Cartesian derivative in the screw
basis, with the material radius capped below by one for continuity at the axis. -/
def cappedScrewGram (s : Generator 0) (c x : V) (J : Mat) : Mat :=
  let R := max 1 (Real.sqrt (orbitRadiusSq s c x))
  let B := screwBasis s (screwTangentialVelocity s x R)
  fun i j => dotProduct (J.mulVec (B i)) (J.mulVec (B j))

/-- The capped screw Gram varies continuously in both the material point
and its forward derivative, including at points on the source axis. -/
theorem capped_screw_gram_continuous (s : Generator 0) (c : V) :
    Continuous (fun v : V × Mat => cappedScrewGram s c v.1 v.2) := by
  have ft : Continuous (fun p : V × Mat => foot s.spin (p.1-c)) :=
    (foot s.spin).continuous.comp (continuous_fst.sub continuous_const)
  let radius := fun p : V × Mat => max 1 (Real.sqrt (orbitRadiusSq s c p.1))
  have cr : Continuous radius := continuous_const.max (Real.continuous_sqrt.comp (ft.matrix_dotProduct ft))
  have nz (p : V × Mat) : radius p≠0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left ..))
  have cf : Continuous (fun p : V × Mat => s.field p.1) :=
    ((continuous_const.smul continuous_fst).add (s.rotation.continuous.comp continuous_fst)).add continuous_const
  have tang : Continuous (fun p : V × Mat => screwTangentialVelocity s p.1 (radius p)) :=
    (cr.inv₀ nz).smul (cf.sub continuous_const)
  have basis (i : Fin 3) : Continuous (fun p : V × Mat => screwBasis s (screwTangentialVelocity s p.1 (radius p)) i) := by
    fin_cases i
    · exact continuous_const.smul (s.rotation.continuous.comp tang)
    · exact continuous_const.smul tang
    · exact continuous_const
  apply continuous_pi; intro i; apply continuous_pi; intro j
  exact (continuous_snd.matrix_mulVec (basis i)).matrix_dotProduct (continuous_snd.matrix_mulVec (basis j))

/-- The continuous tensor observable furnished by the inverse section reads
the true oriented material screw Gram of every physical witness. The
representatives may vary discontinuously with the meridian label. -/
theorem exterior_material_screw_gram {d : V} {r : ℝ} (g : BasedFrame d)
    (s t : Generator 0) (c : V) {q : V} (m : PhysicalMeridian t q g.point)
    (S : C(Domain r,AmbientGerm (meridianMark m (r:=r)))) (sec_ : ∀ u,(S u).base=u)
    (phys : ∀ u,PhysicallyRepresented g s t m (S u)) :
    ∃ C : C(Domain r,Mat),∀ u (h : BasedFrame d),ExteriorWitness g s t m S u h →
      C u=physicalScrewGram h s (max 1 (Real.sqrt (orbitRadiusSq s c h.chart.base.coords))) := by
  obtain ⟨D,read⟩ := section_material_jacobian g s t m S sec_ phys
  let C := fun u => cappedScrewGram s c (D u).1 (D u).2
  refine ⟨⟨C,(capped_screw_gram_continuous s c).comp D.continuous⟩,?_⟩
  intro u h wit
  change cappedScrewGram s c (D u).1 (D u).2=_
  rw [read u h wit]
  ext i j; simp only [cappedScrewGram,physicalScrewGram,sourceGram,mat_action]

end
end Ericksen.Plane.CylinderModes
