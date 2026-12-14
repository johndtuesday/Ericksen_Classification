import Ericksen.RealizedScrewReference

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix ScrewExterior Compatibility

/-- At a realized pure core the original signed principal directions are
admissible anchors for its Cartesian third jet, and decoding at pitch zero
returns that same actual state. -/
theorem realized_pure_anchor_decode {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l : ℝ} {v} (mem : v∈actualLocus d G H k l) :
    let E := (directionMatrix G v).transpose
    let J := readCartesianState d G v
    anchorPositive d E J.1.1.1 ∧ decodeScrewCore d G E 0 J=v := by
  intro E J
  have hemi (i) := (local_spectral_sign pos inj mem i).2.self_of_nhds
  refine ⟨fun i=>?_,?_⟩
  · change 0<dotProduct (E i) ((principalProjector d (fixedStrain d (materialInitial G v)) i).mulVec (E i))
    rw [fixed_strain_initial,(local_spectral_sign pos inj mem i).1]; norm_num
  · have old := cartesian_mark_recovery pos inj mem E hemi
    funext a
    cases a with
    | inl i => exact congrFun old (.inl i)
    | inr i => simpa [decodeScrewCore] using congrFun old (.inr i)

/-- Transporting the reference third jet and its signed director hemispheres
to a based source band proves full uniform convergence to the actual
zero-pitch extension of the realized pure core. -/
theorem source_band_converges_to_realized_core {d : V} {f : BasedFrame d} {s t : Generator 0} {c : V}
    {m : PhysicalMeridian s c f.chart.base.coords} {z} (band : basedScrewBand f s t m z)
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (ss : s.spin≠0) (axis : s.rotation (s.field c)=0)
    {H k l : ℝ} {v} (mem : v∈actualLocus d (dot s.spin s.spin) H k l) {P₀ : Mat}
    (ref : readCartesianState d (dot s.spin s.spin) v=unitScrewThirdJet P₀)
    (hemi : ∀ᶠ r in atTop,∀ j i,0<dotProduct ((screwDirectorReading (dot s.spin s.spin) 1 (z j r)).transpose i)
      ((directionMatrix (dot s.spin s.spin) v).transpose i))
    (jets : uniformRadialLimit univ (fun j r=>screwCartesianJet d (dot s.spin s.spin) 1 (z j r)) (unitScrewThirdJet P₀)) :
    uniformRadialLimit univ z (Sum.elim v (fun _=>0)) := by
  obtain ⟨ok,decoder⟩ := realized_pure_anchor_decode pos inj mem
  rw [ref] at ok decoder
  have all := based_state_limit_from_signed_jet band pos inj ss axis _ _ ok hemi jets
  rwa [decoder] at all

end
end Ericksen.Plane.CylinderModes
