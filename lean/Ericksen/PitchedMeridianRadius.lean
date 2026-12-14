import Ericksen.PitchedExteriorReconstruction
import Ericksen.CylinderPhysicalBracket

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Frame Phase Cartesian Matrix Compatibility

/-- Signed axial speed measured along the generator's own oriented spin. -/
def screwSignedPitch (s : Generator 0) : ℝ := dot s.spin s.translation/Real.sqrt (dot s.spin s.spin)

/-- The signed physical pitch gives both the archived squared pitch and the
constant axial velocity vector, for either orientation of the spin. -/
theorem screw_signed_pitch_data (s : Generator 0) (ns : s.spin≠0) :
    (screwSignedPitch s)^2=pitchSquare s ∧
    screwAxialDrift s=screwSignedPitch s • unitDirection s.spin := by
  let G := dot s.spin s.spin
  have pos : 0<G := lt_of_le_of_ne (Finset.sum_nonneg fun _ _=>mul_self_nonneg _)
    (fun e=>ns (dotProduct_self_eq_zero.mp e.symm))
  have sq := Real.sq_sqrt pos.le
  constructor
  · change (_/Real.sqrt G)^2=_^2/G
    rw [div_pow,sq]
  · change (_/G) • s.spin=(_/Real.sqrt G) • (Real.sqrt G)⁻¹ • s.spin
    rw [smul_smul]; congr 1
    field_simp [pos.ne',(Real.sqrt_pos.mpr pos).ne']

/-- The physical foot on an arbitrary screw meridian scales linearly in
the source radius and is independent of the signed axial coordinate. -/
theorem pitched_slice_foot {d : V} (f : BasedFrame d) (s : Generator 0) (y q : P) {c : V}
    (ny : y 0≠0) (ss : s.spin≠0) (axis : s.rotation (s.field c)=0) :
    foot s.spin (sourceMeridianSlice f s y q-c)=(q 0/y 0) • foot s.spin (f.chart.base.coords-c) := by
  have nz : dot s.spin s.spin≠0 := fun e=>ss (dotProduct_self_eq_zero.mp e)
  have eq := slice_acceleration f s y q ny nz
  rw [centripetal_vector s c _ ss axis,centripetal_vector s c _ ss axis,smul_comm (q 0/y 0)] at eq
  exact (smul_right_injective _ (neg_ne_zero.mpr nz)) eq

/-- Starting at the true positive material radius, each nearby based
slice mark has the prescribed squared orbit radius, regardless of pitch. -/
theorem pitched_slice_radius {d : V} (f : BasedFrame d) (s : Generator 0) (y q : P) {c : V}
    (ny : y 0≠0) (ss : s.spin≠0) (axis : s.rotation (s.field c)=0)
    (rad : orbitRadiusSq s c f.chart.base.coords=(y 0)^2) :
    orbitRadiusSq s c (sourceMeridianSlice f s y q)=(q 0)^2 := by
  unfold orbitRadiusSq at rad ⊢
  rw [pitched_slice_foot f s y q ny ss axis]
  change dotProduct (_ • _) (_ • _)=_
  rw [smul_dotProduct,dotProduct_smul]
  change q 0/y 0*(q 0/y 0*dot _ _) = _
  rw [rad]; field_simp [ny]; ring

end
end Ericksen.Plane.CylinderModes
