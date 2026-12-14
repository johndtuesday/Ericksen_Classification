import Ericksen.PitchedActualLocus

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Frame Phase Cartesian Matrix Compatibility

/-- Remove the axial drift from the full circumferential velocity column and
express the axial column along the generator's own spin. -/
def correctPitchRows (G σ v : ℝ) (D : Mat) : Mat :=
  ![D 0,D 1-(v/Real.sqrt G) • (σ • D 2),σ • D 2]

/-- The correction on the actual material directors gives precisely the
drift-free signed Cartesian screw basis. Both ruler orientations are allowed. -/
theorem actual_corrected_pitch_rows {d : V} (f : BasedFrame d) (s : Generator 0)
    {r : ℝ} (pr : 0<r) (pos : ∀ i,0<d i) (inj : Function.Injective d) (ns : s.spin≠0) :
    let G := dot s.spin s.spin
    let σ := signedRulerVolume (radiusRulers f r 0).2.2.1
    correctPitchRows G σ (screwSignedPitch s/r) (physicalDirections f s r)=
      screwBasis s (screwTangentialVelocity s f.chart.base.coords r) := by
  intro G σ
  have unit : σ*σ=1 := by simpa only [pow_two] using
    signed_ruler_volume_sq _ (radius_ruler_mark f pr pos inj).2.1.2.2.1
  have axis : σ • physicalDirections f s r 2=unitDirection s.spin := by
    change σ • σ • (Real.sqrt G)⁻¹ • s.spin=_
    rw [smul_smul σ σ,unit,one_smul]; rfl
  funext i
  fin_cases i
  · change (-G⁻¹) • s.rotation (r⁻¹ • s.field _) = (-G⁻¹) • s.rotation (r⁻¹ • (_-screwAxialDrift s))
    have dz : s.rotation (screwAxialDrift s)=0 := by
      rw [screwAxialDrift,map_smul,s.rotation_eq_cross,cross_self,smul_zero]
    rw [map_smul,map_smul,map_sub,dz,sub_zero]
  · change (Real.sqrt G)⁻¹ • r⁻¹ • s.field _ - _ • (σ • physicalDirections f s r 2)=
        (Real.sqrt G)⁻¹ • r⁻¹ • (s.field _-screwAxialDrift s)
    rw [axis,(screw_signed_pitch_data s ns).2,smul_sub,smul_sub]
    simp only [smul_smul]
    congr 2
    ring
  · exact axis

/-- Principal components of the true drift-free screw triad, read from the
enlarged ambient state, the fixed angular speed and the material ruler sign. -/
def screwDirectorReading (G σ : ℝ) (x : AugmentedIndex ⊕ Fin 2 → ℝ) : Mat :=
  correctPitchRows G σ (x (.inr 0)) (fun i j=>MvPolynomial.eval (fun a=>x (.inl a)) (basisPoly G i j))

/-- The director reading actually measures each corrected vector in the
principal ruler of the given matched placement. -/
theorem screw_director_reading_at_mark {d : V} (f : BasedFrame d) (s t : Generator 0)
    {r : ℝ} (pr : 0<r) (pos : ∀ i,0<d i) (inj : Function.Injective d) (ns : s.spin≠0)
    (push : forwardMatch f s t) :
    let A : Mat := (radiusRulers f r 0).2.2.1
    let D := screwBasis s (screwTangentialVelocity s f.chart.base.coords r)
    screwDirectorReading (dot s.spin s.spin) (signedRulerVolume A) (screwStateMark f s t r)=
      fun i=>A.mulVec (D i) := by
  intro A D
  have raw : (fun i j=>MvPolynomial.eval (normMark f t r) (basisPoly (dot s.spin s.spin) i j))=
      fun i=>A.mulVec (physicalDirections f s r i) :=
    funext fun i=>funext fun j=>material_basis_reading f s t pr pos inj push i j
  change correctPitchRows _ _ (screwSignedPitch s/r) (fun i j => MvPolynomial.eval (normMark f t r) (basisPoly (dot s.spin s.spin) i j))=_
  rw [raw]
  have back := actual_corrected_pitch_rows f s pr pos inj ns
  change correctPitchRows _ _ _ _=D at back
  rw [←back]
  funext i; fin_cases i <;> simp [correctPitchRows,mulVec_sub,mulVec_smul,A]

/-- The full symmetric material tensor in the measured cylindrical frame
is an explicit observable on the pitch-extended state space. -/
def screwTensorReading (d : V) (G σ : ℝ) (x : AugmentedIndex ⊕ Fin 2 → ℝ) : Mat :=
  let T := screwDirectorReading G σ x
  fun i j=>∑ k,d k*T i k*T j k

/-- The ambient tensor observable agrees exactly with the physical strain
of the given germ, for its actual orientation and signed pitch. -/
theorem screw_tensor_reading_at_mark {d : V} (f : BasedFrame d) (s t : Generator 0)
    {r : ℝ} (pr : 0<r) (pos : ∀ i,0<d i) (inj : Function.Injective d) (ns : s.spin≠0)
    (push : forwardMatch f s t) :
    screwTensorReading d (dot s.spin s.spin) (signedRulerVolume (radiusRulers f r 0).2.2.1)
      (screwStateMark f s t r)=physicalScrewGram f s r := by
  unfold screwTensorReading physicalScrewGram
  rw [screw_director_reading_at_mark f s t pr pos inj ns push,actual_ruler_directional_gram f pr pos inj]
  rfl

end
end Ericksen.Plane.CylinderModes
