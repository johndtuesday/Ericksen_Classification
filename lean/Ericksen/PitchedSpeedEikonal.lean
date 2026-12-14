import Ericksen.ScrewOrbitSpeedCovector
import Ericksen.PhysicalWordRotation
import Ericksen.MeridianWordRecurrence

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix Compatibility ScrewExterior
local notation "E₂₂" => (AugmentedIndex ⊕ Fin 2 → ℝ)


/-- The drift-corrected director matrix has orthonormal columns at every physical screw state. -/
theorem screw_director_orthogonal {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l : ℝ} {x} (mem : x∈screwLocus d G H k l) :
    (screwDirectorReading G 1 x).transpose*screwDirectorReading G 1 x=1 := by
  obtain ⟨f,s,t,c,r,pr,ss,_,hg,_,axis,rad,push,_,_,rfl⟩ := mem
  subst G
  let A : Mat := (radiusRulers f r 0).2.2.1
  let D := screwBasis s (screwTangentialVelocity s f.chart.base.coords r)
  have ort := (gram_unit_matrix A).mp (radius_ruler_mark f pr pos inj).2.1.2.2.1
  have ortD := (gram_unit_matrix D).mp (physical_screw_orthonormal s ss axis pr rad).1
  have eq := screw_director_reading_at_mark f s t pr pos inj ss push
  dsimp only at eq
  rw [physical_material_orientation f pos inj pr] at eq
  have mv : (fun i=>A.mulVec (D i))=D*A.transpose := by
    ext i j; change dotProduct (A j) (D i)=∑ n,D i n*A j n;rw [dotProduct_comm];rfl
  rw [eq,mv,transpose_mul,transpose_transpose,Matrix.mul_assoc,←Matrix.mul_assoc D.transpose D,mul_eq_one_comm.mp ortD,one_mul,ort]

/-- Subtracting a multiple of the axial row from the circumferential row preserves the signed determinant. -/
theorem corrected_rows_det (G p : ℝ) (D : Mat) : (correctPitchRows G 1 p D).det=D.det := by
  simp [correctPitchRows,det_fin_three];ring

/-- The raw, sheared ruler still reads the exact determinant of the prescribed spectrum on the enlarged physical locus. -/
theorem screw_raw_strain_determinant {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l : ℝ} {x} (mem : x∈screwLocus d G H k l) :
    (cylindricalMatrix d G (fun i=>x (.inl i))).det=∏ i,d i := by
  let z := fun i=>x (.inl i)
  have one := congrArg Matrix.det (screw_director_orthogonal pos inj mem)
  rw [det_mul,det_transpose,det_one] at one
  change (correctPitchRows G 1 (x (.inr 0)) (directionMatrix G z)).det*(correctPitchRows G 1 (x (.inr 0)) (directionMatrix G z)).det=1 at one
  rw [corrected_rows_det] at one
  change (cylindricalMatrix d G z).det=_
  rw [show cylindricalMatrix d G z=_ from strain_factor d G z,BlockStress.conjugate,det_mul,det_mul,det_diagonal,det_transpose]
  linear_combination (∏ i,d i)*one

/-- The exact target-speed eikonal on the pitch-varying locus. The target's axial speed enters quadratically even when both physical pitches vary. -/
theorem screw_speed_eikonal {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l : ℝ} {x} (mem : x∈screwLocus d G H k l) :
    let z := fun a=>x (.inl a)
    let g := speedCovector d G z
    G*dotProduct g ((cylindricalMatrix d G z).adjugate.mulVec g)=
      4*H*(∏ i,d i)*(stateStrain d G 1 1 z-(x (.inr 1))^2/G) := by
  have determinant := screw_raw_strain_determinant pos inj mem
  obtain ⟨f,s,t,c,r,hr,ss,nt,hg,hh,axis,rad,push,_,_,rfl⟩ := mem
  subst G; subst H
  let G := dot s.spin s.spin
  let H := dot t.spin t.spin
  let D := physicalDirections f s r
  let A := placedRows f D
  let x := normMark f t r
  let C := cylindricalMatrix d G x
  let g := speedCovector d G x
  let Vt := t.rotation (t.field f.point)
  have gram : C=A*A.transpose := placed_rows_gram f s t hr pos inj push
  have eq : (G*r) • g=(-2:ℝ) • A.mulVec Vt := screw_physical_speed_covector f s t hr ss pos inj push
  have energy := congrArg (fun w : V => dotProduct w (C.adjugate.mulVec w)) eq
  change dotProduct ((G*r) • g) (C.adjugate.mulVec ((G*r) • g))=
    dotProduct ((-2:ℝ) • A.mulVec Vt) (C.adjugate.mulVec ((-2:ℝ) • A.mulVec Vt)) at energy
  simp only [mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul] at energy
  have phys : dotProduct (A.mulVec Vt) (C.adjugate.mulVec (A.mulVec Vt))=
      (∏ i,d i)*(H*(speedSq t f.point-(screwSignedPitch t)^2)) := by
    rw [gram,gram_adjugate_covector,←gram,show C.det=_ from determinant,screw_acceleration_norm t nt]
  rw [phys,←physical_speed_reading f s t hr ss pos inj push] at energy
  have ng : G≠0 := fun e=>ss (dotProduct_self_eq_zero.mp e)
  change G*dotProduct g (C.adjugate.mulVec g)=4*H*(∏ i,d i)*(stateStrain d G 1 1 x-(screwSignedPitch t/r)^2/G)
  field_simp [ng,hr.ne']
  linear_combination energy
end
end Ericksen.Plane.CylinderModes
