import Ericksen.EuclideanKillingExclusion
import Ericksen.CartesianStrainFaithful

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix ScrewExterior Compatibility
local notation "E₂₂" => (AugmentedIndex ⊕ Fin 2 → ℝ)

/-- The seventeen measured coframe entries and the ordered material
principal directions expressed in the physical drift-free screw ruler. -/
def screwMaterialInitial (G σ : ℝ) (x : E₂₂) : MaterialFrameData :=
  (fun i=>x (.inl (.inl i)),(screwDirectorReading G σ x).transpose)

/-- Cartesian strain and its first three normalized derivatives, measured
with the corrected physical screw ruler in the material development. -/
def screwCartesianJet (d : V) (G σ : ℝ) (x : E₂₂) : StrainThree :=
  cartesianStrainJet d (screwMaterialInitial G σ x)

/-- Invert the first three strain derivatives for the coframe. The full
velocity also includes the signed normalized axial pitch p. -/
def decodeScrewCore (d : V) (G : ℝ) (v : RulerColumns) (p : ℝ) (J : StrainThree) : AugmentedIndex → ℝ :=
  Sum.elim (fun i=>decodeCartesianState d G v J (.inl i))
    (fun i=>decodeCartesianState d G v J (.inr i)+p*recoverColumn d J.1.1.1 i (v i) 2)

/-- The normalized full velocity is the sum of the circumferential and
axial contributions even when the source screw pitch is nonzero. -/
theorem screw_velocity_from_director (G σ : ℝ) (pg : 0<G) (x : E₂₂) (i : Fin 3) :
    Real.sqrt G*screwDirectorReading G σ x 1 i+x (.inr 0)*screwDirectorReading G σ x 2 i=x (.inl (.inr i)) := by
  let D := directionMatrix G (fun a=>x (.inl a))
  let p := x (.inr 0)
  let w := Real.sqrt G
  have nw : w≠0 := (Real.sqrt_pos.mpr pg).ne'
  have circ : w*D 1 i=x (.inl (.inr i)) := by
    simp [w,D,directionMatrix,basisPoly,(Real.sqrt_pos.mpr pg).ne',←mul_assoc]
  change w*(D 1 i-p/w*(σ*D 2 i))+p*(σ*D 2 i)=_
  rw [←circ]; field_simp [nw]; ring

/-- The corrected Cartesian initial data at an actual mark are the based
rulers expressed in its true orthonormal screw basis. -/
theorem screw_material_initial_at_mark {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (s t : Generator 0) (ss : s.spin≠0) (push : forwardMatch f s t) {r : ℝ} (pr : 0<r) :
    let σ := signedRulerVolume (radiusRulers f r 0).2.2.1
    let D := screwBasis s (screwTangentialVelocity s f.chart.base.coords r)
    inMaterialRuler D (radiusRulers f r 0)=screwMaterialInitial (dot s.spin s.spin) σ (screwStateMark f s t r) := by
  intro σ D
  apply Prod.ext
  · exact (radius_ruler_mark f pr pos inj).1
  · ext i j
    change (linear D ((radiusRulers f r 0).2.2.1 i)) j=screwDirectorReading _ _ _ j i
    rw [linear_apply,screw_director_reading_at_mark f s t pr pos inj ss push]
    exact dotProduct_comm ..

/-- Every positive actual marked screw with fixed material axis and true
source radius is recovered from a signed Cartesian third jet and its
normalized axial pitch. Both signs and all twenty old slots are explicit. -/
theorem screw_cartesian_core_recovery {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (s t : Generator 0) (ss : s.spin≠0) (push : forwardMatch f s t) {c : V}
    (axis : s.rotation (s.field c)=0) {r : ℝ} (pr : 0<r) (rad : orbitRadiusSq s c f.chart.base.coords=r^2)
    (v : RulerColumns) :
    let G := dot s.spin s.spin
    let σ := signedRulerVolume (radiusRulers f r 0).2.2.1
    let x := screwStateMark f s t r
    (∀ i,0<dotProduct ((screwDirectorReading G σ x).transpose i) (v i)) →
    decodeScrewCore d G v (x (.inr 0)) (screwCartesianJet d G σ x)=fun i=>x (.inl i) := by
  intro G σ x hemi
  let D := screwBasis s (screwTangentialVelocity s f.chart.base.coords r)
  let M := inMaterialRuler D ∘ radiusRulers f r
  let Q := screwDirectorReading G σ x
  have ort := (gram_unit_matrix _).mpr (physical_screw_basis_proper s ss axis pr rad).1
  have mark : M 0=screwMaterialInitial G σ x := screw_material_initial_at_mark f pos inj s t ss push pr
  have unit : gram (M 0).2 (fun _=>1) := material_ruler_orthogonal ort (radiusRulers f r 0) (radius_ruler_mark f pr pos inj).2.1.2.2.1
  rw [mark] at unit
  have qr : Q.transpose*Q=1 := by simpa only [transpose_transpose] using (gram_unit_matrix Q.transpose).mp unit
  have rec (i : Fin 3) : recoverColumn d (screwCartesianJet d G σ x).1.1.1 i (v i)=Q.transpose i := by
    change recoverColumn d (BlockStress.conjugate Q.transpose.transpose (diagonal d)) i (v i)=_
    rw [transpose_transpose]; exact recover_on_hemisphere d inj Q qr i (v i) (hemi i)
  have pg : 0<G := lt_of_le_of_ne (Finset.sum_nonneg fun _ _=>mul_self_nonneg _) (fun e=>ss (dotProduct_self_eq_zero.mp e.symm))
  funext i; cases i with
  | inl j =>
    have h := recover_seventeen inj (actual_director_law f pr pos inj D ort) G v
      (by change ∀ i,0<dotProduct ((M 0).2 i) (v i); rw [mark]; exact hemi) j
    change decodeCartesianState d G v (cartesianStrainJet d (M 0)) (.inl j)=(M 0).1 j at h
    rwa [mark] at h
  | inr j =>
    change G.sqrt * recoverColumn d _ j (v j) 1 + x (.inr 0)*recoverColumn d _ j (v j) 2 = _
    rw [rec]; exact screw_velocity_from_director G σ pg x j

end
end Ericksen.Plane.CylinderModes
