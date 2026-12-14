import Ericksen.CylinderCurvatureComponents

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix ScrewExterior Compatibility

/-- Substitute the four independent strain entries and their signed radial and axial responses in a polarized curvature row. -/
def channelCurvature {E : Type*} (a b h c : ℝ) (F S R T : E → ℝ) (A B : E → E) (u : E) (V : Mat) (i j k l : Fin 3) :=
  let X := fun w=>shearVariationMatrix (F w) (S w) (R w) (T w)
  let J := fun w=>cylinderFirstColumns (X w) (X (A w)) (X (B w))
  cylinderCurvatureComponent (cylinderFirstColumns (mixedStrainBlock a b h c) 0 0) (J u) (J (A u)) (J (B u)) V i j k l

set_option maxHeartbeats 1600000 in
/-- The angular-axial sectional curvature gives the axial acceleration of angular strain. -/
theorem cylinder_angular_axial_curvature {E : Type*} (a b h c : ℝ) (F S R T : E → ℝ) (A B : E → E) (u : E) (V : Mat) :
    channelCurvature a b h c F S R T A B u V 1 2 1 2=
    2*c*((a*b-h^2)*F (B (B u))-2*b^2*R (B u)+2*b*h*T (B u)) := by
  simp [channelCurvature,cylinderCurvatureComponent,cylinderSecondEntry,cylinderFirstColumns,shearVariationMatrix,
    mixedStrainBlock,curvaturePairRate,firstKindJet,turningEntry,slotSign,rotatedIndex,adjugate_fin_three,det_fin_three,Fin.sum_univ_three]
  ring

set_option maxHeartbeats 1600000 in
/-- Polarizing the radial-axial and angular-axial planes determines the second axial derivative of the in-plane shear. -/
theorem cylinder_two_axial_curvature {E : Type*} (a b h c : ℝ) (F S R T : E → ℝ) (A B : E → E) (u : E) (V : Mat) :
    channelCurvature a b h c F S R T A B u V 0 2 1 2=
    2*c*((a*b-h^2)*S (B (B u))-2*b*h*R (B u)+2*a*b*T (B u)-(a*b-h^2)*T (B (A u))) := by
  simp [channelCurvature,cylinderCurvatureComponent,cylinderSecondEntry,cylinderFirstColumns,shearVariationMatrix,
    mixedStrainBlock,curvaturePairRate,firstKindJet,turningEntry,slotSign,rotatedIndex,adjugate_fin_three,det_fin_three,Fin.sum_univ_three]
  ring

set_option maxHeartbeats 1600000 in
/-- A mixed radial curvature identity gives the radial square of the angular-axial shear from first axial data. -/
theorem cylinder_two_radial_curvature {E : Type*} (a b h c : ℝ) (F S R T : E → ℝ) (A B : E → E) (u : E) (V : Mat) :
    channelCurvature a b h c F S R T A B u V 0 1 0 2=
    2*c*((a*b-h^2)*(T (A (A u))-T u)+h*(a-b)*F (B u)-(a*b+h^2)*S (B u)-(a*b-h^2)*S (B (A u))) := by
  simp [channelCurvature,cylinderCurvatureComponent,cylinderSecondEntry,cylinderFirstColumns,shearVariationMatrix,
    mixedStrainBlock,curvaturePairRate,firstKindJet,turningEntry,slotSign,rotatedIndex,adjugate_fin_three,det_fin_three,Fin.sum_univ_three]
  ring

end
end Ericksen.Plane.CylinderModes
