import Ericksen.StationaryCylinderTest
import Ericksen.PhysicalPressureJetImage

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix Compatibility ScrewExterior

/-- In the drift-free material ruler the physical screw arm is the ordinary
affine rotation arm plus the constant signed axial speed. -/
theorem pitched_cartesian_arm {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (s : Generator 0) (ss : s.spin≠0) {r : ℝ} (pr : 0<r) (z : V) :
    let D := screwBasis s (screwTangentialVelocity s f.chart.base.coords r)
    let w := Real.sqrt (dot s.spin s.spin)
    s.field (rulerPoint f.chart.base.coords r D z)=
      (w*r) • ((1+z 0) • D 1-z 1 • D 0)+screwSignedPitch s • D 2 := by
  intro D w
  let a : Generator 0 := {s with translation:=s.translation-screwAxialDrift s}
  have Gne : dot s.spin s.spin≠0 := fun eq=>ss (dotProduct_self_eq_zero.mp eq)
  have pure : dot a.spin a.translation=0 := by
    change dotProduct s.spin (s.translation-(_/_) • s.spin)=0
    rw [dotProduct_sub,dotProduct_smul]; change _-(_/_)*dot s.spin s.spin=0
    rw [div_mul_cancel₀ _ Gne]; exact sub_self _
  have field (x) : a.field x=s.field x-screwAxialDrift s := by
    simp [a,Generator.field]; abel
  have spin : a.spin=s.spin := rfl
  have rot : a.rotation=s.rotation := rfl
  have dirs : physicalDirections f a r=D := by
    ext i j; fin_cases i <;> simp [physicalDirections,sourceMeridianDirection,D,screwBasis,
      screwTangentialVelocity,field,physical_material_orientation f pos inj pr,spin,rot]
  have arm := physical_orbit_arrow f a pr.ne' ss pure z
  dsimp only at arm
  rw [dirs,field] at arm
  have vec : Cartesian.linear D.transpose (orbitArrow z)=(1+z 0) • D 1-z 1 • D 0 := by
    ext i; simp [orbitArrow,Cartesian.linear_apply,mulVec,dotProduct,Fin.sum_univ_three]; ring
  rw [vec] at arm
  exact (sub_eq_iff_eq_add.mp arm).trans (congrArg (_+·) (screw_signed_pitch_data s ss).2)

/-- The affine-arm longitudinal pressure at fixed normalized pitch.
The first jet supplies the complete divergence for either stress. -/
def pitchedMovingSlope (G p : ℝ) (b : Bool) (y : V × StrainOne) : ℝ :=
  movingSlope G b y+p*forceReading b 2 y.2

/-- At fixed pitch the moving slope is analytic in offset and strain jet. -/
theorem pitched_moving_slope_analytic (G p : ℝ) (b : Bool) (y : V × StrainOne) :
    AnalyticAt ℝ (pitchedMovingSlope G p b) y :=
  (moving_slope_analytic G b y).add (analyticAt_const.mul ((force_reading_analytic b 2 y.2).comp analyticAt_snd))

/-- On an actual matched screw germ both pressure contractions stay at
their original values throughout an open Cartesian neighborhood. The
normalized axial pitch contributes to the contraction at every offset. -/
theorem pitched_measured_slope_germ {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (s t : Generator 0) (ss : s.spin≠0) (push : forwardMatch f s t) {c : V} (axis : s.rotation (s.field c)=0)
    {r : ℝ} (pr : 0<r) (rad : orbitRadiusSq s c f.chart.base.coords=r^2) (b : Bool) :
    let G := dot s.spin s.spin
    let D := screwBasis s (screwTangentialVelocity s f.chart.base.coords r)
    let C := placementStrain (cartesianPlacement f r D)
    (fun z=>pitchedMovingSlope G (screwSignedPitch s/r) b (z,extendJet (fun i _=>basisVector i) C z)) =ᶠ[𝓝 (0:V)]
      fun _=>if b then forceSlope (inverseCoord f.chart) t f.point else forceSlope (placed f.chart) s f.chart.base.coords := by
  intro G D C
  have ort := mul_eq_one_comm.mp (physical_screw_basis_proper s ss axis pr rad).1
  have near := (ruler_point_derivative f.chart.base.coords r D 0).continuousAt.tendsto
  rw [ruler_point_zero] at near
  filter_upwards [normalized_force_germ f b pr.ne' D ort,normalized_gram_smooth f pr.ne' D,
    near.eventually (original_slope_germ f s t push b)] with z force smooth slope
  let F := divergence (jetStress b ∘ pullMetric (placed f.chart)) (rulerPoint f.chart.base.coords r D z)
  rw [←slope]
  unfold pitchedMovingSlope movingSlope
  rw [measured_force _ C (smooth.differentiableAt (by simp)),measured_force _ C (smooth.differentiableAt (by simp)),
    measured_force _ C (smooth.differentiableAt (by simp)),force,force,force,pitched_cartesian_arm f pos inj s ss pr z]
  change Real.sqrt G*((1+z 0)*(r*dotProduct F (D 1))-z 1*(r*dotProduct F (D 0)))+
    screwSignedPitch s/r*(r*dotProduct F (D 2))=dotProduct F (_ • (_ • D 1-_ • D 0)+_ • D 2)
  rw [dotProduct_add,dotProduct_smul,dotProduct_sub,dotProduct_smul,dotProduct_smul,dotProduct_smul]
  field_simp [pr.ne']; ring

end
end Ericksen.Plane.CylinderModes
