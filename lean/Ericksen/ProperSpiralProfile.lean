import Ericksen.ProperSpiralExtraction
import Ericksen.ProperSpeedVariation
import Ericksen.TangentSections

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes ScrewExterior


/-- First variation of the squared-speed quotient evaluated on the two
transverse displacements of the limiting marked spiral, centered at its label. -/
def properSpiralProfile {c : Chart} {u v : V} (m : AlignedCylinder c u v) (Y D : Generator 1) (z : P) :=
  (2*dot v (properIncrement D (m.targetOffset z))-
    (dot v v/dot u u)*(2*dot u (properIncrement Y (m.sourceOffset z))))/dot u u

/-- The dilation has zero pairing on an aligned transverse plane. The spin
term gives the entire first variation there, regardless of the rate or sign of the axial speed. -/
theorem proper_plane_pairing (Y : Generator 1) (g : Motion) (r σ : ℝ) (u : V)
    (axis : u=σ • g.Q.mulVec (basisVector 2)) (w : P) :
    2*dot u (properIncrement Y (cylinderPlane g r w))=
      gradientCoeffs u Y.rotation (cylinderPlane g r) 0*w 0+
      gradientCoeffs u Y.rotation (cylinderPlane g r) 1*w 1 := by
  have ort : dot u (cylinderPlane g r w)=0:=by
    rw [axis]
    change dotProduct (σ • g.Q.mulVec _) (r • g.Q.mulVec (horizontalInclusion w))=0
    rw [smul_dotProduct,dotProduct_smul,dotProduct_mulVec,←mulVec_transpose,mulVec_mulVec,g.orthogonal,one_mulVec]
    simp [dotProduct,horizontalInclusion_apply,basisVector,Fin.sum_univ_three]
  change 2*dotProduct u (cylinderPlane g r w+Y.rotation (cylinderPlane g r w))=_
  rw [dotProduct_add,show dotProduct u (cylinderPlane g r w)=0 from ort,zero_add]
  have eq : w=w 0 • basisVector 0+w 1 • basisVector 1 := by funext i; fin_cases i <;> simp [basisVector]
  conv_lhs => rw [eq,map_add,map_smul,map_smul,map_add,map_smul,map_smul]
  simp [gradientCoeffs,dot,dotProduct,Fin.sum_univ_three];ring

/-- The Cartesian coefficient on the rotating side cannot disappear on
an aligned slice when the material limiting velocity has nonzero rotation. -/
theorem proper_transverse_variation (Y : Generator 1) (g : Motion) (r σ : ℝ) (u : V)
    (pr : 0<r) (nz : σ≠0) (axis : u=σ • g.Q.mulVec (basisVector 2)) (spin : Y.rotation u≠0) :
    let A:=gradientCoeffs u Y.rotation (cylinderPlane g r)
    ¬ (A 0=0 ∧ A 1=0) := by
  have sq:=transverse_speed_square (⟨0,Y.rotation,Y.skew⟩ : Generator 0) g u σ r nz axis
  dsimp only; intro h
  change gradientCoeffs u Y.rotation (cylinderPlane g r) 0^2+gradientCoeffs u Y.rotation (cylinderPlane g r) 1^2=4*r^2*dot (Y.rotation u) (Y.rotation u) at sq
  rw [h.1,h.2] at sq
  have ne : dot (Y.rotation u) (Y.rotation u)≠0:=fun e=>spin (dotProduct_self_eq_zero.mp e)
  exact (mul_ne_zero (mul_ne_zero (by norm_num : (4:ℝ)≠0) (pow_ne_zero 2 pr.ne')) ne) (by linarith)

/-- Explicit numerator of the speed-quotient profile as a centered difference
of log-polar harmonics. The genuine angular rates of both rulers enter. -/
theorem proper_profile_wave {c : Chart} {u v : V} (m : AlignedCylinder c u v) (Y D : Generator 1) (z : P) :
    let A:=gradientCoeffs v D.rotation (cylinderPlane m.h (m.A*m.R))
    let B:=gradientCoeffs u Y.rotation (cylinderPlane m.g m.R)
    let k:=dot v v/dot u u
    let wave:=linearSpeed (A 0) (A 1) (k*B 0) (k*B 1) m.M m.K
    properSpiralProfile m Y D z=(wave z-wave m.label)/dot u u := by
  dsimp only [properSpiralProfile,MarkedCylinder.sourceOffset,MarkedCylinder.targetOffset]
  rw [proper_plane_pairing Y _ _ _ _ m.material,proper_plane_pairing D _ _ _ _ m.spatial]
  simp [linearSpeed,speedWave,planar,harmonic]; ring

/-- The actual quotient profile is nonconstant on every neighborhood of
every label. Nonaffinity rules out cancellation even for a rotating opposite
ruler. The marked velocities and the chosen transverse spin are nonzero. -/
theorem proper_profile_nonconstant {c : Chart} {u v : V} (m : AlignedCylinder c u v) (Y D : Generator 1)
    (spin : Y.rotation u≠0) (nv : v≠0) (z : P) (C : ℝ) :
    ¬ (properSpiralProfile m Y D =ᶠ[𝓝 z] fun _=>C) := by
  let A:=gradientCoeffs v D.rotation (cylinderPlane m.h (m.A*m.R))
  let B:=gradientCoeffs u Y.rotation (cylinderPlane m.g m.R)
  let k:=dot v v/dot u u
  let wave:=linearSpeed (A 0) (A 1) (k*B 0) (k*B 1) m.M m.K
  have nu : u≠0:=by intro h;exact spin (by rw [h,map_zero])
  have uu : dot u u≠0:=fun h=>nu (dotProduct_self_eq_zero.mp h)
  have kk : k≠0:=div_ne_zero (fun h=>nv (dotProduct_self_eq_zero.mp h)) uu
  have var:=proper_transverse_variation Y m.g m.R m.σ u m.radius m.speed_positive.ne' m.material spin
  have non : ¬(A 0=0 ∧ A 1=0 ∧ k*B 0=0 ∧ k*B 1=0):=fun h=>var
    ⟨(mul_eq_zero.mp h.2.2.1).resolve_left kk,(mul_eq_zero.mp h.2.2.2).resolve_left kk⟩
  have freq : m.M≠0:=by intro f;have h:=m.volume;rw [f] at h;norm_num at h
  intro eq
  let C₀:=C*dot u u+wave m.label
  have constant : ∀ᶠ x in 𝓝 z,wave x=C₀:=by
    filter_upwards [eq] with x hx
    change properSpiralProfile m Y D x=C at hx
    rw [proper_profile_wave] at hx
    change (wave x-wave m.label)/dot u u=C at hx
    exact (sub_eq_iff_eq_add.mp ((div_eq_iff uu).mp hx))
  have force:=schur_speed_rigidity 0 0 0 z 0 (-C₀) 1 _ _ _ _ m.M m.K freq m.nonaffine non (by
    filter_upwards [constant] with x hx
    change quad 0 (affinePhase 0 0 0 x)=Real.exp (x 0)^2*(-C₀+1*wave x)
    simp [quad,hx])
  norm_num at force

end
end Ericksen.Plane.Dilation
