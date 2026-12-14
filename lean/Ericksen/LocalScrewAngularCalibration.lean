import Ericksen.LocalRotationPressureAlternative
import Ericksen.AngularMotionClassification
import Ericksen.ScrewLimitShearSpectrum

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix ScrewExterior

/-- The two actual pressure readings of a matched angular pair of any pitch
vanish together or have opposite signs with negative ratio in the spectral
interval. Only positivity and simplicity of the spectrum are needed. -/
theorem local_screw_pressure_interval {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i)
    (inj : Function.Injective d) (s t : Generator 0) (ss : s.spin≠0) (push : forwardMatch f s t) :
    let k := forceSlope (placed f.chart) s f.chart.base.coords
    let l := forceSlope (inverseCoord f.chart) t f.point
    (k=0 ∧ l=0) ∨ (k≠0 ∧ l≠0 ∧ k*l<0 ∧
      -l/k∈Icc (Finset.univ.inf' Finset.univ_nonempty d) (Finset.univ.sup' Finset.univ_nonempty d)) := by
  obtain ⟨b⟩ := local_angular_blowdown f pos inj s t ss push
  simpa only [b.forwardPressure,b.inversePressure] using local_rotation_pressure_alternative b.mark

/-- For any matched angular germ, one vanishing pressure is equivalent to
the other vanishing, even when both screws have genuine pitch. -/
theorem local_screw_zero_slopes_iff {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i)
    (inj : Function.Injective d) (s t : Generator 0) (ss : s.spin≠0) (push : forwardMatch f s t) :
    forceSlope (placed f.chart) s f.chart.base.coords=0 ↔ forceSlope (inverseCoord f.chart) t f.point=0 := by
  obtain ⟨b⟩ := local_angular_blowdown f pos inj s t ss push
  simpa only [b.forwardPressure,b.inversePressure] using local_rotation_zero_slopes_iff b.mark

/-- The original angular pair supplies a measured cylindrical witness with
its actual two squared angular rates and its two original force slopes. -/
theorem local_angular_calibration_witness {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i)
    (inj : Function.Injective d) (s t : Generator 0) (ss : s.spin≠0) (push : forwardMatch f s t)
    (eligible : DimensionBound d ∨ forceSlope (placed f.chart) s f.chart.base.coords=0) :
    ∃ x,cylinderWitnessMark d (dot s.spin s.spin) (dot t.spin t.spin)
      (forceSlope (placed f.chart) s f.chart.base.coords) (forceSlope (inverseCoord f.chart) t f.point) x := by
  obtain ⟨b⟩ := local_angular_blowdown f pos inj s t ss push
  let m := b.mark
  have ns : m.source.spin=s.spin := by unfold Generator.spin;rw [b.materialRotation]
  have nt : m.target.spin=t.spin := by unfold Generator.spin;rw [b.spatialRotation]
  have cyl : Nonempty (MarkedCylinder m.frame.chart) := by
    rcases eligible with bound|zero
    · exact local_bounded_pure_rotation_cylinder m bound
    · obtain ⟨_,c,_⟩ := local_zero_forward_rotation_diagonal m (b.forwardPressure.trans zero)
      exact ⟨c⟩
  obtain ⟨r,pr,speed,_⟩ := local_rotation_measured_radius m
  exact ⟨_,m.frame,m.source,m.target,r,pr,m.sourceSpin,m.targetSpin,congrArg₂ dot ns ns,congrArg₂ dot nt nt,
    m.sourcePure,m.targetPure,m.motionMatch,ns ▸ speed,b.forwardPressure,b.inversePressure,rfl,cyl⟩

/-- Zero forward pressure forces zero inverse pressure and a complementary
stretch resonance for any local matched angular pair, including genuine screws.
No compatible-state dimension inequality is needed. -/
theorem local_zero_screw_angular_resonance {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i)
    (inj : Function.Injective d) (s t : Generator 0) (ss : s.spin≠0) (push : forwardMatch f s t)
    (zero : forceSlope (placed f.chart) s f.chart.base.coords=0) :
    forceSlope (inverseCoord f.chart) t f.point=0 ∧ ∃ i j : Fin 3,i≠j ∧
      (Real.sqrt (dot t.spin t.spin)/Real.sqrt (dot s.spin s.spin))/Real.sqrt (d i)=d j := by
  obtain ⟨x,w⟩ := local_angular_calibration_witness f pos inj s t ss push (Or.inr zero)
  rw [zero] at w
  obtain ⟨other,i,j,ij,_,eq⟩ := zero_pressure_screw_limit_rate pos inj w
  exact ⟨other,i,j,ij,eq⟩

/-- At fixed original spins and pressures the signed meridian shear obeys
the exact two complementary eigenvalue equations. The same axial index
controls the inverse pressure and the angular reading. -/
theorem local_screw_angular_pencil {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i)
    (inj : Function.Injective d) (s t : Generator 0) (ss : s.spin≠0) (push : forwardMatch f s t)
    (eligible : DimensionBound d ∨ forceSlope (placed f.chart) s f.chart.base.coords=0) :
    let G := dot s.spin s.spin
    let H := dot t.spin t.spin
    let k := forceSlope (placed f.chart) s f.chart.base.coords
    let l := forceSlope (inverseCoord f.chart) t f.point
    ∃ a : Fin 3,l= -(d a*k) ∧ ∀ i j : Fin 3,a≠i → a≠j → i≠j →
      let β := (Real.sqrt H / Real.sqrt G)/Real.sqrt (d a)
      (k/(2*Real.sqrt G))^2=(β-d i)*(d j-β) ∧ (d i≤d j → β∈Icc (d i) (d j)) := by
  intro G H k l
  obtain ⟨x,w⟩ := local_angular_calibration_witness f pos inj s t ss push eligible
  obtain ⟨a,eq,rate⟩ := witnessed_screw_limit_block pos inj w
  have axis : cylindricalMatrix d G x 2 2=d a := congrArg (fun C : Mat=>C 2 2) eq
  refine ⟨a,rate,?_⟩
  intro i j ai aj ij β
  have shear := witnessed_screw_complementary_shear pos inj w a i j ai aj ij axis
  have interval := witnessed_screw_angular_interval pos inj w a i j ai aj ij
  rw [eq] at shear
  refine ⟨shear,fun ordered=>?_⟩
  have result := interval ordered axis
  rw [eq] at result
  exact result

end
end Ericksen.Plane.CylinderModes
