import Ericksen.PitchedSourceCalibration
import Ericksen.MarkedRotationPose

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix ScrewExterior Compatibility

/-- The proper fixed cylindrical basis of any actual positive source meridian. -/
theorem meridian_screw_ruler_proper {s : Generator 0} (ss : s.spin≠0) {c x : V}
    (axis : s.rotation (s.field c)=0) (m : PhysicalMeridian s c x) :
    meridianScrewRuler m*(meridianScrewRuler m).transpose=1 ∧ (meridianScrewRuler m).det=1 := by
  have eq := physical_screw_basis_on_meridian s ss axis m zero_lt_one (0:ℝ)
  exact eq ▸ physical_screw_basis_proper s ss axis zero_lt_one (m.coordinate_readings zero_lt_one 0).2

/-- The polar pose is based at the physical axial foot, with its first
column radial and its third column oriented by the material screw. -/
def screwPolarPose {s : Generator 0} (ss : s.spin≠0) {c x : V}
    (axis : s.rotation (s.field c)=0) (m : PhysicalMeridian s c x) : Motion :=
  ⟨(meridianScrewRuler m).transpose,by simpa using (meridian_screw_ruler_proper ss axis m).1,m.origin⟩

/-- The material pose at longitude zero uses the actual meridian radius and height. -/
theorem screw_pose_section {s : Generator 0} (ss : s.spin≠0) {c x : V}
    (axis : s.rotation (s.field c)=0) (m : PhysicalMeridian s c x) (r j : ℝ) :
    (screwPolarPose ss axis m).act (cyl r 0 j)=m.atCoord r j := by
  ext i
  simp [screwPolarPose,Motion.act,meridianScrewRuler,PhysicalMeridian.atCoord,cyl,mulVec,dotProduct,Fin.sum_univ_three]
  ring

/-- Angular frequency is positive, and the signed pitch and spin use the
same oriented third axis in the physical pose. -/
theorem screw_pose_spin {s : Generator 0} (ss : s.spin≠0) {c x : V}
    (axis : s.rotation (s.field c)=0) (m : PhysicalMeridian s c x) :
    let w := Real.sqrt (dot s.spin s.spin)
    0<w ∧ s.spin=w • (screwPolarPose ss axis m).Q.mulVec (basisVector 2) := by
  intro w
  have pw : 0<w := Real.sqrt_pos.mpr (lt_of_le_of_ne (Finset.sum_nonneg fun _ _=>mul_self_nonneg _)
    (fun eq=>ss (dotProduct_self_eq_zero.mp eq.symm)))
  have eq : (screwPolarPose ss axis m).Q.mulVec (basisVector 2)=unitDirection s.spin := by
    rw [m.axial]; ext i; simp [screwPolarPose,meridianScrewRuler,mulVec,basisVector,dotProduct]
  exact ⟨pw,by rw [eq]; change _=w • w⁻¹ • _; rw [smul_smul,mul_inv_cancel₀ pw.ne',one_smul]⟩

/-- In the physical polar pose the generator is the ordinary planar spin
plus the constant signed axial speed. This is an identity at all Cartesian points. -/
theorem screw_pose_field {s : Generator 0} (ss : s.spin≠0) {c x : V}
    (axis : s.rotation (s.field c)=0) (m : PhysicalMeridian s c x) :
    let g := screwPolarPose ss axis m
    let w := Real.sqrt (dot s.spin s.spin)
    ∀ a : V,s.field (g.act a)=g.Q.mulVec (w • crossProduct (basisVector 2) a + screwSignedPitch s • basisVector 2) := by
  intro g w
  obtain ⟨pw,spin⟩ := screw_pose_spin ss axis m
  have proper : g.Q.det=1 := by rw [show g.Q=(meridianScrewRuler m).transpose from rfl,det_transpose]; exact (meridian_screw_ruler_proper ss axis m).2
  have rot (a : V) : s.rotation (g.Q.mulVec a)=g.Q.mulVec (w • crossProduct (basisVector 2) a) := by
    rw [s.rotation_eq_cross,spin,map_smul,LinearMap.smul_apply,proper_cross_image g.Q g.orthogonal proper,mulVec_smul]
  have ax : g.Q.mulVec (basisVector 2)=unitDirection s.spin := by
    rw [m.axial]; ext i; simp [g,screwPolarPose,meridianScrewRuler,mulVec,basisVector,dotProduct]
  have tang : g.Q.mulVec (basisVector 1)=meridianScrewRuler m 1 := by
    ext i; simp [g,screwPolarPose,mulVec,basisVector,dotProduct]
  let at1 := m.atCoord 1 0
  have base : g.act (basisVector 0)=at1 := by
    have eq : cyl 1 0 0=basisVector 0 := by ext i; fin_cases i <;> simp [cyl,basisVector]
    simpa only [eq] using screw_pose_section ss axis m 1 0
  have mid := congrFun (physical_screw_basis_on_meridian s ss axis m zero_lt_one 0) 1
  change w⁻¹ • ((1:ℝ)⁻¹ • (s.field at1-screwAxialDrift s))=meridianScrewRuler m 1 at mid
  have vel := congrArg (w • ·) mid
  simp only [inv_one,one_smul,smul_smul,mul_inv_cancel₀ pw.ne'] at vel
  have sub : s.field at1-screwAxialDrift s=w • g.Q.mulVec (basisVector 1) := by simpa [tang,show w≠0 from pw.ne'] using vel
  have cross : crossProduct (basisVector 2) (basisVector 0)=basisVector 1 := by
    ext i; fin_cases i <;> norm_num [basisVector,crossProduct] <;> decide
  have inc (a : V) : s.field (g.act a)=s.rotation (g.Q.mulVec a)+s.field g.offset := by
    simp [Generator.field,Motion.act]; abel
  have home := inc (basisVector 0)
  rw [base,rot,cross,mulVec_smul] at home
  have drift : s.field g.offset=screwAxialDrift s := by
    apply add_left_cancel (a:=w • g.Q.mulVec (basisVector 1))
    rw [←home]; exact sub_eq_iff_eq_add.mp sub
  intro a
  rw [inc,rot,drift,(screw_signed_pitch_data s ss).2,←ax,mulVec_add]; simp only [mulVec_smul]

end
end Ericksen.Plane.CylinderModes
