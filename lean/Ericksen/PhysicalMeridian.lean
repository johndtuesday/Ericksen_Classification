import Ericksen.FiniteCircleContinuation

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Metric Local Phase Frame Matrix

/-- Every Euclidean orthonormal pair is the first two columns of an invertible
Cartesian basis. The last column is their cross product. -/
theorem orthogonal_meridian_basis (u v : V) (hu : dot u u=1) (hv : dot v v=1) (orth : dot u v=0) :
    ∃ e : V ≃L[ℝ] V,e (basisVector 0)=u ∧ e (basisVector 1)=v := by
  let w := crossProduct u v
  let M : Mat := Matrix.transpose (![u,v,w] : Mat)
  have det : M.det=1 := by
    rw [show M.det=Matrix.det (![u,v,w] : Mat) from det_transpose _,←triple_product_eq_det]
    rw [triple_product_permutation,triple_product_permutation]
    change dotProduct (crossProduct u v) (crossProduct u v)=1
    rw [cross_dot_cross]; change dot u u*dot v v-dot u v*dot v u=1
    rw [hu,hv,orth]; norm_num
  have unit : IsUnit M := (isUnit_iff_isUnit_det _).mpr (det.symm ▸ isUnit_one)
  let e := (LinearEquiv.ofBijective M.mulVecLin
    ⟨mulVec_injective_iff_isUnit.mpr unit,mulVec_surjective_iff_isUnit.mpr unit⟩).toContinuousLinearEquiv
  refine ⟨e,?_,?_⟩ <;> funext i
  · change (M.mulVec (basisVector 0)) i=u i
    simp [M,mulVec,dotProduct,basisVector,Fin.sum_univ_three]
  · change (M.mulVec (basisVector 1)) i=v i
    simp [M,mulVec,dotProduct,basisVector,Fin.sum_univ_three]

private theorem length_pos {v : V} (nv : v≠0) : 0<Real.sqrt (dot v v) := by
  apply Real.sqrt_pos.mpr
  exact lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (fun z => nv (dotProduct_self_eq_zero.mp z.symm))

private theorem unit_dot {v : V} (nv : v≠0) : dot (unitDirection v) (unitDirection v)=1 := by
  have p := length_pos nv
  change dotProduct (_ • v) (_ • v)=1
  rw [smul_dotProduct,dotProduct_smul]
  change (Real.sqrt (dot v v))⁻¹*((Real.sqrt (dot v v))⁻¹*dot v v)=1
  field_simp [p.ne']

/-- Positive scaling of an already normalized Cartesian vector preserves its
Euclidean direction and gives its squared radial coordinate. -/
theorem unit_radial_multiple {v : V} (hv : dot v v=1) {a : ℝ} (pa : 0<a) :
    unitDirection (a • v)=v ∧ dot (a • v) (a • v)=a^2 := by
  have sq : dot (a • v) (a • v)=a^2 := by
    change dotProduct (_ • v) (_ • v)=_
    rw [smul_dotProduct,dotProduct_smul]; change a*(a*dot v v)=_; rw [hv]; ring
  exact ⟨by rw [unitDirection,sq,Real.sqrt_sq pa.le,smul_smul,inv_mul_cancel₀ pa.ne',one_smul],sq⟩

/-- A concrete meridian based at an off-axis physical point. The origin is the
axial foot of that point. Coordinates are signed Euclidean radial and axial distances. -/
structure PhysicalMeridian (t : Generator 0) (center x : V) where
  origin : V
  basis : V ≃L[ℝ] V
  radius : ℝ
  positive : 0<radius
  based : x=origin+radius • basis (basisVector 0)
  axial : unitDirection t.spin=basis (basisVector 1)
  radialUnit : dot (basis (basisVector 0)) (basis (basisVector 0))=1
  projection : ∀ a z : ℝ,foot t.spin ((origin+a • basis (basisVector 0)+z • basis (basisVector 1))-center)=
    a • basis (basisVector 0)

/-- Construct the meridian from the target spin and the actual Cartesian mark,
without a supplied eigenbasis or a quotient coordinate assumption. -/
theorem physical_meridian_exists (t : Generator 0) (center x : V) (spin : t.spin≠0)
    (off : foot t.spin (x-center)≠0) : Nonempty (PhysicalMeridian t center x) := by
  let w := foot t.spin (x-center)
  let a := height t.spin (x-center)
  let u := unitDirection w
  let v := unitDirection t.spin
  let ρ := Real.sqrt (dot w w)
  have p : 0<ρ := length_pos off
  have wr : ρ • u=w := by change ρ • ρ⁻¹ • w=w; rw [smul_smul,mul_inv_cancel₀ p.ne',one_smul]
  have normal : dot t.spin w=0 := foot_normal _ _ spin
  have orth : dot u v=0 := by
    change dotProduct (_ • w) (_ • t.spin)=0
    rw [smul_dotProduct,dotProduct_smul,dotProduct_comm w t.spin,show dotProduct t.spin w=0 from normal]; simp
  obtain ⟨e,e0,e1⟩ := orthogonal_meridian_basis u v (unit_dot off) (unit_dot spin) orth
  have ff : foot t.spin w=w := by
    change w-((dot t.spin t.spin)⁻¹*axisForm t.spin w) • t.spin=w
    rw [axisForm_apply,normal]; simp
  have fs : foot t.spin t.spin=0 := by
    have nz : dot t.spin t.spin≠0 := fun h => spin (dotProduct_self_eq_zero.mp h)
    change t.spin-((dot t.spin t.spin)⁻¹*axisForm t.spin t.spin) • t.spin=0
    rw [axisForm_apply,inv_mul_cancel₀ nz,one_smul,sub_self]
  let o := center+a • t.spin
  have start : x=o+ρ • u := by
    rw [wr]; change x=center+a • t.spin+((x-center)-a • t.spin); abel
  refine ⟨⟨o,e,ρ,p,e0.symm ▸ start,e1.symm,e0.symm ▸ unit_dot off,?_⟩⟩
  intro b z; rw [e0,e1]
  have diff : o+b • u+z • v-center=a • t.spin+b • u+z • v := by dsimp only [o]; abel
  rw [diff,map_add,map_add,map_smul,map_smul,map_smul,fs]
  have fu : foot t.spin u=u := by change foot _ (_ • w)=_; rw [map_smul,ff]; rfl
  have fv : foot t.spin v=0 := by change foot _ (_ • t.spin)=_; rw [map_smul,fs,smul_zero]
  rw [fu,fv]; simp

/-- The fixed-azimuth section in the actual target ruler. -/
def PhysicalMeridian.atCoord {t q x} (m : PhysicalMeridian t q x) (a z : ℝ) : V :=
  m.origin+a • m.basis (basisVector 0)+z • m.basis (basisVector 1)

/-- At positive radial coordinate, the actual radius squared and radial unit
vector of the target agree with their meridian coordinate readings. -/
theorem PhysicalMeridian.coordinate_readings {t q x} (m : PhysicalMeridian t q x) {a : ℝ}
    (pa : 0<a) (z : ℝ) :
    meridianRadial t q (m.atCoord a z)=m.basis (basisVector 0) ∧ orbitRadiusSq t q (m.atCoord a z)=a^2 := by
  unfold meridianRadial orbitRadiusSq PhysicalMeridian.atCoord; rw [m.projection]
  exact unit_radial_multiple m.radialUnit pa

end
end Ericksen.Plane
