import Ericksen.PhysicalDirectorHelicity
import Ericksen.SphericalNormLaplacian
import Ericksen.ProperLongitudinalCurrent

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Compatibility Matrix
open private Ericksen.Plane.radius_differential Ericksen.Plane.radius_square from Ericksen.SphericalNormLaplacian

/-- The horizontal representative r e − e(r)Y in the centered Euclidean ruler. -/
def directorSphereField (Y : Generator 1) (e : V → V) (x : V) : V :=
  normRadius x • e x - along e normRadius x • Y.field x

/-- A centered unit-rate similarity differentiates the Euclidean radius to itself. -/
theorem director_radius_rate (Y : Generator 1) (center : Y.field 0=0) {x : V} (pos : 0<normRadius x) :
    along Y.field normRadius x=normRadius x := by
  have translation : Y.translation=0 := by simpa [Generator.field] using center
  have field : Y.field x=x+Y.rotation x := by simp [Generator.field,translation]
  have sk:=Y.skew x x
  rw [show dot (Y.rotation x) x=dot x (Y.rotation x) from dotProduct_comm ..] at sk
  have orth : dot x (Y.rotation x)=0 := by linarith only [sk]
  rw [along,(Ericksen.Plane.radius_differential pos).fderiv,field]
  simp only [ContinuousLinearMap.smul_apply,axisForm_apply,smul_eq_mul]
  change (normRadius x)⁻¹*dotProduct x (x+_)=_
  rw [dotProduct_add];change (normRadius x)⁻¹*(dot x x+dot x (Y.rotation x))=_
  rw [orth,add_zero,←Ericksen.Plane.radius_square];field_simp [pos.ne']; ring

/-- Off the center, e(r) is differentiable and has zero similarity derivative. -/
theorem director_radial_component (Y : Generator 1) (center : Y.field 0=0) {e : V → V} {x : V}
    (de : DifferentiableAt ℝ e x) (move : Tilt.dir Y.field e x=Y.rotation (e x)) (pos : 0<normRadius x) :
    DifferentiableAt ℝ (along e normRadius) x ∧ along Y.field (along e normRadius) x=0 := by
  have sq : ContDiffAt ℝ 2 (fun y : V=>dot y y) x := ContDiffAt.sum fun i _=>
    ((ContinuousLinearMap.proj (R:=ℝ) i : V →L[ℝ] ℝ).contDiff.contDiffAt.mul
      (ContinuousLinearMap.proj (R:=ℝ) i : V →L[ℝ] ℝ).contDiff.contDiffAt)
  have rr : ContDiffAt ℝ 2 normRadius x := sq.sqrt (Real.sqrt_pos.mp pos).ne'
  refine ⟨((rr.fderiv_right (m:=1) (by decide)).differentiableAt le_rfl).clm_apply de,?_⟩
  have lie : bracket e Y.field x=e x := by
    rw [bracket,(similarity_field_derivative Y x).fderiv]
    change (1:ℝ) • e x + Y.rotation (e x) - Tilt.dir Y.field e x=e x
    rw [move,one_smul,add_sub_cancel_right]
  have rad : along Y.field normRadius =ᶠ[𝓝 x] normRadius :=
    (rr.continuousAt.eventually (lt_mem_nhds pos)).mono fun y hy=>director_radius_rate Y center hy
  have eq:=commutes_on_scalar e Y.field normRadius x rr de (similarity_field_derivative Y x).differentiableAt
  rw [lie,Tilt.along_eq rad] at eq;change _-_=along e normRadius x at eq;linarith

/-- The field is tangent to the centered spheres. The degree-zero helicity
r h is invariant and its horizontal transport has coefficient e(r) − 2 r div e. -/
theorem director_sphere_helicity (Y : Generator 1) (center : Y.field 0=0) {e : V → V} {x : V}
    (reg : ContDiffAt ℝ 2 e x) (unit : (fun z=>dot (e z) (e z)) =ᶠ[𝓝 x] fun _=>1)
    (potential : ∃ p,pressureBalances (Tilt.tensor e e) p x)
    (moves : Tilt.dir Y.field e =ᶠ[𝓝 x] fun y=>Y.rotation (e y)) (pos : 0<normRadius x) :
    let H:=fun y=>normRadius y*directorHelicity e y
    along (directorSphereField Y e) normRadius x=0 ∧ along Y.field H x=0 ∧
    along (directorSphereField Y e) H x=(along e normRadius x-2*normRadius x*vectorDiv e x)*H x := by
  intro H
  have rr:=director_radius_rate Y center pos
  have dh := (director_helicity_regular reg).differentiableAt le_rfl
  have prod (B : V → V) : along B H x =
      normRadius x*along B (directorHelicity e) x + directorHelicity e x * along B normRadius x :=
    Tilt.along_product B (Ericksen.Plane.radius_differential pos).differentiableAt dh
  have zero : along Y.field H x=0 := by rw [prod,rr,director_similarity_helicity Y reg moves];ring
  have horiz (g : V → ℝ) : along (directorSphereField Y e) g x =
      normRadius x*along e g x - along e normRadius x*along Y.field g x := by simp [along,directorSphereField]
  refine ⟨by rw [horiz,rr];ring,zero,?_⟩
  rw [horiz,zero,prod,director_own_line reg unit potential];dsimp only [H];ring

/-- The Cartesian divergence of the sphere-tangent representative is r div e − 2 e(r).
This computes the ambient reading before identifying it with surface divergence. -/
theorem director_sphere_divergence (Y : Generator 1) (center : Y.field 0=0) {e : V → V} {x : V}
    (de : DifferentiableAt ℝ e x) (moves : Tilt.dir Y.field e x=Y.rotation (e x)) (pos : 0<normRadius x) :
    vectorDiv (directorSphereField Y e) x=normRadius x*vectorDiv e x-2*along e normRadius x := by
  have ⟨da,zero⟩:=director_radial_component Y center de moves pos
  have dr:=(Ericksen.Plane.radius_differential pos).differentiableAt
  have dy:=(similarity_field_derivative Y x).differentiableAt
  have divY : vectorDiv Y.field x=3 := by
    have trace:=proper_stress_divergence (fun _=>1) Y x (fun _ _=>differentiableAt_const _)
      (Eventually.of_forall fun _ i j=>by simp [one_apply,eq_comm])
    simpa [divergence,dot,Matrix.trace,Fin.sum_univ_three] using trace
  have sub (F G : V → V) (df : DifferentiableAt ℝ F x) (dg : DifferentiableAt ℝ G x) :
      vectorDiv (fun y=>F y-G y) x=vectorDiv F x-vectorDiv G x := by
    simp only [vectorDiv,Pi.sub_apply,partialD,fderiv_sub (differentiableAt_pi.mp df _) (differentiableAt_pi.mp dg _),
      ContinuousLinearMap.sub_apply,Finset.sum_sub_distrib]
  change vectorDiv (fun y=>normRadius y • e y-along e normRadius y • Y.field y) x=_
  rw [sub (fun y=>normRadius y • e y) (fun y=>along e normRadius y • Y.field y) (dr.smul de) (da.smul dy),Tilt.vdiv_smul dr de,Tilt.vdiv_smul da dy,zero,divY];ring

/-- At a zero of the tangent representative with positive radial component,
the divergence and transport multiplier have the two signs used by §I.5.2 if k ≤ 0. -/
theorem director_sphere_zero_signs (Y : Generator 1) (center : Y.field 0=0) {e : V → V} {x : V}
    (de : DifferentiableAt ℝ e x) (unit : (fun z=>dot (e z) (e z)) =ᶠ[𝓝 x] fun _=>1)
    (move : Tilt.dir Y.field e x=Y.rotation (e x)) (pos : 0<normRadius x)
    (zero : directorSphereField Y e x=0) (outward : 0<along e normRadius x)
    (nonpos : dot (divergence (Tilt.tensor e e) x) (Y.field x)≤0) :
    vectorDiv (directorSphereField Y e) x<0 ∧ 0<along e normRadius x-2*normRadius x*vectorDiv e x := by
  let a:=along e normRadius x; let r:=normRadius x
  have matchY : Y.field x=(r/a) • e x := by
    have eq : r • e x=a • Y.field x := sub_eq_zero.mp zero
    have nz : a≠0:=outward.ne'
    rw [div_eq_inv_mul,MulAction.mul_smul,eq,smul_smul,inv_mul_cancel₀ nz,one_smul]
  have k:=director_aligned_force e x _ (r/a) de unit matchY
  have rt : r*vectorDiv e x = a * dot (divergence (Tilt.tensor e e) x) (Y.field x) := by
    rw [k];field_simp [show a≠0 from outward.ne']
  have nrt:=rt.le.trans (mul_nonpos_of_nonneg_of_nonpos outward.le nonpos)
  rw [director_sphere_divergence Y center de move pos]
  change r*vectorDiv e x-2*a<0 ∧ 0<a-2*r*vectorDiv e x
  change 0<a at outward; constructor <;> linarith only [outward,nrt]

end
end Ericksen.Plane.Dilation
