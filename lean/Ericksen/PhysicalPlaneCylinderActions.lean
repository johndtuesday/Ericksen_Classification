import Ericksen.PhysicalOrbitPair

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame Ericksen.Phase.KillingFlow Ericksen.Plane.Dilation
open scoped ContDiff
noncomputable section

/-- Unit normal and two oriented unit tangents for a planar level. -/
theorem planar_tangent_pair {N : V} (unit : dot N N=1) :
    ∃ A B : V,dot A A=1 ∧ dot B B=1 ∧ dot N A=0 ∧ dot N B=0 ∧ crossProduct A B=N := by
  obtain ⟨A,aa,an,_⟩:=Ericksen.Repeated.common_unit_normal N 0
  let B:=crossProduct N A
  have na : dot N A=0 := (dotProduct_comm ..).trans an
  refine ⟨A,B,aa,?_,na,dot_self_cross ..,?_⟩
  · change dotProduct (crossProduct N A) (crossProduct N A)=1
    rw [cross_dot_cross,show dotProduct N N=1 from unit,show dotProduct A A=1 from aa,show dotProduct A N=0 from an];ring
  · change crossProduct A (crossProduct N A)=N
    rw [orbit_cross_triple,aa,an,one_smul,zero_smul,sub_zero]

/-- A physical planar level symmetry gives an oriented tangent basis of
source translations and independent reference columns with planar or cylindrical
area coordinates. Incompressibility fixes their signed transverse displacement. -/
theorem planar_physical_area_columns {c : Chart} {z N : V} (unit : dot N N=1)
    (symm : inverseRulerAction c z (fun φ=>φ.Q=1 ∧ dot N φ.offset=0))
    (vol : ∀ᶠ y in 𝓝 z,(jac (inverseCoord c) y).det=1) :
    ∃ (A B : V) (P R : KillingData) (t : V→ℝ) (K : ℝ),
      dot A A=1 ∧ dot B B=1 ∧ dot N A=0 ∧ dot N B=0 ∧ crossProduct A B=N ∧
      crossProduct (P.field (inverseCoord c z)) (R.field (inverseCoord c z))≠0 ∧ orbitAreaCoordinate P R t ∧
      ∀ᶠ y in 𝓝 z,t (inverseCoord c y)=dot y N+K ∧ fderiv ℝ (inverseCoord c) y A=P.field (inverseCoord c y) ∧
        fderiv ℝ (inverseCoord c) y B=R.field (inverseCoord c y) := by
  obtain ⟨A,B,aa,bb,na,nb,ab⟩:=planar_tangent_pair unit
  let T (v : V) : KillingData:=(0,v)
  have F (v y : V) : (T v).field y=v := by simp [T,KillingData.field]
  have ind : crossProduct ((T A).field z) ((T B).field z)≠0:=by rw [F,F,ab];intro h;simpa [h,dot] using unit
  have br : (T A).commutator (T B)=0:=by simp [T,KillingData.commutator]
  obtain ⟨P,R,_,ni,_,pf,pair⟩:=physical_regular_orbit_pair symm br ind (planar_translation_motion na) (planar_translation_motion nb)
  let s : V→ℝ:=fun y=>dot y N
  have src : orbitAreaCoordinate (T A) (T B) s := by
    have e : s=axisForm N:=funext fun y=>(dotProduct_comm ..).trans (axisForm_apply N y).symm
    refine ⟨fun y=>⟨e ▸ (axisForm N).differentiableAt,fun v=>?_⟩,Or.inl ⟨rfl,rfl,fun y=>by simp [T,s,ab]⟩⟩
    rw [e,(axisForm N).hasFDerivAt.fderiv,axisForm_apply,F,F,ab];exact dotProduct_comm .. 
  obtain ⟨t,ref⟩:=orbit_area_coordinate_exists pf
  obtain ⟨U,op,hz,sub,_⟩:=symm
  have df : ∀ᶠ y in 𝓝 z,DifferentiableAt ℝ (inverseCoord c) y:=Filter.mem_of_superset (op.mem_nhds hz) fun y hy=>
    (c.smoothInverse.contDiffAt (c.openTarget.mem_nhds (sub hy))).differentiableAt (by decide)
  obtain ⟨K,eq⟩:=developed_orbit_area_return src ref df vol pair
  exact ⟨A,B,P,R,t,K,aa,bb,na,nb,ab,ni,ref,by simpa only [F] using eq.and pair⟩

/-- On a circular cylindrical orbit use the angular column first and the
axial translation second. Their oriented area coordinate is half squared radius. -/
theorem cylindrical_physical_area_columns {c : Chart} {z Z C : V} (unit : dot Z Z=1)
    (live : cylinderTurn Z C z≠0) (symm : inverseRulerAction c z (fun φ=>preservesCylinderColumns φ Z C))
    (vol : ∀ᶠ y in 𝓝 z,(jac (inverseCoord c) y).det=1) :
    ∃ (P R : KillingData) (t : V→ℝ) (K : ℝ),
      crossProduct (P.field (inverseCoord c z)) (R.field (inverseCoord c z))≠0 ∧ orbitAreaCoordinate P R t ∧
      ∀ᶠ y in 𝓝 z,t (inverseCoord c y)=dot (cylinderTurn Z C y) (cylinderTurn Z C y)/2+K ∧
        fderiv ℝ (inverseCoord c) y (cylinderTurn Z C y)=P.field (inverseCoord c y) ∧
        fderiv ℝ (inverseCoord c) y Z=R.field (inverseCoord c y) := by
  let A : KillingData:=(Z,-crossProduct Z C); let B : KillingData:=(0,Z)
  let W:=cylinderTurn Z C
  have rot (y : V) : A.field y=W y:=by simp [A,KillingData.field,W,cylinderTurn,map_sub,sub_eq_add_neg]
  have tr (y : V) : B.field y=Z:=by simp [B,KillingData.field]
  have ind : crossProduct (A.field z) (B.field z)≠0:=by
    rw [rot,tr];intro zero
    have e:=cross_dot_cross (W z) Z (W z) Z
    rw [zero,zero_dotProduct,show dotProduct Z Z=1 from unit,show dotProduct Z (W z)=0 from dot_self_cross ..,mul_zero,sub_zero,mul_one] at e
    exact live (dotProduct_self_eq_zero.mp e.symm)
  have br : A.commutator B=0:=by simp [A,B,KillingData.commutator,cross_self]
  obtain ⟨P,R,_,ni,_,pf,pair⟩:=physical_regular_orbit_pair symm br ind (axis_rotation_preserves_columns Z C) (axis_translation_preserves_columns Z C)
  have srcForm : rigidOrbitPairForms A B:=Or.inr ⟨Z,C,1,0,0,1,unit,by norm_num,fun y=>by simp [rot,tr,W]⟩
  obtain ⟨s,src⟩:=orbit_area_coordinate_exists srcForm
  obtain ⟨t,ref⟩:=orbit_area_coordinate_exists pf
  obtain ⟨U,op,hz,sub,_⟩:=symm
  have df : ∀ᶠ y in 𝓝 z,DifferentiableAt ℝ (inverseCoord c) y:=Filter.mem_of_superset (op.mem_nhds hz) fun y hy=>
    (c.smoothInverse.contDiffAt (c.openTarget.mem_nhds (sub hy))).differentiableAt (by decide)
  obtain ⟨K,eq⟩:=developed_orbit_area_return src ref df vol pair
  let h:=fun y:V=>dot (W y) (W y)/2
  have dh (y : V) : HasFDerivAt h ((1/2:ℝ) • (fderiv ℝ (fun v=>dot (W v) (W v)) y)) y:=by
    have dw:= (cylinderTurn_jet Z C y).differentiableAt
    have ds : DifferentiableAt ℝ (fun v=>dot (W v) (W v)) y:=(lower.differentiableAt.comp y dw).clm_apply dw
    simpa only [h,div_eq_inv_mul,one_div,mul_one] using ds.hasFDerivAt.const_mul (2:ℝ)⁻¹
  have delta:=Ericksen.Repeated.ruling_zero_derivative_constant (f:=fun y=>s y-h y) (x:=z) (Filter.Eventually.of_forall fun y=>by
    apply ((src.1 y).1.hasFDerivAt.sub (dh y)).congr_fderiv
    ext v
    have dw:=(cylinderTurn_jet Z C y).differentiableAt
    have e:=Ericksen.Tilt.dot_derivative (fun _=>v) W W dw dw
    change fderiv ℝ (fun v=>dot (W v) (W v)) y v=dot (fderiv ℝ W y v) (W y)+dot (W y) (fderiv ℝ W y v) at e
    rw [show fderiv ℝ W y=_ from (cylinderTurn_jet Z C y).fderiv] at e
    change _=dot (crossProduct Z v) (W y)+dot (W y) (crossProduct Z v) at e
    change fderiv ℝ s y v-(1/2:ℝ)*fderiv ℝ (fun v=>dot (W v) (W v)) y v=0
    rw [(src.1 y).2,rot,tr,e,show dot (crossProduct Z v) (W y)=dot (W y) (crossProduct Z v) from dotProduct_comm ..,
      show dot (W y) (crossProduct Z v)=dot v (crossProduct (W y) Z) from (triple_product_permutation ..).trans (triple_product_permutation ..)]
    ring)
  refine ⟨P,R,t,K+(s z-h z),ni,ref,?_⟩
  filter_upwards [eq,pair,delta] with y ey py diff
  exact ⟨by change t (inverseCoord c y)=h y+_;linarith,by simpa only [rot,tr] using py⟩
end
end Ericksen.Variable
