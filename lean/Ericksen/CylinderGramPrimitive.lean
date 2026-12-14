import Ericksen.CommutingCylinderPair
import Ericksen.CommutingGramSlopes
import Ericksen.RulingAffineGerm
namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame Ericksen.Repeated
noncomputable section

/-- The Cartesian scalar triple product changes by the determinant. The
matrix may be singular and either orientation is allowed. -/
theorem matrix_triple_reading (J : Mat) (v a b : V) :
    dot (J.mulVec v) (crossProduct (J.mulVec a) (J.mulVec b))=J.det*dot v (crossProduct a b) := by
  change dotProduct _ _=_*dotProduct _ _
  rw [triple_product_eq_det,triple_product_eq_det]
  let rows : Mat:=![v,a,b]
  let imageRows : Mat:=![J.mulVec v,J.mulVec a,J.mulVec b]
  change imageRows.det=J.det*rows.det
  have trans : imageRows=rows*J.transpose:=by
    ext i j;fin_cases i <;> simp [rows,imageRows,mul_apply,mulVec,dotProduct,mul_comm]
  rw [trans,det_mul,det_transpose,mul_comm]

/-- Differential of a Gram entry of two affine Killing fields after
composition with an arbitrary differentiable map. -/
theorem orbit_gram_derivative {f : V → V} {x : V} (df : DifferentiableAt ℝ f x) (P Q : KillingData) (v : V) :
    fderiv ℝ (fun y=>dot (P.field (f y)) (Q.field (f y))) x v=
      dot (fderiv ℝ f x v) (crossProduct (Q.field (f x)) P.1)+dot (fderiv ℝ f x v) (crossProduct (P.field (f x)) Q.1) := by
  let p:=P.field ∘ f;let q:=Q.field ∘ f
  have jp:=(P.field_derivative (f x)).comp x df.hasFDerivAt
  have jq:=(Q.field_derivative (f x)).comp x df.hasFDerivAt
  have e:=Ericksen.Tilt.dot_derivative (fun _=>v) p q jp.differentiableAt jq.differentiableAt
  change fderiv ℝ (fun y=>dot (P.field (f y)) (Q.field (f y))) x v=dot (fderiv ℝ p x v) (Q.field (f x))+dot (P.field (f x)) (fderiv ℝ q x v) at e
  rw [e,jp.fderiv,jq.fderiv];change dotProduct (crossProduct _ _) _+dotProduct _ (crossProduct _ _)=_
  rw [dotProduct_comm (crossProduct P.1 _) _,triple_product_permutation (Q.field (f x)) P.1 _,triple_product_permutation P.1 _ _,triple_product_permutation (P.field (f x)) Q.1 _,triple_product_permutation Q.1 _ _];rfl

/-- Differential of squared distance to the fixed unit axis, expressed
as the area covector of its axial and angular fields. -/
theorem cylinder_radius_area_derivative (Z C x v : V) :
    fderiv ℝ (fun y=>dot (cylinderTurn Z C y) (cylinderTurn Z C y)) x v=
      -(2*dot v (crossProduct Z (cylinderTurn Z C x))) := by
  let W:=cylinderTurn Z C
  have h:=Ericksen.Tilt.dot_derivative (fun _=>v) W W (cylinderTurn_jet Z C x).differentiableAt (cylinderTurn_jet Z C x).differentiableAt
  change fderiv ℝ (fun y=>dot (W y) (W y)) x v=dot (fderiv ℝ W x v) (W x)+dot (W x) (fderiv ℝ W x v) at h
  rw [h,(cylinderTurn_jet Z C x).fderiv]
  change dotProduct (crossProduct Z v) (W x)+dotProduct (W x) (crossProduct Z v)= -(2*dotProduct v (crossProduct Z (W x)))
  rw [dotProduct_comm (crossProduct Z v),←triple_product_permutation v (W x) Z,←cross_anticomm Z (W x),dotProduct_neg];ring

/-- A Gram entry whose two spin readings have slope k is affine in
squared current radius. Unit determinant transports the area covector
and the integration takes place on an actual open ball. -/
theorem orbit_gram_primitive {f : V → V} {z Z C : V} {A B P Q : KillingData} {k : ℝ}
    (flow : ∀ᶠ x in 𝓝 z,DifferentiableAt ℝ f x ∧ (jac f x).det=1 ∧
      fderiv ℝ f x Z=A.field (f x) ∧ fderiv ℝ f x (cylinderTurn Z C x)=B.field (f x))
    (row₁ : ∀ y,crossProduct (Q.field y) P.1=k • crossProduct (A.field y) (B.field y))
    (row₂ : ∀ y,crossProduct (P.field y) Q.1=k • crossProduct (A.field y) (B.field y)) :
    ∃ H : ℝ,∀ᶠ x in 𝓝 z,dot (P.field (f x)) (Q.field (f x))=H-k*dot (cylinderTurn Z C x) (cylinderTurn Z C x) := by
  let W:=cylinderTurn Z C
  let G:=fun x=>dot (P.field (f x)) (Q.field (f x));let r:=fun x=>dot (W x) (W x)
  let F:=fun x=>G x+k*r x
  have zero : ∀ᶠ x in 𝓝 z,HasFDerivAt F (0 : V →L[ℝ] ℝ) x:=by
    filter_upwards [flow] with x h
    obtain ⟨df,unit,a,b⟩:=h
    have dg : DifferentiableAt ℝ G x:=(lower.differentiableAt.comp x ((P.field_derivative _).differentiableAt.comp x df)).clm_apply ((Q.field_derivative _).differentiableAt.comp x df)
    have dw:=(cylinderTurn_jet Z C x).differentiableAt
    have dr : DifferentiableAt ℝ r x:=(lower.differentiableAt.comp x dw).clm_apply dw
    apply (dg.add (dr.const_mul k)).hasFDerivAt.congr_fderiv
    ext v
    change fderiv ℝ F x v=0
    rw [show F=fun x=>G x+k*r x from rfl,fderiv_add dg (dr.const_mul k),fderiv_const_mul dr,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
    change fderiv ℝ (fun y=>dot (P.field (f y)) (Q.field (f y))) x v+k*fderiv ℝ (fun y=>dot (W y) (W y)) x v=0
    rw [orbit_gram_derivative df,cylinder_radius_area_derivative,row₁,row₂,←a,←b,←mat_action,←mat_action,←mat_action]
    change dotProduct _ (_ • _)+dotProduct _ (_ • _)+_=0
    rw [dotProduct_smul];change k*dot _ _+k*dot _ _+_=0
    rw [matrix_triple_reading,unit];ring
  exact ⟨F z,(ruling_zero_derivative_constant zero).mono fun x eq=>by change G x=F z-k*r x;change G x+k*r x=F z at eq;linarith⟩
end
end Ericksen.Variable
