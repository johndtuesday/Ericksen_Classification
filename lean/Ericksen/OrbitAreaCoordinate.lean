import Ericksen.CommutingOrbitNormalForm

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame Ericksen.Phase.KillingFlow Ericksen.Plane.Dilation
open scoped ContDiff
noncomputable section

/-- The signed area coordinate of a Euclidean pair is linear height for two
translations, or one half squared radius times the determinant of its angular
and axial rates. Its differential measures the pair's oriented area. -/
def orbitAreaCoordinate (P R : KillingData) (h : V→ℝ) : Prop :=
  (∀ y : V,DifferentiableAt ℝ h y ∧ ∀ v : V,fderiv ℝ h y v=dot v (crossProduct (P.field y) (R.field y))) ∧
  ((P.1=0 ∧ R.1=0 ∧ ∀ y : V,h y=dot y (crossProduct P.2 R.2)) ∨
   ∃ (Z C : V) (k d a b : ℝ),dot Z Z=1 ∧ k*b-d*a≠0 ∧
     ∀ y : V,P.field y=k • cylinderTurn Z C y+a • Z ∧ R.field y=d • cylinderTurn Z C y+b • Z ∧
       h y=(k*b-d*a)/2*dot (cylinderTurn Z C y) (cylinderTurn Z C y))

/-- The signed area primitive is determined explicitly for either kind
of regular two-dimensional Euclidean orbit. -/
theorem orbit_area_coordinate_exists {P R : KillingData} (form : rigidOrbitPairForms P R) :
    ∃ h : V→ℝ,orbitAreaCoordinate P R h := by
  rcases form with ⟨p,r⟩ | ⟨Z,C,k,d,a,b,unit,ind,fields⟩
  · let K:=crossProduct P.2 R.2
    let H:=fun y:V=>dot y K
    have calcH (y : V) : HasFDerivAt H (axisForm K) y:=by
      have eq : H=axisForm K := funext fun z=>(dotProduct_comm z K).trans (axisForm_apply K z).symm
      rw [eq];exact (axisForm K).hasFDerivAt
    refine ⟨H,fun y=>⟨(calcH y).differentiableAt,fun v=>?_⟩,Or.inl ⟨p,r,fun _=>rfl⟩⟩
    rw [(calcH y).fderiv,axisForm_apply,KillingData.field,KillingData.field,p,r,LinearMap.map_zero₂,zero_add,zero_add];exact dotProduct_comm _ _
  let W:=cylinderTurn Z C;let A:=k*b-d*a
  let H:=fun y:V=>A/2*dot (W y) (W y)
  have cross (y : V) : crossProduct (P.field y) (R.field y)=A • crossProduct (W y) Z := by
    rw [(fields y).1,(fields y).2]
    simp only [map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,cross_self,smul_zero,add_zero,zero_add,smul_smul]
    rw [←cross_anticomm (cylinderTurn Z C y) Z,smul_neg,add_comm,←sub_eq_add_neg,←sub_smul]
    congr 1;dsimp [A];ring
  refine ⟨H,fun y=>?_,Or.inr ⟨Z,C,k,d,a,b,unit,ind,fun y=>⟨(fields y).1,(fields y).2,rfl⟩⟩⟩
  have dw:= (cylinderTurn_jet Z C y).differentiableAt
  have ds : DifferentiableAt ℝ (fun y=>dot (W y) (W y)) y := (lower.differentiableAt.comp y dw).clm_apply dw
  have dh := ds.hasFDerivAt.const_mul (A/2)
  refine ⟨dh.differentiableAt,fun v=>?_⟩
  have e:=Ericksen.Tilt.dot_derivative (fun _=>v) W W dw dw
  change fderiv ℝ (fun y=>dot (W y) (W y)) y v=dot (fderiv ℝ W y v) (W y)+dot (W y) (fderiv ℝ W y v) at e
  rw [show fderiv ℝ W y=_ from (cylinderTurn_jet Z C y).fderiv] at e
  change _=dot (crossProduct Z v) (W y)+dot (W y) (crossProduct Z v) at e
  rw [show dot (crossProduct Z v) (W y)=dot (W y) (crossProduct Z v) from dotProduct_comm ..] at e
  have cycle : dot (W y) (crossProduct Z v)=dot v (crossProduct (W y) Z):=(triple_product_permutation _ _ _).trans (triple_product_permutation _ _ _)
  rw [show fderiv ℝ H y=_ from dh.fderiv,cross]
  change A/2 * fderiv ℝ (fun y=>dot (W y) (W y)) y v=dotProduct v (A • crossProduct (W y) Z)
  rw [e,cycle,dotProduct_smul];change _=A*dot v (crossProduct (W y) Z);ring

/-- An actual unit-Jacobian placement intertwining two orbit generators
preserves their signed area coordinate up to a single constant on a neighborhood. -/
theorem developed_orbit_area_return {f : V→V} {z : V} {A B P R : KillingData} {s t : V→ℝ}
    (src : orbitAreaCoordinate A B s) (ref : orbitAreaCoordinate P R t)
    (smooth : ∀ᶠ y in 𝓝 z,DifferentiableAt ℝ f y)
    (vol : ∀ᶠ y in 𝓝 z,(jac f y).det=1)
    (pair : ∀ᶠ y in 𝓝 z,fderiv ℝ f y (A.field y)=P.field (f y) ∧ fderiv ℝ f y (B.field y)=R.field (f y)) :
    ∃ K : ℝ,∀ᶠ y in 𝓝 z,t (f y)=s y+K := by
  let H:=fun y=>t (f y)-s y
  have const:=Ericksen.Repeated.ruling_zero_derivative_constant (f:=H) (x:=z) (by
    filter_upwards [smooth,vol,pair] with y df det p
    have dt:=((ref.1 (f y)).1.hasFDerivAt.comp y df.hasFDerivAt).sub (src.1 y).1.hasFDerivAt
    apply dt.congr_fderiv
    ext v
    have read:=Ericksen.OrbitPair.triple_volume (jac f y) v (A.field y) (B.field y)
    simp only [mat_action,p.1,p.2,det,one_mul] at read
    change fderiv ℝ t (f y) (fderiv ℝ f y v)-fderiv ℝ s y v=0
    rw [(ref.1 _).2,(src.1 _).2,read,sub_self])
  exact ⟨H z,const.mono fun y eq=>by change t (f y)-s y=H z at eq;linarith⟩
end
end Ericksen.Variable
