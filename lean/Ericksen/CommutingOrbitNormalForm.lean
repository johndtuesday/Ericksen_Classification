import Ericksen.SphericalFamilyParameters
import Ericksen.CommutingGramSlopes

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame Ericksen.Phase.KillingFlow Ericksen.Plane.Dilation
open scoped ContDiff
noncomputable section

/-- The Cartesian vector triple product in the manuscript's dot convention. -/
theorem orbit_cross_triple (a b c : V) :
    crossProduct a (crossProduct b c)=dot a c • b-dot a b • c := by
  ext i;fin_cases i <;> simp [cross_apply,dot,Fin.sum_univ_three] <;> ring

/-- A nonzero rotational generator has a fixed unit axis and an axial drift.
The point on the axis is recovered directly from its angular and constant parts. -/
theorem screw_axis_normalization (P : KillingData) (nz : P.1≠0) :
    ∃ (Z C : V) (n a : ℝ),0<n ∧ dot Z Z=1 ∧ P.1=n • Z ∧
      ∀ y : V,P.field y=n • cylinderTurn Z C y+a • Z := by
  let n:=normRadius P.1
  let Z:=n⁻¹ • P.1
  let C:=n⁻¹ • crossProduct Z P.2
  have pn : 0<n:=(radial_length_square _).2.2 nz
  have spin : P.1=n • Z:=by rw [show Z=n⁻¹ • P.1 from rfl,smul_smul,mul_inv_cancel₀ pn.ne',one_smul]
  have unit : dot Z Z=1:=by
    change dotProduct (n⁻¹ • P.1) (n⁻¹ • P.1)=1
    rw [smul_dotProduct,dotProduct_smul,show dotProduct P.1 P.1=n^2 from (radial_length_square _).2.1.symm]
    simp only [smul_eq_mul];field_simp [pn.ne'];ring
  refine ⟨Z,C,n,dot Z P.2,pn,unit,spin,fun y=>?_⟩
  have center : n • crossProduct Z C=dot Z P.2 • Z-P.2 := calc
    n • crossProduct Z C = n • (n⁻¹ • crossProduct Z (crossProduct Z P.2)) := by rw [show C=n⁻¹ • crossProduct Z P.2 from rfl,(crossProduct Z).map_smul]
    _ = dot Z P.2 • Z-P.2 := by rw [smul_smul,mul_inv_cancel₀ pn.ne',one_smul,orbit_cross_triple,unit,one_smul]
  have rot : crossProduct P.1 y=n • crossProduct Z y:=by conv_lhs => rw [spin,map_smul,LinearMap.smul_apply]
  rw [KillingData.field,cylinderTurn,map_sub,smul_sub,rot,center]
  abel

/-- Global normal forms of two commuting Euclidean generators independent at
one point. Either both fields are translations, or one fixed axis and four
constant rates describe both, with invertible angular and axial rate matrix. -/
def rigidOrbitPairForms (P R : KillingData) : Prop :=
    (P.1=0 ∧ R.1=0) ∨ ∃ (Z C : V) (k d a b : ℝ),dot Z Z=1 ∧ k*b-d*a≠0 ∧
      ∀ y : V, P.field y=k • cylinderTurn Z C y+a • Z ∧ R.field y=d • cylinderTurn Z C y+b • Z

/-- Independence at the reference mark rules out a singular rate matrix in
the cylindrical normal form of the developed Euclidean pair. -/
theorem commuting_rigid_orbit_forms {P R : KillingData} {z : V} (comm : P.commutator R=0)
    (ind : crossProduct (P.field z) (R.field z)≠0) : rigidOrbitPairForms P R := by
  have one (A B : KillingData) (nz : A.1≠0) (ab : A.commutator B=0) (i : crossProduct (A.field z) (B.field z)≠0) :
      ∃ (Z C : V) (k d a b : ℝ),dot Z Z=1 ∧ k*b-d*a≠0 ∧
        ∀ y : V,A.field y=k • cylinderTurn Z C y+a • Z ∧ B.field y=d • cylinderTurn Z C y+b • Z := by
    obtain ⟨c,e,ne,_,Bf⟩:=independent_axis_decomposition nz ab i
    obtain ⟨Z,C,n,a,pn,unit,spin,Af⟩:=screw_axis_normalization A nz
    refine ⟨Z,C,n,c*n,a,c*a+e*n,unit,?_,fun y=>⟨Af y,?_⟩⟩
    · simpa only [show n*(c*a+e*n)-c*n*a=e*n^2 by ring] using mul_ne_zero ne (pow_ne_zero 2 pn.ne')
    · rw [Bf,Af,spin,smul_add,smul_smul,smul_smul,smul_smul,add_smul];abel
  by_cases a : P.1=0
  · by_cases b : R.1=0
    · exact Or.inl ⟨a,b⟩
    have ba : R.commutator P=0:=by
      apply Prod.ext
      · change crossProduct P.1 R.1=0;rw [a,LinearMap.map_zero₂]
      · change crossProduct P.1 R.2-crossProduct R.1 P.2=0
        exact sub_eq_zero.mpr (sub_eq_zero.mp (congrArg Prod.snd comm)).symm
    have i : crossProduct (R.field z) (P.field z)≠0:=by rw [←cross_anticomm];exact neg_ne_zero.mpr ind
    obtain ⟨Z,C,d,k,b,a',o,live,h⟩:=one R P b ba i
    exact Or.inr ⟨Z,C,k,d,a',b,o,fun eq=>live (by linarith),fun y=>⟨(h y).2,(h y).1⟩⟩
  · exact Or.inr (one P R a comm ind)
end
end Ericksen.Variable
