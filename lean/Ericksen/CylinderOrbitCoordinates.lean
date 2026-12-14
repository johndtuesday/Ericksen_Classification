import Ericksen.PlaneOrbitCoordinates
import Ericksen.CylinderOrbitRateCoordinates

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame Ericksen.Phase.KillingFlow Ericksen.Plane.Dilation
open scoped ContDiff
noncomputable section

/-- Area normal of a pair of coaxial Killing fields with specified constant
angular and axial rates. Its nonzero area is equivalent to nonzero radius
when the rate matrix is invertible. -/
theorem cylindrical_pair_cross (W Z : V) (k d a b : ℝ) :
    crossProduct (k • W+a • Z) (d • W+b • Z)=(k*b-d*a) • crossProduct W Z := by
  simp only [map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,cross_self,smul_zero,add_zero,zero_add,smul_smul]
  rw [←cross_anticomm W Z,smul_neg,add_comm,←sub_eq_add_neg,←sub_smul,mul_comm b k]

/-- The cylindrical representation of a commuting pair has explicit marked
coordinates whose signed area, angular phase, and height reconstruct each
particle on an open physical germ. -/
theorem cylinder_orbit_coordinates {P R : KillingData} {z Z C : V} {k d a b : ℝ}
    (unit : dot Z Z=1) (live : k*b-d*a≠0) (fields : ∀ y : V,
      P.field y=k • cylinderTurn Z C y+a • Z ∧ R.field y=d • cylinderTurn Z C y+b • Z)
    (ind : crossProduct (P.field z) (R.field z)≠0) :
    ∃ L : V→V,orbitLabelJet P R z L ∧ orbitReconstruction P R z L := by
  let W:=cylinderTurn Z C;let K:=k*b-d*a
  have area (y : V) : crossProduct (P.field y) (R.field y)=K • crossProduct (W y) Z:=by
    rw [(fields y).1,(fields y).2,cylindrical_pair_cross]
  have off : W z≠0:=by intro zero;apply ind;rw [area,zero,LinearMap.map_zero₂,smul_zero]
  obtain ⟨g,T,r,pr,det,axis,center,tz,st,labels⟩:=cylindrical_orbit_labels unit off
  let L:=cylinderRateCoordinates r k d a b ∘ T
  obtain ⟨smooth,diff⟩:=cylinder_rate_coordinates_jet r k d a b
  have mark : g.act (cyl r 0 0)=z := by simpa only [tz,F3.source,cons_val_zero,cons_val_one,cons_val_two] using labels.self_of_nhds.2.1
  refine ⟨L,⟨by simp [L,tz,cylinderRateCoordinates],smooth.contDiffAt.comp z st,?_⟩,Or.inr ⟨g,r,k,d,a,b,pr,det,live,mark,?_⟩⟩
  · filter_upwards [labels,(st.of_le (show (1:WithTop ℕ∞)≤∞ by decide)).eventually (by decide)] with y h dy
    obtain ⟨_,_,len,w,ax,rad⟩:=h
    have rate (v : V) : fderiv ℝ L y v=
        ![K*T y 0*(fderiv ℝ T y v 0),(b*fderiv ℝ T y v 1-d*fderiv ℝ T y v 2)/K,
          (k*fderiv ℝ T y v 2-a*fderiv ℝ T y v 1)/K] :=by
      rw [show fderiv ℝ L y=(fderiv ℝ (cylinderRateCoordinates r k d a b) (T y)).comp (fderiv ℝ T y) from
        fderiv_comp y (smooth.differentiable (by decide) _) (dy.differentiableAt (by decide)),ContinuousLinearMap.comp_apply,diff]
    let n:=crossProduct (P.field y) (R.field y)
    have nzsq : dot n n=K^2*(T y 0)^2 := by
      change dotProduct (crossProduct (P.field y) (R.field y)) (crossProduct (P.field y) (R.field y))=_
      rw [area,smul_dotProduct,dotProduct_smul,cross_dot_cross,show dotProduct Z (W y)=0 from dot_self_cross ..,mul_zero,sub_zero,show dotProduct Z Z=1 from unit,mul_one,show dotProduct (W y) (W y)=_ from len]
      change K*(K*(T y 0)^2)=_;ring
    dsimp only
    refine ⟨?_,?_,?_⟩
    · rw [rate,(fields y).1,map_add,map_smul,map_smul,w,ax]
      ext i;fin_cases i <;> simp (config:={decide:=true}) [K,basisVector] <;> field_simp [live] <;> ring
    · rw [rate,(fields y).2,map_add,map_smul,map_smul,w,ax]
      ext i;fin_cases i <;> simp (config:={decide:=true}) [K,basisVector] <;> field_simp [live] <;> ring
    · change fderiv ℝ L y n=dot n n • basisVector 0
      rw [nzsq,rate,show n=K • crossProduct (cylinderTurn Z C y) Z from area _,map_smul,rad]
      ext i;fin_cases i <;> simp (config:={decide:=true}) [basisVector] <;> ring
  · filter_upwards [labels] with y h
    obtain ⟨sq,angle,height⟩:=cylinder_rate_readback (r:=r) live (T y)
    change r^2+2*L y 0/K=(T y 0)^2 at sq
    change k*L y 1+d*L y 2=T y 1 at angle
    change a*L y 1+b*L y 2=T y 2 at height
    dsimp only
    change 0<r^2+2*L y 0/K ∧ _
    rw [sq];refine ⟨sq_pos_of_pos h.1,?_⟩
    rw [Real.sqrt_sq h.1.le,angle,height];exact h.2.1.symm

/-- Every regular commuting Euclidean pair admits the three coordinate
readings with one of the two explicit reconstruction formulas. -/
theorem commuting_orbit_coordinates {P R : KillingData} {z : V} (comm : P.commutator R=0)
    (ind : crossProduct (P.field z) (R.field z)≠0) :
    ∃ L : V→V,orbitLabelJet P R z L ∧ orbitReconstruction P R z L := by
  rcases commuting_rigid_orbit_forms comm ind with ⟨p,r⟩ | ⟨Z,C,k,d,a,b,unit,live,fields⟩
  · exact plane_orbit_coordinates z p r ind
  · exact cylinder_orbit_coordinates unit live fields ind
end
end Ericksen.Variable
