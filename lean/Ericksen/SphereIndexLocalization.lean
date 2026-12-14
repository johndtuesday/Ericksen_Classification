import Ericksen.FiniteSphereEquator
import Ericksen.SingleZeroDiskIndex
import Ericksen.StereoCoordinateDerivative

namespace Ericksen.Plane.Dilation
noncomputable section
open Local Set Filter Topology Matrix
open scoped ComplexConjugate

/-- For an oriented orthogonal ruler, a physical unit point with zero
third ruler coordinate lies on the parametrized equator. -/
theorem stereo_equator_covers (U : Mat) (o : U.transpose*U=1) (x : V) (unit : dot x x=1)
    (zero : U.transpose.mulVec x 2=0) : ∃ z : ℂ,‖z‖=1 ∧ U.mulVec (stereoMark false z)=x := by
  let w:=U.transpose.mulVec x
  let z : ℂ:=⟨w 0,w 1⟩
  have back : U.mulVec w=x:=by dsimp [w];rw [mulVec_mulVec,mul_eq_one_comm.mp o,one_mulVec]
  have len : dot w w=1 := by
    change dotProduct (U.transpose.mulVec x) _=1
    rw [dotProduct_mulVec,←mulVec_transpose,transpose_transpose,mulVec_mulVec,mul_eq_one_comm.mp o,one_mulVec]
    exact unit
  have rim : ‖z‖=1 := by
    have hz : w 2=0:=zero
    have sq : ‖z‖^2=1:=by
      rw [Complex.sq_norm,Complex.normSq_apply]
      simpa [dot,Fin.sum_univ_three,hz,z] using len
    nlinarith only [sq,norm_nonneg z]
  refine ⟨z,rim,?_⟩
  rw [(stereo_equator_marks rim).1,←back]
  apply congrArg U.mulVec;ext i;fin_cases i
  · rfl
  · rfl
  · exact zero.symm

/-- The remaining localization statement for the manuscript's actual chart
index. For a zero-free equator, the winding on each disk equals the sum of
the given equatorial-ruler indices on that side. No total index appears. -/
def hemisphereIndexLocalization : Prop :=
  ∀ (A : V → V) (Z : Finset V) (i : V → ℤ) (U : Mat),
    (∀ x,dot x x=1 → ContDiffAt ℝ 1 A x) →
    (∀ x,dot x x=1 → dot x (A x)=0) →
    (∀ x,x∈Z ↔ dot x x=1 ∧ A x=0) →
    (∀ x∈Z,∃ Q : Mat,Q.transpose*Q=1 ∧ Q.det=1 ∧ regularShellMark 0 Q (Real.pi/2,0)=x ∧
      sphereVelocityIndex A Q (Real.pi/2,0) (i x)) →
    U.transpose*U=1 → U.det=1 →
    (∀ z : ℂ,‖z‖=1 → U.mulVec (stereoMark false z)∉Z) →
    ∀ s : Bool,hasCircleIndex (fun t=>stereoVelocity s (sphereFieldInRuler U A) (circleMap 0 1 t))
      (∑ x ∈ Z.filter (fun x=> if s then U.transpose.mulVec x 2<0 else 0<U.transpose.mulVec x 2),i x)

/-- The preceding release's sphere index formula follows from per-disk
localization. Equator selection, winding existence, the transition contribution
and partition of the exact zero list are all proved here. -/
theorem sphere_index_of_hemisphere_localization (localize : hemisphereIndexLocalization) : spherePoincareHopf := by
  classical
  intro A Z i reg tan zeros inds
  obtain ⟨U,n,s,o,det,free,hn,hs,total⟩:=finite_sphere_boundary_indices A Z
    (fun x hx=>(reg x hx).continuousAt.continuousWithinAt) tan zeros
  have side (x : V) (hx : x∈Z) : U.transpose.mulVec x 2 ≠ 0 := by
    intro zero
    obtain ⟨z,rim,eq⟩:=stereo_equator_covers U o x ((zeros x).mp hx).1 zero
    exact free z rim (eq.symm ▸ hx)
  let N:=fun x : V=>0<U.transpose.mulVec x 2
  have complementary : Z.filter (fun x=>U.transpose.mulVec x 2<0)=Z.filter (fun x=>¬N x) := by
    apply Finset.filter_congr; intro x hx
    exact ⟨fun h=>not_lt_of_ge h.le,fun h=>lt_of_le_of_ne (le_of_not_gt h) (side x hx)⟩
  have north:=circle_index_unique hn (localize A Z i U reg tan zeros inds o det free false)
  have south:=circle_index_unique hs (localize A Z i U reg tan zeros inds o det free true)
  change n=∑ x ∈ Z.filter N,i x at north
  change s=∑ x ∈ Z.filter (fun x=>U.transpose.mulVec x 2<0),i x at south
  rw [north,south,complementary,Finset.sum_filter_add_sum_filter_not] at total
  exact total

end
end Ericksen.Plane.Dilation
