import Ericksen.MaterialDoubleAxis
namespace Ericksen.Repeated
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Phase Ericksen.Plane
open scoped ContDiff
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Directional derivative in a fixed Cartesian vector, with arbitrary
codomain. The vector need not be a coordinate direction. -/
def axisJet (v : V) (f : V→E) (y : V) := fderiv ℝ f y v

/-- A constant Cartesian direction costs one derivative. -/
theorem axis_jet_regular {f : V→E} {x : V} {k : ℕ} (s : ContDiffAt ℝ (k+1 : ℕ) f x) (v : V) :
    ContDiffAt ℝ k (axisJet v f) x := (s.fderiv_right (m:=k) (by simp)).clm_apply contDiffAt_const

/-- Two constant directional derivatives commute for a C² map. -/
theorem axis_jet_commute {f : V→E} {x : V} (s : ContDiffAt ℝ 2 f x) (u v : V) :
    axisJet u (axisJet v f) x=axisJet v (axisJet u f) x := by
  have d:=(s.fderiv_right (m:=1) (by decide)).differentiableAt (by decide)
  have jet (a b : V) : axisJet a (axisJet b f) x=fderiv ℝ (fderiv ℝ f) x a b:=by
    unfold axisJet;rw [fderiv_clm_apply d (differentiableAt_const _)];simp
  rw [jet,jet];exact s.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField]) u v

/-- Metric pairings of the two physical derivatives are the ordinary
Cartesian pairings with the Gram matrix. -/
theorem axis_jet_gram {f : V→V} {x : V} (d : DifferentiableAt ℝ f x) (u v : V) :
    dot (axisJet u f x) (axisJet v f x)=dot ((pullMetric f x).mulVec u) v := by
  change dotProduct (fderiv ℝ f x u) (fderiv ℝ f x v)=dotProduct _ _
  rw [←mat_action,←mat_action,pullMetric,chartJac_eq d,←mulVec_mulVec, dotProduct_comm _ v,dotProduct_mulVec,←mulVec_transpose,dotProduct_comm]

/-- Constant axial Gram pairings make each straight material axial line
a straight line in the other flat development as well. -/
theorem axis_jet_geodesic {F : V→V} {x d : V} {m : ℝ} (sf : ContDiffAt ℝ 2 F x) (sur : Function.Surjective (fderiv ℝ F x))
    (axis : ∀ᶠ q in 𝓝 x,(pullMetric F q).mulVec d=m • d) : axisJet d (axisJet d F) x=0 := by
  have pair (w u : V) : dot (axisJet w (axisJet d F) x) (axisJet u F x)+dot (axisJet d F x) (axisJet w (axisJet u F) x)=0:=by
    have eq : (fun z=>dot (axisJet d F z) (axisJet u F z)) =ᶠ[𝓝 x] fun _=>dot (m • d) u:=by
      filter_upwards [axis,sf.eventually (by decide)] with z h s
      rw [axis_jet_gram (s.differentiableAt (by decide)),h]
    have a:=DFunLike.congr_fun (eq.fderiv_eq (𝕜:=ℝ)) w
    rw [cone_pair_derivative ((axis_jet_regular (k:=1) sf d).differentiableAt (by decide)) ((axis_jet_regular (k:=1) sf u).differentiableAt (by decide))] at a
    simpa only [fderiv_const,ContinuousLinearMap.zero_apply] using a
  obtain ⟨u,h⟩:=sur (axisJet d (axisJet d F) x)
  have a:=pair d u;have b:=pair u d
  rw [axis_jet_commute sf d u,show dot (axisJet d F x) (axisJet u (axisJet d F) x)=dot (axisJet u (axisJet d F) x) (axisJet d F x) from dotProduct_comm ..] at a
  rw [show dot (axisJet d F x) (axisJet u (axisJet d F) x)=dot (axisJet u (axisJet d F) x) (axisJet d F x) from dotProduct_comm ..] at b
  rw [show axisJet u F x=axisJet d (axisJet d F) x from h] at a
  exact dotProduct_self_eq_zero.mp (show dot (axisJet d (axisJet d F) x) (axisJet d (axisJet d F) x)=0 by linarith only [a,b])

end
end Ericksen.Repeated
