import Ericksen.LeafMetricTwoJets
import Ericksen.CartesianMetricGaussRow

namespace Ericksen.OneTwist
open Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane
  Ericksen.Frame Ericksen.Compatibility Ericksen.Plane.CylinderModes
open scoped ContDiff
noncomputable section

/-- Twice the first-kind connection coefficient in a measured metric jet. -/
def leafFirstKind (g : Fin 3 → Fin 3 → LeafJet) (i j k : Fin 3) : ℝ :=
  (g j k).grad i+(g i k).grad j-(g i j).grad k

/-- The derivative of the doubled first-kind coefficient in a constant chart direction. -/
def leafFirstRate (g : Fin 3 → Fin 3 → LeafJet) (a i j k : Fin 3) : ℝ :=
  (g j k).hess a i+(g i k).hess a j-(g i j).hess a k

/-- A flat metric curvature row with all indices lowered and factor four
retained. The coordinate Gram must be diagonal only at the point of evaluation. -/
def leafCurvature (g : Fin 3 → Fin 3 → LeafJet) (w : V) (i j k l : Fin 3) : ℝ :=
  2*(leafFirstRate g j i k l-leafFirstRate g i j k l)-
    ∑ m,(leafFirstKind g i k m*leafFirstKind g j l m-leafFirstKind g j k m*leafFirstKind g i l m)/w m

/-- Every lowered curvature row vanishes for the Gram jet of an actual
Euclidean placement with nonzero orthogonal coordinate columns at the mark.
No diagonal restriction is required on a neighborhood. -/
theorem developed_metric_curvature_rows {f : V → V} {z : V} {w : V}
    (near : ∀ᶠ x in 𝓝 z,ContDiffAt ℝ ∞ f x)
    (frame : gram (fun i=>pd i f z) w) (unit : ∀ i,w i≠0) (i j k l : Fin 3) :
    leafCurvature (fun a b=>leafJet (metricEntry f a b) z) w i j k l=0 := by
  let U := fun i => pd i f z
  let V₂ := fun i j => pd i (pd j f) z
  let g := fun a b => leafJet (metricEntry f a b) z
  have fk (i j l) : leafFirstKind g i j l=2*dot (V₂ i j) (U l) := (metric_first_kind near.self_of_nhds i j l).symm
  have rate (a i j l) : leafFirstRate g a i j l=
      2*(dot (pd a (pd i (pd j f)) z) (U l)+dot (V₂ i j) (V₂ a l)) := by
    have eq := near.mono fun x h => (metric_first_kind h i j l).symm
    have R:=pd_congr eq a
    have reg (s t) := (pd_smooth (coordinate_gram_smooth near.self_of_nhds s t) i).differentiableAt (by simp)
    have dj (s t n) : DifferentiableAt ℝ (pd n (metricEntry f s t)) z :=
      (pd_smooth (coordinate_gram_smooth near.self_of_nhds s t) n).differentiableAt (by simp)
    have si := (pd_smooth (pd_smooth near.self_of_nhds j) i).differentiableAt (by simp)
    have sl := (pd_smooth near.self_of_nhds l).differentiableAt (by simp)
    have prod := Tilt.dot_derivative (fun _=>basisVector a) _ _ si sl
    change pd a (fun y=>dot (pd i (pd j f) y) (pd l f y)) z=_ at prod
    change pd a (fun y=>pd i (metricEntry f j l) y+pd j (metricEntry f i l) y-pd l (metricEntry f i j) y) z=
      pd a (fun y=>2*dot (pd i (pd j f) y) (pd l f y)) z at R
    have dx : DifferentiableAt ℝ (fun y=>dot (pd i (pd j f) y) (pd l f y)) z :=
      DifferentiableAt.sum fun t _ => (differentiableAt_pi.mp si t).mul (differentiableAt_pi.mp sl t)
    have add := DFunLike.congr_fun ((((dj j l i).hasFDerivAt.add (dj i l j).hasFDerivAt).sub (dj i j l).hasFDerivAt).fderiv) (basisVector a)
    have mul := DFunLike.congr_fun (dx.hasFDerivAt.const_mul 2).fderiv (basisVector a)
    exact (add.symm.trans (R.trans mul)).trans (congrArg (2*·) prod)
  have expand (v t : Ericksen.Local.V) : dot v t=∑ m,dot v (U m)*dot t (U m)/w m := by
    conv_lhs => arg 1;rw [←ruler_expansion w U frame unit v]
    change dotProduct (∑ m,rulerCoords w U v m • U m) t=_
    have one (m) : dotProduct (rulerCoords w U v m • U m) t=dot v (U m)*dot t (U m)/w m := by
      rw [smul_dotProduct,dotProduct_comm (U m)];change (dot v (U m)/w m)*dot t (U m)=_;ring
    simp only [Fin.sum_univ_three,add_dotProduct,one]
  change leafCurvature g w i j k l=0
  simp only [leafCurvature,rate,fk,pd_commute (pd_smooth near.self_of_nhds k) j i]
  rw [expand (V₂ i k),expand (V₂ j k)]
  simp only [Fin.sum_univ_three];ring
end
end Ericksen.OneTwist
