import Ericksen.AnalyticConstraintSystem

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame Ericksen.Plane.Dilation
open scoped ContDiff
noncomputable section

open Ericksen.Repeated

/-- Ball form of the external analytic interior principle needed here.
D is any analytic scalar constraint on the first jet, with arbitrary
level d. The multiplier enters through its actual gradient. The premises
state weighted Hölder control, both PDE rows, real coercivity, and the
complex root counts with multiplicity. This proposition is a restricted
instance of the cited interior theorem. It is an explicit parameter. -/
def analyticConstraintInterior : Prop :=
  ∀ (D : (Fin 3→V)→ℝ) (d : ℝ) (F : V→V) (P : V→ℝ) (x : V) (r C c : ℝ),
    (∀ J,AnalyticAt ℝ D J) → 0<r → 0≤C → 0<c →
    ContDiffOn ℝ 2 F (Metric.ball x r) → ContDiffOn ℝ 1 P (Metric.ball x r) →
    (∀ y∈Metric.ball x r,∀ z∈Metric.ball x r,
      ‖fderiv ℝ (fderiv ℝ F) y-fderiv ℝ (fderiv ℝ F) z‖≤C*dist y z^(1/2:ℝ) ∧
      ‖fderiv ℝ P y-fderiv ℝ P z‖≤C*dist y z^(1/2:ℝ)) →
    (∀ y∈Metric.ball x r,
      constraintResidual D d (chartJac F y) (placementLaplacian F y) (fun j=>partialD j P y)=(0,0) ∧
      (∀ ξ : V,c*(dot ξ ξ)^3≤(mixedSymbol (dot ξ ξ) ((constraintGradient D (chartJac F y)).mulVec ξ)).det) ∧
      ∀ a b : V,b≠0 → (∀ k : ℝ,a≠k • b) →
        let A:=constraintGradient D (chartJac F y)
        let L:=mixedSymbol (normPencil a b) (covectorPencil (A.mulVec a) (A.mulVec b))
        (L.det.roots.filter (fun z=>0<z.im)).card=3 ∧ (L.det.roots.filter (fun z=>z.im<0)).card=3) →
    AnalyticAt ℝ F x

/-- All hypotheses of the external analytic constraint principle hold on
one smaller material ball for the measured determinant system. In
particular only the generic interior theorem is passed by the caller. -/
theorem mixed_of_analytic_constraint_interior (interior : analyticConstraintInterior) :
    mixedInteriorRegularity := by
  intro F P x sf sp sys
  have vol := sys.mono fun y h=>sub_eq_zero.mp (congrArg Prod.snd h)
  obtain ⟨a,C,pa,pc,holder⟩:=weighted_holder_ball sf sp
  obtain ⟨b,c,pb,pe,coerc⟩:=uniform_mixed_symbol_lower_bound sf vol
  obtain ⟨r,pr,region⟩:=Metric.mem_nhds_iff.mp (inter_mem (Metric.ball_mem_nhds x pa)
    (inter_mem (Metric.ball_mem_nhds x pb) (sys.and ((sf.eventually (by decide)).and (sp.eventually (by decide))))))
  apply interior (fun A : Fin 3→V=>(Matrix.of A).det) 1 F P x r C c determinant_jet_analytic pr pc pe
  · intro y hy;exact ((region hy).2.2.2.1.of_le (by decide)).contDiffWithinAt
  · intro y hy;exact ((region hy).2.2.2.2.of_le (by decide)).contDiffWithinAt
  · intro y hy z hz;exact holder y (Metric.ball_subset_closedBall (region hy).1)
      z (Metric.ball_subset_closedBall (region hz).1) _ (by norm_num) (by norm_num)
  · intro y hy
    obtain ⟨_,yb,eq,_,_⟩:=region hy
    have d : (chartJac F y).det=1 := sub_eq_zero.mp (congrArg Prod.snd eq)
    rw [determinant_constraint_residual,determinant_constraint_gradient]
    exact ⟨eq,coerc y yb,fun _ _ nb ind=>neo_hookean_pencil_split d nb ind⟩

end
end Ericksen.Variable
