import Ericksen.StableRadialJetTower

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Filter Topology Asymptotics
variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "EndR" => E →L[ℝ] E

def chartSeries (J : D →L[ℝ] E) (B : D →L[ℝ] D →L[ℝ] E) (P : (n : ℕ) → D [×(n+3)]→L[ℝ] E) :
    FormalMultilinearSeries ℝ D E
  | 0 => 0
  | 1 => (continuousMultilinearCurryFin1 ℝ D E).symm J
  | 2 => ((continuousMultilinearCurryFin1 ℝ D E).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp B).uncurryLeft
  | n+3 => P n

theorem chartSeries_base (J : D →L[ℝ] E) (B : D →L[ℝ] D →L[ℝ] E) (P : (n : ℕ) → D [×(n+3)]→L[ℝ] E) :
    (chartSeries J B P).partialSum 3=jetChart J B := by
  funext v
  simp [FormalMultilinearSeries.partialSum, Finset.sum_range_succ, chartSeries,jetChart]
  rfl

/-- The formal series certificate uses one fixed quadratic coefficient and every truncation.
It makes sense even at radius zero. -/
def formalStableChart (A : EndR) (Q : slowSpace A →L[ℝ] slowSpace A →L[ℝ] fastSpace A) (R : E → E)
    (p : FormalMultilinearSeries ℝ (stableDomain A) E) : Prop :=
  p 0=0 ∧ (∀ v : stableDomain A, p 1 (fun _ => v)=v.1.val+v.2.val) ∧
    ∀ j, jetOrder (normalDefect A Q R (p.partialSum (j+3))) (j+3)

theorem stable_formal_series_exists [CompleteSpace E] (A : EndR) (split : radialSplit A) {R : E → E}
    (hr : AnalyticAt ℝ R 0) (der : fderiv ℝ R 0=A) (T : E →L[ℝ] E →L[ℝ] E)
    (taylor : jetOrder (fun u => R u-(A u+T u u)) 3) :
    ∃ p : FormalMultilinearSeries ℝ (stableDomain A) E, p.partialSum 3=stableJetChart A T ∧
      formalStableChart A (stableResonance A split T) R p := by
  classical
  obtain ⟨F,base,inc,err⟩ := stable_radial_jet_tower A split hr der T taylor
  choose P hP using inc
  let p := chartSeries (slowInput A+fastInput A) (stableCorrection A T (slowInput A) (fastInput A)) P
  have start : p.partialSum 3=stableJetChart A T := chartSeries_base _ _ _
  have eq (j : ℕ) : p.partialSum (j+3)=F j := by
    induction j with
    | zero => exact start.trans base.symm
    | succ j ih =>
      funext v
      rw [hP,←ih]
      change (∑ k ∈ Finset.range ((j+3)+1),p k fun _ => v)=_
      rw [Finset.sum_range_succ]; rfl
  exact ⟨p,start,rfl,fun _ => rfl,fun j => eq j ▸ (err j).2.2.2⟩
end
end Ericksen.Plane.CylinderModes
