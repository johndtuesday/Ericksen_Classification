import Ericksen.ScrewTranslationCylinder
import Ericksen.PlaneMetricJets

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Frame Phase Cartesian Matrix

/-- Six upper-triangular entries of the physical Cartesian Gram detect exact
material stationarity on the original open germ. -/
theorem material_stationary_iff_six_entries (c : Chart) (a : V) :
    materialMetricStationary c a ↔ ∀ᶠ x in 𝓝 c.base.coords,∀ i j : Fin 3,i≤j →
      fderiv ℝ (fun z => pullMetric (placed c) z i j) x a=0 := by
  let F := placed c
  have entry (x : V) (hx : x∈c.source) (i j : Fin 3) :
      Tilt.derivativeMetric F x (basisVector i) (basisVector j)=pullMetric F x i j :=
    metric_entry_eq ((c.smooth.contDiffAt (c.openSource.mem_nhds hx)).differentiableAt (by simp)) i j
  constructor
  · intro h
    filter_upwards [h,c.openSource.mem_nhds c.hasBase] with x hx mem
    intro i j _
    have eq : (fun z => Tilt.derivativeMetric F z (basisVector i) (basisVector j)) =ᶠ[𝓝 x]
        fun z => pullMetric F z i j := Filter.mem_of_superset (c.openSource.mem_nhds mem) fun z hz => entry z hz i j
    exact (DFunLike.congr_fun (eq.fderiv_eq (𝕜:=ℝ)) a).symm.trans (hx _ _)
  · intro h
    filter_upwards [h,c.openSource.mem_nhds c.hasBase] with x hx mem
    intro u v
    have zrow (i j : Fin 3) : fderiv ℝ (fun z => pullMetric F z i j) x a=0 := by
      rcases le_total i j with order|order
      · exact hx i j order
      · simpa only [show (fun z=>pullMetric F z i j)=(fun z=>pullMetric F z j i) from
          funext fun z=>pullMetric_symmetric F z i j] using hx j i order
    let G (i j : Fin 3) (z : V) := (u i*v j)*pullMetric F z i j
    have expansion : (fun z => Tilt.derivativeMetric F z u v) =ᶠ[𝓝 x] fun z => ∑ i,∑ j,G i j z := by
      filter_upwards [c.openSource.mem_nhds mem] with z hz
      change dotProduct (fderiv ℝ F z u) (fderiv ℝ F z v)=_
      conv_lhs => arg 1; arg 2; rw [←basis_sum u]
      conv_lhs => arg 2; arg 2; rw [←basis_sum v]
      have left (w : Fin 3 → V) (b : V) : dotProduct (∑ i,w i) b=∑ i,dotProduct (w i) b := by
        simp only [Fin.sum_univ_three,add_dotProduct]
      have right (b : V) (w : Fin 3 → V) : dotProduct b (∑ i,w i)=∑ i,dotProduct b (w i) := by
        simp only [Fin.sum_univ_three,dotProduct_add]
      simp only [map_sum,map_smul,left,right,smul_dotProduct,dotProduct_smul,smul_eq_mul]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      dsimp only [G]
      change v j*(u i*Tilt.derivativeMetric F z (basisVector i) (basisVector j))=_
      rw [entry z hz]; ring
    have smooth : ContDiffAt ℝ 2 F x := (c.smooth.contDiffAt (c.openSource.mem_nhds mem)).of_le (by decide)
    have dg (i j) : DifferentiableAt ℝ (G i j) x := (pullMetric_diff F smooth i j).const_mul _
    have dr (i) : DifferentiableAt ℝ (fun z => ∑ j,G i j z) x := DifferentiableAt.sum fun j _ => dg i j
    rw [expansion.fderiv_eq,fderiv_sum (fun i _ => dr i),ContinuousLinearMap.sum_apply]
    apply Finset.sum_eq_zero
    intro i _
    rw [fderiv_sum (fun j _ => dg i j),ContinuousLinearMap.sum_apply]
    apply Finset.sum_eq_zero
    intro j _
    simp [G,fderiv_const_mul (pullMetric_diff F smooth i j),zrow]

end
end Ericksen.Plane.CylinderModes
