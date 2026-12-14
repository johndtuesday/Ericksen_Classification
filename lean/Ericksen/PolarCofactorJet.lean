import Ericksen.PolarFrameContraction
import Ericksen.PolarPrincipalHessian

namespace Ericksen.Plane.Dilation
noncomputable section
open Filter Topology Local Cartesian Phase Frame Matrix CylinderModes

/-- The directional derivative of a matrix acting on a fixed vector is
the entrywise derivative contracted with that vector. -/
theorem matrix_jet_reading_action (M : V → Mat) {x : V}
    (reg : ∀ i a, DifferentiableAt ℝ (fun z => M z i a) x) (u v w : V) :
    matrixJetReading M x u v w = dotProduct u (fderiv ℝ (fun z => (M z).mulVec v) x w) := by
  let G := fun z => (M z).mulVec v
  have entry (i) : DifferentiableAt ℝ (fun z => G z i) x :=
    DifferentiableAt.sum (u := Finset.univ) fun a _ => (reg i a).mul_const (v a)
  have dG := differentiableAt_pi.mpr entry
  have comp (i) : fderiv ℝ (fun z => G z i) x w = (fderiv ℝ G x w) i := DFunLike.congr_fun ((hasFDerivAt_pi'.mp dG.hasFDerivAt i).fderiv) w
  unfold matrixJetReading dotProduct
  apply Finset.sum_congr rfl; intro i _
  change _ = u i * (fderiv ℝ G x w) i
  rw [←comp]
  change _ = u i * (fderiv ℝ (fun z => ∑ a, M z i a * v a) x w)
  rw [fderiv_sum (fun a _ => (reg i a).mul_const _), ContinuousLinearMap.sum_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a _
  rw [((reg i a).hasFDerivAt.mul_const (v a)).fderiv]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

private lemma action_diff (F : V → V) {x : V} (h : ContDiffAt ℝ 2 F x) (v : V) :
    DifferentiableAt ℝ (fun z => (chartJac F z).adjugate.mulVec v) x :=
  differentiableAt_pi.mpr fun i => DifferentiableAt.sum (u := Finset.univ) fun a _ => (cofactor_entry_diff h i a).mul_const (v a)

/-- In the material frame, differentiating the unit-volume inverse matrix
gives a minus sign and one inverse squared stretch in the output slot. -/
theorem pole_material_cofactor_reading {d : V} (f : BasedFrame d) (pos : ∀ i, 0 < d i)
    (inj : Function.Injective d) (i a j : Fin 3) :
    let x := f.chart.base.coords
    let F := placed f.chart
    let D := fun k => poleDirector f k x
    let A := fderiv ℝ F x
    matrixJetReading (fun z => (chartJac F z).adjugate) x (D i) (A (D a)) (D j) =
      -stretchHessian f i j a / d i := by
  intro x F D A
  let b := A (D a)
  let G := fun z => (chartJac F z).adjugate.mulVec b
  have rg : ContDiffAt ℝ 2 F x :=
    (f.chart.smooth.contDiffAt (f.chart.openSource.mem_nhds f.chart.hasBase)).of_le (by decide)
  obtain ⟨N, op, base, sub, vol⟩ := f.inc.1
  have rel : ∀ᶠ z in 𝓝 x, fderiv ℝ F z (G z) = b := by
    filter_upwards [op.mem_nhds base] with z hz
    have df : DifferentiableAt ℝ F z :=
      (f.chart.smooth.contDiffAt (f.chart.openSource.mem_nhds (sub hz))).differentiableAt (by simp)
    have det : (jac F z).det = 1 := vol _ hz
    rw [←mat_action]; change (jac F z).mulVec ((chartJac F z).adjugate.mulVec b) = b
    rw [chartJac_eq df, mulVec_mulVec, mul_adjugate, det, one_smul, one_mulVec]
  have atx : G x = D a := by
    have det : (jac F x).det = 1 := vol _ base
    change (chartJac F x).adjugate.mulVec (fderiv ℝ F x (D a)) = _
    rw [chartJac_eq (rg.differentiableAt (by decide)), ←mat_action, mulVec_mulVec, adjugate_mul, det, one_smul, one_mulVec]
  have der := derivative_of_related_field F G (fun _ => b) x rg (action_diff F rg b)
    (differentiableAt_const _) rel (D j)
  rw [fderiv_const, atx] at der
  have pair := congrArg (dotProduct (A (D i))) der
  change dotProduct (A (D i)) 0 = dotProduct (A (D i)) (A (fderiv ℝ G x (D j)) + _) at pair
  have pairing (w : V) : dotProduct (A (D i)) (A w) = d i * dotProduct w (D i) := by
    rw [←marked_strain_pairing f (D i) w, dotProduct_comm]; exact marked_strain_components f pos inj w i
  rw [dotProduct_zero, dotProduct_add, pairing] at pair
  rw [matrix_jet_reading_action _ (cofactor_entry_diff rg)]
  apply (eq_div_iff (pos i).ne').mpr
  change dotProduct (D i) (fderiv ℝ G x (D j)) * d i = - stretchHessian f i j a
  rw [dotProduct_comm (D i)]
  change 0 = d i * _ + stretchHessian f i j a at pair
  linear_combination -pair

/-- In the current frame the inverse adjugate is the forward derivative
composed with the inverse placement. Differentiation along A eⱼ thus
recovers the forward weighted Hessian with input eⱼ. -/
theorem pole_spatial_cofactor_reading {d : V} (f : BasedFrame d) (i a j : Fin 3) :
    let x := f.chart.base.coords
    let F := placed f.chart
    let D := fun k => poleDirector f k x
    let A := fderiv ℝ F x
    matrixJetReading (fun z => (chartJac (inverseCoord f.chart) z).adjugate) f.point
      (A (D i)) (D a) (A (D j)) = stretchHessian f i j a := by
  intro x F D A
  let c := f.chart
  let I := inverseCoord c
  let G := fun y => (chartJac I y).adjugate.mulVec (D a)
  have rg : ContDiffAt ℝ 2 F x := (c.smooth.contDiffAt (c.openSource.mem_nhds c.hasBase)).of_le (by decide)
  have ht := c.openTarget.mem_nhds (c.mapsTo _ c.hasBase)
  have ri : ContDiffAt ℝ 2 I f.point := (c.smoothInverse.contDiffAt ht).of_le (by decide)
  have rel : ∀ᶠ z in 𝓝 x, fderiv ℝ F z (D a) = G (F z) := by
    filter_upwards [c.openSource.mem_nhds c.hasBase, rg.continuousAt.tendsto.eventually (inverse_strain_germ c f.inc.1)] with z hz h
    have hy := c.mapsTo _ hz
    have inv := chart_forward_inverse_matrix c hy
    have atz : I (F z) = z := congrArg Material.coords (c.leftInv _ hz)
    change jac F (I (F z)) * jac I (F z) = 1 at inv
    rw [atz] at inv
    have eq := forward_eq_adjugate inv h.1
    change fderiv ℝ F z (D a) = (chartJac I (F z)).adjugate.mulVec (D a)
    have di : DifferentiableAt ℝ I (F z) := (c.smoothInverse.contDiffAt (c.openTarget.mem_nhds hy)).differentiableAt (by simp)
    rw [←mat_action, eq, chartJac_eq (F := I) (y := F z) di]
  have der := derivative_of_related_field F (fun _ => D a) G x rg (differentiableAt_const _)
    (action_diff I ri _) rel (D j)
  simp only [fderiv_const, ContinuousLinearMap.zero_apply, map_zero, zero_add] at der
  rw [matrix_jet_reading_action _ (cofactor_entry_diff ri)]
  change fderiv ℝ G (F x) (A (D j)) = A 0 + _ at der
  rw [map_zero, zero_add] at der
  exact congrArg (dotProduct (A (D i))) der

end
end Ericksen.Plane.Dilation
