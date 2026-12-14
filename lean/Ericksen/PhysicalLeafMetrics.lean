import Ericksen.PhysicalCyclicCoframe
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Phase Ericksen.Plane
  Ericksen.Plane.Dilation Ericksen.Plane.CylinderModes Ericksen.Compatibility
open scoped ContDiff
noncomputable section

/-- The diagonal weighted ruler measured in the spatial unit principal frame. -/
def leafPrincipalMetric (U : Mat) (w S T : V) : ℝ :=
  ∑ i,w i*(U.transpose.mulVec S i)*(U.transpose.mulVec T i)

/-- Conjugating the diagonal metric gives exactly the three weighted
products of the director readings. -/
theorem principal_metric_contraction (U : Mat) (w S T : V) :
    dot ((BlockStress.conjugate U (diagonal w)).mulVec S) T=leafPrincipalMetric U w S T := by
  change dotProduct ((U*diagonal w*U.transpose).mulVec S) T=_
  rw [←mulVec_mulVec,←mulVec_mulVec,dotProduct_comm,dotProduct_mulVec,←mulVec_transpose]
  unfold leafPrincipalMetric dotProduct
  exact Finset.sum_congr rfl fun i _=>by rw [mulVec_diagonal];ring

/-- Unweighted and reciprocally weighted rulers arise from the original
spatial metric and the actual inverse placement of the physical chart. -/
theorem measured_leaf_rulers {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) :
    ∀ᶠ y in 𝓝 f.point,∀ S T,dot S T=leafPrincipalMetric (f.axes y) (fun _=>1) S T ∧
      Tilt.derivativeMetric (inverseCoord f.chart) y S T=leafPrincipalMetric (f.axes y) (fun i=>(d i)⁻¹) S T := by
  filter_upwards [f.frame,pole_inverse_gram_labels pos f,
    f.chart.openTarget.mem_nhds (f.chart.mapsTo _ f.chart.hasBase)] with y h gram hy
  intro S T
  have un : BlockStress.conjugate (f.axes y) (diagonal (fun _=>1))=1 := by
    unfold BlockStress.conjugate;rw [Matrix.diagonal_one,mul_one];exact mul_eq_one_comm.mp h.2.1
  have dg : DifferentiableAt ℝ (inverseCoord f.chart) y := (f.chart.smoothInverse.contDiffAt (f.chart.openTarget.mem_nhds hy)).differentiableAt (by decide)
  constructor
  · simpa only [un,one_mulVec] using principal_metric_contraction (f.axes y) (fun _=>1) S T
  rw [←principal_metric_contraction,←gram]
  unfold Tilt.derivativeMetric pullMetric;rw [chartJac_eq dg,←mat_action,←mat_action]
  change dotProduct ((jac _ y).mulVec S) ((jac _ y).mulVec T)=_
  rw [dotProduct_mulVec,←mulVec_transpose,mulVec_mulVec];rfl

/-- Common leaf readings determine every bilinear entry of either ruler.
The zero-sum normalization makes the three lengths have product one. -/
theorem physical_leaf_metric_formula (A : V → Mat) (p : Fin 3 → V → ℝ) (F : Chart)
    {P Q : V → ℝ} {y : V} (sum : p 0 (placed F y)+p 1 (placed F y)+p 2 (placed F y)=0)
    (read : leafReadings (fun j=>pressureLeafForm (principalColumn A j) (p j)) (placed F) P Q y)
    (w S T : V) :
    leafPrincipalMetric (A (placed F y)) w (fderiv ℝ (placed F) y S) (fderiv ℝ (placed F) y T)=
      fullLeafMetric (fun x=> -p 0 (placed F x)) (fun x=> -p 2 (placed F x)) P Q w y S T := by
  let z:=placed F y
  let b (v : V):=(![v 0,v 1+P y*v 0,v 2+Q y*v 0] : V)
  have row (i : Fin 3) (v : V) : (A z).transpose.mulVec (fderiv ℝ (placed F) y v) i=
      Real.exp (-p i z)* b v i := by
    have r : leafPull (placed F) (pressureLeafForm (principalColumn A i) (p i)) y v=b v i := by
      fin_cases i;exact (read v).1;exact (read v).2.1;exact (read v).2.2
    change axisForm (Real.exp (p i z) • principalColumn A i z) _=_ at r
    rw [axisForm_apply] at r
    change dotProduct (_ • _) _=_ at r
    rw [smul_dotProduct] at r
    have coords : (A z).transpose.mulVec (fderiv ℝ (placed F) y v) i=
        dotProduct (principalColumn A i z) (fderiv ℝ (placed F) y v) := by simp [mulVec,dotProduct,principalColumn_apply]
    rw [coords,←r,Real.exp_neg];change _=(Real.exp (p i z))⁻¹*(Real.exp (p i z)*_)
    rw [inv_mul_cancel_left₀ (Real.exp_ne_zero _)];rfl
  have sq (x : ℝ) : Real.exp (2*(-x))=Real.exp (-x)*Real.exp (-x) := by rw [two_mul,Real.exp_add]
  have mid : -(2*(-p 0 z)+2*(-p 2 z))=2*(-p 1 z) := by linarith only [sum]
  unfold leafPrincipalMetric fullLeafMetric;change (∑ i,w i*((A z).transpose.mulVec (fderiv ℝ (placed F) y S) i)*((A z).transpose.mulVec (fderiv ℝ (placed F) y T) i))=w 0*Real.exp (2*(-p 0 z))*_ *_+w 1*Real.exp (-(2*(-p 0 z)+2*(-p 2 z)))*_ *_+w 2*Real.exp (2*(-p 2 z))*_ *_
  simp only [row,Fin.sum_univ_three,mid,sq]
  change w 0*(Real.exp (-p 0 z)*S 0)*(Real.exp (-p 0 z)*T 0)+
    w 1*(Real.exp (-p 1 z)*(S 1+P y*S 0))*(Real.exp (-p 1 z)*(T 1+P y*T 0))+
    w 2*(Real.exp (-p 2 z)*(S 2+Q y*S 0))*(Real.exp (-p 2 z)*(T 2+Q y*T 0))=_
  ring
end
end Ericksen.OneTwist
