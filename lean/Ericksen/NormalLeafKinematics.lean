import Ericksen.NormalChartCalculus
namespace Ericksen.Repeated
open Filter Topology Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane
open scoped ContDiff
noncomputable section

/-- The second fundamental form in normal coordinates, with the paper's positive derivative convention. -/
def leafII (X N : V → V) (i j : Fin 3) (y : V) := dot (pd i N y) (pd j X y)

/-- The normal derivative of any coordinate tangent is the sum of a normal lapse derivative
and the corresponding derivative of the unit normal. -/
theorem normal_mixed_velocity {X N : V → V} {L : V → ℝ} {z : V}
    (sx : ContDiffAt ℝ 2 X z) (dn : DifferentiableAt ℝ N z) (dl : DifferentiableAt ℝ L z)
    (chart : normalChart X N L z) (i : Fin 3) :
    pd 0 (pd i X) z = pd i L z • N z + L z • pd i N z := by
  rw [normal_pd_commute sx 0 i,pd_congr (chart.mono fun _ h=>h.2.2.1) i,normal_pd_smul dl dn]

/-- All derivatives of the unit normal are tangent. -/
theorem normal_derivative_tangent {X N : V → V} {L : V → ℝ} {z : V}
    (dn : DifferentiableAt ℝ N z) (chart : normalChart X N L z) (i : Fin 3) :
    dot (pd i N z) (N z)=0 := by
  have e:=pd_congr (chart.mono fun _ h=>h.2.1) i
  rw [normal_pd_dot dn dn] at e
  have one : pd i (fun _ : V=>(1:ℝ)) z=0 := by simp [pd]
  rw [one,show dot (N z) (pd i N z)=dot (pd i N z) (N z) from dotProduct_comm ..] at e
  linarith

/-- The normal acceleration is the negative leaf gradient of the lapse, measured on each tangent. -/
theorem normal_rate_reading {X N : V → V} {L : V → ℝ} {z : V}
    (sx : ContDiffAt ℝ 2 X z) (dn : DifferentiableAt ℝ N z) (dl : DifferentiableAt ℝ L z)
    (chart : normalChart X N L z) (i : Fin 3) (hi : i≠0) :
    dot (pd 0 N z) (pd i X z) = -pd i L z := by
  have e:=pd_congr (chart.mono fun _ h=>h.2.2.2 i hi) 0
  rw [normal_pd_dot dn ((normal_pd_regular (k:=1) sx i).differentiableAt (by decide)),
    normal_mixed_velocity sx dn dl chart i] at e
  have tan : dot (N z) (pd i N z)=0 := (dotProduct_comm ..).trans (normal_derivative_tangent dn chart i)
  change _ + dotProduct _ (_+_) = _ at e
  rw [dotProduct_add,dotProduct_smul,dotProduct_smul,show dotProduct (N z) (N z)=1 from chart.self_of_nhds.2.1,
    show dotProduct (N z) (pd i N z)=0 from tan] at e
  simp [pd,smul_eq_mul] at e ⊢;linarith

/-- The tangent second form is symmetric and is measured by the normal projection of the coordinate Hessian. -/
theorem normal_second_form {X N : V → V} {L : V → ℝ} {z : V}
    (sx : ContDiffAt ℝ 2 X z) (dn : DifferentiableAt ℝ N z) (chart : normalChart X N L z)
    {i j : Fin 3} (hi : i≠0) (hj : j≠0) :
    leafII X N i j z = -dot (N z) (pd i (pd j X) z) ∧ leafII X N i j z = leafII X N j i z := by
  have read (a b : Fin 3) (hb : b≠0) : leafII X N a b z = -dot (N z) (pd a (pd b X) z) := by
    have e:=pd_congr (chart.mono fun _ h=>h.2.2.2 b hb) a
    rw [normal_pd_dot dn ((normal_pd_regular (k:=1) sx b).differentiableAt (by decide))] at e
    change _ + _ = pd a (fun _ : V=>(0:ℝ)) z at e
    rw [show pd a (fun _ : V=>(0:ℝ)) z=0 by simp [pd]] at e
    unfold leafII;linarith
  exact ⟨read i j hj,by rw [read i j hj,read j i hi,normal_pd_commute sx i j]⟩

/-- The normal derivative of the common horizontal metric is twice the lapse times the second form. -/
theorem normal_leaf_metric_rate {X N : V → V} {L : V → ℝ} {z : V}
    (sx : ContDiffAt ℝ 2 X z) (dn : DifferentiableAt ℝ N z) (dl : DifferentiableAt ℝ L z)
    (chart : normalChart X N L z) {i j : Fin 3} (hi : i≠0) (hj : j≠0) :
    pd 0 (metricEntry X i j) z = 2*L z*leafII X N i j z := by
  have di (a : Fin 3):= (normal_pd_regular (k:=1) sx a).differentiableAt (by decide)
  change pd 0 (fun y=>dot (pd i X y) (pd j X y)) z=_
  rw [normal_pd_dot (di i) (di j),normal_mixed_velocity sx dn dl chart i,
    normal_mixed_velocity sx dn dl chart j]
  have orth (a : Fin 3) (ha : a≠0) : dotProduct (N z) (pd a X z)=0:=chart.self_of_nhds.2.2.2 a ha
  change dotProduct (_+_) _ + dotProduct _ (_+_) = _
  rw [add_dotProduct,dotProduct_add,smul_dotProduct,smul_dotProduct,dotProduct_smul,dotProduct_smul,
    orth j hj,dotProduct_comm (pd i X z) (N z),orth i hi,dotProduct_comm (pd i X z) (pd j N z)]
  change _ + _ + (_ + L z * leafII X N j i z) = _
  rw [←(normal_second_form sx dn chart hi hj).2]; change _ + L z*leafII X N i j z + (_+_) = _
  simp only [smul_eq_mul,mul_zero];ring

end
end Ericksen.Repeated
