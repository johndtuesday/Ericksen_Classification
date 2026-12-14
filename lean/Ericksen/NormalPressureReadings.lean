import Ericksen.NormalPhysicalTrace
namespace Ericksen.Repeated
open Filter Topology Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane
open scoped ContDiff
noncomputable section

/-- Pulling back the actual projector pressure gives the two tangential lapse
readings and the normal trace reading in the same physical chart. -/
theorem normal_pressure_readings {X n : V → V} {p L : V → ℝ} {z : V}
    (sx : ContDiffAt ℝ 2 X z) (dn : DifferentiableAt ℝ n (X z)) (dl : DifferentiableAt ℝ L z)
    (cx : normalChart X (n ∘ X) L z) (inj : Function.Injective (fderiv ℝ X z))
    (bal : pressureBalances (Tilt.tensor n n) p (X z)) :
    (∀ i : Fin 3,i≠0 → L z*pd i (p ∘ X) z = -pd i L z) ∧
      pd 0 (p ∘ X) z=L z*(shapeColumn X (n ∘ X) 1 z 1+shapeColumn X (n ∘ X) 2 z 2) := by
  let N:=n ∘ X
  have dx:=sx.differentiableAt (by decide)
  have dN : DifferentiableAt ℝ N z:=dn.comp z dx
  have chart:=cx.self_of_nhds
  obtain ⟨dp,force⟩:=(pressure_reads_force bal).self_of_nhds
  have normal : pd 0 N z = L z • Tilt.dir n n (X z) := by
    change (fderiv ℝ (n ∘ X) z) (basisVector 0)=_
    rw [fderiv_comp z dn dx,ContinuousLinearMap.comp_apply,
      show fderiv ℝ X z (basisVector 0)=L z • n (X z) from chart.2.2.1,map_smul];rfl
  have read (i : Fin 3) : L z*pd i (p ∘ X) z =
      dot (pd 0 N z) (pd i X z)+L z*vectorDiv n (X z)*dot (N z) (pd i X z) := by
    rw [normal]
    unfold pd
    rw [fderiv_comp z dp dx,ContinuousLinearMap.comp_apply,force,Tilt.tensor_force n n dn dn]
    change _ * dotProduct (_+_) _ = dotProduct (_ • _) _ + _ * dotProduct _ _
    rw [add_dotProduct,smul_dotProduct,smul_dotProduct];simp only [smul_eq_mul,N,Function.comp_apply];ring
  constructor
  · intro i hi; rw [read,normal_rate_reading sx dN dl cx i hi,chart.2.2.2 i hi,mul_zero,add_zero]
  · have e:=read 0
    have vanish : dot (pd 0 N z) (N z)=0:=normal_derivative_tangent dN cx 0
    rw [chart.2.2.1,show dot (pd 0 N z) (L z • N z)=L z*dot (pd 0 N z) (N z) from dotProduct_smul ..,
      show dot (N z) (L z • N z)=L z*dot (N z) (N z) from dotProduct_smul ..,
      vanish,show dot (N z) (N z)=1 from chart.2.1,mul_zero,zero_add,mul_one,
      normal_physical_trace dx dn cx inj] at e
    apply mul_left_cancel₀ chart.1.ne'
    linarith only [e]

end
end Ericksen.Repeated
