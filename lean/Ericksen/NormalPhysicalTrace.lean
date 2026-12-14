import Ericksen.NormalShapeColumns
import Ericksen.DirectorPressureTransport
namespace Ericksen.Repeated
open Filter Topology Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane
noncomputable section

private theorem diagonal_cycle (A B : V →L[ℝ] V) :
    ∑ i, A (B (basisVector i)) i = ∑ i, B (A (basisVector i)) i := by
  have expand (F : V →L[ℝ] V) (v : V) (i : Fin 3) : F v i=∑ j,v j*F (basisVector j) i := by
    conv_lhs => rw [←basis_sum v,map_sum]
    simp [Finset.sum_apply,smul_eq_mul]
  simp only [expand A (B _) _,expand B (A _) _]
  rw [Finset.sum_comm];simp [mul_comm]

/-- The ambient divergence of a physical unit director equals the trace of the
two-dimensional mixed shape measured in arbitrary normal coordinates. -/
theorem normal_physical_trace {X n : V → V} {L : V → ℝ} {z : V}
    (dx : DifferentiableAt ℝ X z) (dn : DifferentiableAt ℝ n (X z))
    (cx : normalChart X (n ∘ X) L z) (inj : Function.Injective (fderiv ℝ X z)) :
    vectorDiv n (X z)= shapeColumn X (n ∘ X) 1 z 1 + shapeColumn X (n ∘ X) 2 z 2 := by
  let D := fderiv ℝ X z
  let A := fderiv ℝ n (X z)
  have invert : D.IsInvertible:=normal_immersion_invertible inj
  have right (v : V) : D (D.inverse v)=v := (invert.inverse_apply_eq.mp rfl).symm
  have read (i : Fin 3) : partialD i (fun u=>n u i) (X z)=A (basisVector i) i := by
    unfold partialD;rw [(hasFDerivAt_pi'.mp dn.hasFDerivAt i).fderiv];rfl
  have shape (i : Fin 3) : shapeColumn X (n ∘ X) i z = D.inverse (A (D (basisVector i))) := by
    unfold shapeColumn pd;rw [fderiv_comp z dn dx];rfl
  have cyc:=diagonal_cycle D.inverse (A.comp D)
  simp only [ContinuousLinearMap.comp_apply,right] at cyc
  have zero: D.inverse (A (D (basisVector 0))) 0=0 :=
    (shape 0) ▸ (shape_column_expansion (dn.comp z dx) cx inj 0).1
  unfold vectorDiv
  simp only [read,shape]
  rw [←cyc,Fin.sum_univ_three,zero,zero_add]

end
end Ericksen.Repeated
