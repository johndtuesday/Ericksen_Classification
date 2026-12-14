import Ericksen.OrthogonalNetFlatness
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Phase Ericksen.Plane
  Ericksen.Plane.Dilation Ericksen.Plane.CylinderModes Ericksen.Compatibility
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 2000000

/-- The six mixed curvature entries in the spatial orthonormal frame give
the six derivatives with distinct transverse labels in the first-order table. -/
theorem net_mixed_curvature_rows {B : Vec 6} {D : Fin 3 → Vec 6}
    (flat : ∀ i j k l,netCurvature (fun _=>1) B D i j k l=0) :
    D 0 0=B 5*(B 0+B 2) ∧ D 1 2= -B 4*(B 0+B 2) ∧
    D 1 3=B 1*(B 3+B 5) ∧ D 2 5= -B 0*(B 3+B 5) ∧
    D 2 4=B 2*(B 1+B 4) ∧ D 0 1= -B 3*(B 1+B 4) := by
  have mixed (i j k l : Fin 3) := flat i j k l
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · have h:=mixed 0 1 2 1
    norm_num [netCurvature,gamma,coeff,netBracketSlots,Fin.sum_univ_three,idx,finProdFinEquiv,smul_eq_mul] at h
    try simp only [show (![0,B 0,B 1] : V) 2=B 1 from rfl] at h
    linear_combination h
  · have h:=mixed 0 1 2 0
    norm_num [netCurvature,gamma,coeff,netBracketSlots,Fin.sum_univ_three,idx,finProdFinEquiv,smul_eq_mul] at h
    try simp only [show (![0,B 0,B 1] : V) 2=B 1 from rfl] at h
    linear_combination h
  · have h:=mixed 1 2 0 2
    norm_num [netCurvature,gamma,coeff,netBracketSlots,Fin.sum_univ_three,idx,finProdFinEquiv,smul_eq_mul] at h
    try simp only [show (![0,B 0,B 1] : V) 2=B 1 from rfl] at h
    linear_combination h
  · have h:=mixed 1 2 0 1
    norm_num [netCurvature,gamma,coeff,netBracketSlots,Fin.sum_univ_three,idx,finProdFinEquiv,smul_eq_mul] at h
    try simp only [show (![0,B 0,B 1] : V) 2=B 1 from rfl] at h
    linear_combination h
  · have h:=mixed 2 0 1 0
    norm_num [netCurvature,gamma,coeff,netBracketSlots,Fin.sum_univ_three,idx,finProdFinEquiv,smul_eq_mul] at h
    try simp only [show (![0,B 0,B 1] : V) 2=B 1 from rfl] at h
    linear_combination h
  · have h:=mixed 2 0 1 2
    norm_num [netCurvature,gamma,coeff,netBracketSlots,Fin.sum_univ_three,idx,finProdFinEquiv,smul_eq_mul] at h
    try simp only [show (![0,B 0,B 1] : V) 2=B 1 from rfl] at h
    linear_combination h

/-- Clearing the constant weights in the three sectional curvature
entries. Each row retains the derivative terms and all three quadratic
terms, including the complementary product of bends. -/
theorem net_sectional_curvature_rows {w : V} {B : Vec 6} {D : Fin 3 → Vec 6} (nz : ∀ i,w i≠0)
    (flat : ∀ i j k l,netCurvature w B D i j k l=0) :
    w 1*w 2*(D 0 5-B 5^2)-w 0*w 2*(D 1 4+B 4^2)+w 0*w 1*B 0*B 2=0 ∧
    w 2*w 0*(D 1 1-B 1^2)-w 1*w 0*(D 2 0+B 0^2)+w 1*w 2*B 3*B 5=0 ∧
    w 0*w 1*(D 2 2-B 2^2)-w 2*w 1*(D 0 3+B 3^2)+w 2*w 0*B 1*B 4=0 := by
  refine ⟨?_,?_,?_⟩
  · have h:=flat 0 1 1 0
    simp [netCurvature,gamma,coeff,netBracketSlots,Fin.sum_univ_three,idx,finProdFinEquiv,smul_eq_mul] at h
    try rw [show (![0,B 0,B 1] : V) 2=B 1 from rfl] at h
    linear_combination (norm := (ring_nf; field_simp [nz 0,nz 1,nz 2];ring)) (w 0*w 2)*h
  · have h:=flat 1 2 2 1
    simp [netCurvature,gamma,coeff,netBracketSlots,Fin.sum_univ_three,idx,finProdFinEquiv,smul_eq_mul] at h
    try rw [show (![0,B 0,B 1] : V) 2=B 1 from rfl] at h
    linear_combination (norm := (ring_nf; field_simp [nz 0,nz 1,nz 2];ring)) (w 1*w 0)*h
  · have h:=flat 2 0 0 2
    simp [netCurvature,gamma,coeff,netBracketSlots,Fin.sum_univ_three,idx,finProdFinEquiv,smul_eq_mul] at h
    try rw [show (![0,B 0,B 1] : V) 2=B 1 from rfl] at h
    linear_combination (norm := (ring_nf; field_simp [nz 0,nz 1,nz 2];ring)) (w 2*w 1)*h
end
end Ericksen.OneTwist
