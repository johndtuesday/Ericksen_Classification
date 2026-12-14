import Ericksen.CartesianPolarPressureLaw

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- A smooth Cartesian tensor with sole nonzero entry S₀₁=x₀−1. It vanishes at the
test point, while its row and column divergences there have different angular readings. -/
def polarDefectExample (x : V) : Mat := (x 0-1) • vecMulVec (basisVector 0) (basisVector 1)

/-- All derivatives of the counterexample needed by the archived claim. Its row
divergence is identically zero and its column divergence is the second Cartesian vector. -/
theorem polar_defect_example_data (x : V) :
    DifferentiableAt ℝ polarDefectExample x ∧ divergence polarDefectExample x=0 ∧
      divergence (fun y=>(polarDefectExample y).transpose) x=basisVector 1 := by
  let E : Mat:=vecMulVec (basisVector 0) (basisVector 1)
  let L : V →L[ℝ] ℝ:=ContinuousLinearMap.proj 0
  have d (i j : Fin 3) : HasFDerivAt (fun y=>polarDefectExample y i j) (E i j • L) x:=by
    simpa [polarDefectExample,E,mul_comm,L] using (L.hasFDerivAt.sub_const 1).const_mul (E i j)
  refine ⟨differentiableAt_pi.mpr fun i=>differentiableAt_pi.mpr fun j=>(d i j).differentiableAt,?_,?_⟩
  · funext i;change (∑ j,fderiv ℝ (fun y=>polarDefectExample y i j) x (basisVector j))=0
    fin_cases i <;> simp [fun i j=>(d i j).fderiv,E,L,vecMulVec,basisVector,Fin.sum_univ_three]
  · funext i;change (∑ j,fderiv ℝ (fun y=>polarDefectExample y j i) x (basisVector j))=_
    fin_cases i <;> simp [fun i j=>(d i j).fderiv,E,L,vecMulVec,basisVector,Fin.sum_univ_three]

/-- Exact refutation of the Stage 8 proposed obligation. At u=1, φ=z=0, the zero
pressure balances the row divergence. The tensor is symmetric at the point yet the
angular pressure law fails, because the projected column divergence is one. -/
theorem archived_polar_law_refuted : ¬(
∀ (S : V→Mat) (p : V→ℝ) (u φ z : ℝ),0<u →
    let x:=cyl u φ z
    let er:=fun t : ℝ=>cyl 1 t 0
    let et:=fun t : ℝ=>(![-Real.sin t,Real.cos t,0] : V)
    let ez:=basisVector 2
    let A:=fun r t s=>dot (er t) ((S (cyl r t s)).mulVec (et t))
    let J:=fun r t s=>dot (et t) ((S (cyl r t s)).mulVec (et t))
    let H:=fun r t s=>dot ez ((S (cyl r t s)).mulVec (et t))
    DifferentiableAt ℝ S x → (S x).transpose=S x → DifferentiableAt ℝ p x →
    (∀ v,fderiv ℝ p x v=dot (divergence S x) v) →
    HasDerivAt (fun t=>p (cyl u t z)-J u t z)
      (u*deriv (fun r=>A r φ z) u+2*A u φ z+u*deriv (fun s=>H u φ s) z) φ) := by
  intro claim
  let x:=cyl 1 0 0
  obtain ⟨ds,row,col⟩:=polar_defect_example_data x
  have sym : (polarDefectExample x).transpose=polarDefectExample x:=by simp [polarDefectExample,x,cyl]
  let p:=fun _ : V=>(0:ℝ)
  have dp : DifferentiableAt ℝ p x:=differentiableAt_const ..
  have eq (v : V) : fderiv ℝ p x v=dot (divergence polarDefectExample x) v:=by simp [p,row,dot]
  have trial:=claim polarDefectExample p 1 0 0 zero_lt_one ds sym dp eq
  have impossible:=(polar_pressure_law_iff polarDefectExample p 1 0 0 zero_lt_one ds sym dp eq).mp trial
  change dot (divergence polarDefectExample x) _=dot (divergence (fun y=>(polarDefectExample y).transpose) x) _ at impossible
  simp [row,col,dot,tubeAngularUnit,basisVector,Fin.sum_univ_three] at impossible

end
end Ericksen.Plane.Dilation
