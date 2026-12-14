import Ericksen.FixedNetPlanarProfile
import Ericksen.PlaneClassification
import Ericksen.OrbitForce
namespace Ericksen.OneTwist
open Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane Ericksen.Phase Ericksen.Compatibility
noncomputable section

/-- Cyclic selection places the two plane coordinates first and the axis last. -/
def netAreaMatrix (k : V) : Mat := !![0,0,k 0;k 1,0,0;0,k 2,0]

/-- Physical principal parameters based at o, with separately scaled plane and axis coordinates. -/
def netAreaParameters (o k : V) (z : V) : V := (Cartesian.linear (netAreaMatrix k)) z+o

/-- Coordinate values, base point, and derivative of the area-normalizing parameter change. -/
theorem net_area_parameters_data (o k z : V) :
    netAreaParameters o k z=![k 0*z 2+o 0,k 1*z 0+o 1,k 2*z 1+o 2] ∧
    netAreaParameters o k 0=o ∧ HasFDerivAt (netAreaParameters o k) (Cartesian.linear (netAreaMatrix k)) z := by
  refine ⟨?_,by simp [netAreaParameters],(Cartesian.linear _).hasFDerivAt.add_const o⟩
  ext i;fin_cases i <;> simp [netAreaParameters,netAreaMatrix,Cartesian.linear_apply,mulVec,dotProduct,Fin.sum_univ_three]

/-- The weighted metric of the composite development is a diagonal Cartesian Gram
matrix. Each Lamé coefficient acquires the square of its parameter scale. -/
theorem net_area_gram {H : V → V} (o k : V) (L : Fin 3 → V → ℝ) (w z : V)
    (df : DifferentiableAt ℝ H (netAreaParameters o k z))
    (met : ∀ S T,Tilt.derivativeMetric H (netAreaParameters o k z) S T=netMetric L w (netAreaParameters o k z) S T) :
    let y:=netAreaParameters o k z
    let g:=fun i=>w i*Real.exp (2*L i y)*(k i)^2
    pullMetric (H ∘ netAreaParameters o k) z=diagonal ![g 1,g 2,g 0] := by
  intro y g
  have der:=(net_area_parameters_data o k z).2.2
  have eq (i j : Fin 3) : pullMetric (H ∘ netAreaParameters o k) z i j=
      netMetric L w y ((netAreaMatrix k).mulVec (basisVector i)) ((netAreaMatrix k).mulVec (basisVector j)) := by
    rw [OrbitPair.entry_reading _ (df.comp _ der.differentiableAt)]
    unfold Tilt.derivativeMetric
    rw [fderiv_comp _ df der.differentiableAt,der.fderiv]
    exact met _ _
  ext i j;rw [eq]
  fin_cases i <;> fin_cases j <;> simp [netMetric,netAreaMatrix,g,diagonal,basisVector,mulVec,dotProduct,Fin.sum_univ_three,pow_two] <;> ring

/-- The squared principal stretches of the actual isochoric placement have product one. -/
theorem physical_net_spectrum_volume {d : V} (f : BasedFrame d) : d 0*d 1*d 2=1 := by
  obtain ⟨U,_,hm,_,vol⟩:=f.inc.1
  obtain ⟨dt,_,sp,_⟩:=f.frame.self_of_nhds
  have v :=vol _ hm
  have back:=congrArg Material.coords (f.chart.leftInv _ f.chart.hasBase)
  change (f.chart.inverse ⟨f.point⟩).coords=f.chart.base.coords at back
  have h:=congrArg Matrix.det sp
  simp only [spatialB,BlockStress.conjugate,det_mul,det_transpose,dt,one_mul,mul_one,det_diagonal,back,Fin.prod_univ_three] at h
  change (gradient f.chart.place f.chart.base.coords).det=1 at v
  unfold BasedFrame.point at back
  rw [back,v,one_mul] at h;exact h.symm
end
end Ericksen.OneTwist
