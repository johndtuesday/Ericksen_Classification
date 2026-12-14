import Ericksen.MarkedPolarProjectorAlignment

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair
open scoped ContDiff

/-- In any orthogonal ordered eigensystem the material projector is the
dyad of its signed column. Both signs give the same matrix. -/
theorem pole_spectral_dyad (d : V) (inj : Function.Injective d) (Q : Mat) (ort : Q.transpose*Q=1) (i : Fin 3) :
    principalProjector d (BlockStress.conjugate Q (diagonal d)) i=vecMulVec (Q.transpose i) (Q.transpose i) := by
  rw [spectral_filter d inj Q ort]
  ext a b;simp [BlockStress.conjugate,mul_apply,diagonal_apply,basisVector,vecMulVec]

/-- Completeness, spectral decomposition, principal residual and dyadic
reconstruction of every projector at any simple-spectrum tensor. -/
theorem pole_spectral_identities (d : V) (inj : Function.Injective d) (Q : Mat) (ort : Q.transpose*Q=1) :
    let C:=BlockStress.conjugate Q (diagonal d)
    let P:=principalProjector d C
    (∀ v : V,∑ i,(P i).mulVec v=v) ∧ (∀ a b,C a b=∑ i,d i*P i a b) ∧
      ∀ i v,(P i).mulVec (C.mulVec v)=d i • (P i).mulVec v ∧
        ∀ a b,P i a b*dot v ((P i).mulVec v)=(P i).mulVec v a*(P i).mulVec v b := by
  intro C P
  have diag (i) :=pole_spectral_dyad d inj Q ort i
  have dy (j) : P j=vecMulVec (Q.transpose j) (Q.transpose j):=diag j
  have expansion (v : V) : ∑ i,(P i).mulVec v=v:=by
    have inv:=mul_eq_one_comm.mp ort
    have eq:=congrArg (fun M : Mat=>M.mulVec v) inv
    change (Q*Q.transpose).mulVec v=(1:Mat).mulVec v at eq
    rw [←mulVec_mulVec,one_mulVec] at eq
    rw [←eq];conv_lhs => rw [eq]
    funext j
    simp only [P,C,filtered_anchor d inj Q ort,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    change ∑ i,dotProduct (Q.transpose i) v*Q j i=∑ i,Q j i*dotProduct (Q.transpose i) v
    exact Finset.sum_congr rfl fun _ _=>mul_comm _ _
  refine ⟨expansion,?_,?_⟩
  · intro a b;simp only [dy,vecMulVec_apply,transpose_apply];change (Q*diagonal d*Q.transpose) a b=_;rw [mul_apply];simp only [mul_diagonal,transpose_apply]
    apply Finset.sum_congr rfl;intro j _;ring
  · intro i v
    have comp : dotProduct (Q.transpose i) (C.mulVec v)=d i*dotProduct (Q.transpose i) v:=by
      have eq : Q.transpose*C=diagonal d*Q.transpose:=by change Q.transpose*(Q*diagonal d*Q.transpose)=_;rw [←Matrix.mul_assoc,←Matrix.mul_assoc,ort,one_mul]
      have act:=congrArg (fun M : Mat=>M.mulVec v i) eq
      change (Q.transpose*C).mulVec v i=(diagonal d*Q.transpose).mulVec v i at act
      simpa only [←mulVec_mulVec,mulVec_diagonal] using act
    have proj (w : V) : (P i).mulVec w=dotProduct (Q.transpose i) w • Q.transpose i:=filtered_anchor d inj Q ort i w
    refine ⟨by rw [proj,proj,comp,smul_smul],?_⟩
    intro a b;rw [proj];change P i a b*dotProduct v (_ • _)=_
    rw [dotProduct_smul,smul_eq_mul,dotProduct_comm v,dy]
    simp only [vecMulVec_apply,Pi.smul_apply,smul_eq_mul];ring

/-- The physical material strain has the complete spectral identities
throughout a neighborhood of an actual chart mark. -/
theorem pole_material_spectral_germ {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i)
    (inj : Function.Injective d) :
    ∀ᶠ x in 𝓝 f.chart.base.coords,let C:=pullMetric (placed f.chart) x
      let P:=fun i=>materialProjectorStress d (placed f.chart) i x
      (∀ v : V,∑ i,(P i).mulVec v=v) ∧ (∀ a b,C a b=∑ i,d i*P i a b) ∧
        ∀ i v,(P i).mulVec (C.mulVec v)=d i • (P i).mulVec v ∧
          ∀ a b,P i a b*dot v ((P i).mulVec v)=(P i).mulVec v a*(P i).mulVec v b := by
  obtain ⟨A,near⟩:=Meridian.based_material_spectral_germ f pos
  filter_upwards [near,f.chart.openSource.mem_nhds f.chart.hasBase] with x spec mem
  have df : DifferentiableAt ℝ (placed f.chart) x:=(f.chart.smooth.contDiffAt (f.chart.openSource.mem_nhds mem)).differentiableAt (by decide)
  have gram : pullMetric (placed f.chart) x=BlockStress.conjugate (A x) (diagonal d):=by
    rw [pullMetric,chartJac_eq df];exact spec.2.1
  dsimp only [materialProjectorStress];rw [gram];exact pole_spectral_identities d inj _ spec.1

end
end Ericksen.Plane.Dilation
