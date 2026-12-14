import Ericksen.HelicityLeadingTerm
import Ericksen.PlanarTransportSaddle

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Asymptotics CylinderModes Matrix
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Extract the linear transport equation from the actual nonlinear germ.
The velocity is required to have a quadratic linearization error and the
coefficient to have a first-order error at its value at the mark. -/
theorem helicity_transport_jet {X : E → E} {H b : E → ℝ} {L : E →L[ℝ] E}
    (ana : AnalyticAt ℝ H 0) (zero : H 0=0) (active : ¬ (∀ᶠ z in 𝓝 0,H z=0))
    (velocity : jetOrder (fun z=>X z-L z) 2) (weight : jetOrder (fun z=>b z-b 0) 1)
    (law : ∀ᶠ z in 𝓝 0,fderiv ℝ H z (X z)=b z*H z) :
    ∃ (n : ℕ) (P : E [×(n+1)]→L[ℝ] ℝ),
      (∃ z,homogeneousValue P z≠0) ∧ jetOrder (fun z=>H z-homogeneousValue P z) (n+2) ∧
      ∀ z,fderiv ℝ (homogeneousValue P) z (L z)=b 0*homogeneousValue P z := by
  obtain ⟨n,P,nz,tail,dtail,hval,dhval⟩:=helicity_first_term ana zero active
  let U:=homogeneousValue P
  let A:=ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ)
  have one:=jetOrder_bilinear A dtail (jetOrder_linear L)
  have two:=jetOrder_bilinear A dhval velocity
  have three : jetOrder (fun z=>(b z-b 0)*H z) (n+2) := by
    simpa [jetOrder,pow_succ,mul_comm,mul_left_comm,mul_assoc] using weight.mul hval
  have four : jetOrder (fun z=>b 0*(H z-U z)) (n+2) := tail.const_mul_left _
  obtain ⟨Q,eq⟩:=helicity_homogeneous_defect P L (b 0)
  have small : jetOrder (homogeneousValue Q) (n+2) := by
    apply (((one.neg_left.sub two).add three).add four).congr' _ Filter.EventuallyEq.rfl
    filter_upwards [law] with z hz
    change -(fderiv ℝ H z-fderiv ℝ U z) (L z)-fderiv ℝ H z (X z-L z)+
      (b z-b 0)*H z+b 0*(H z-U z)=homogeneousValue Q z
    rw [eq,ContinuousLinearMap.sub_apply,map_sub,hz];dsimp only [U];ring
  refine ⟨n,P,nz,tail,fun z=>sub_eq_zero.mp ?_⟩
  exact (eq z).symm.trans (small.continuousMultilinearMap_apply_eq_zero z)

/-- A nontrivial analytic transported scalar at an equilibrium of positive
weight forces a saddle linearization in a planar chart of negative trace. -/
theorem analytic_helicity_saddle {X : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {H b : (Fin 2 → ℝ) → ℝ}
    (L : Matrix (Fin 2) (Fin 2) ℝ) (lin : fderiv ℝ X 0=L.mulVecLin.toContinuousLinearMap)
    (reg : AnalyticAt ℝ X 0) (zero : X 0=0) (ana : AnalyticAt ℝ H 0)
    (active : ¬ (∀ᶠ z in 𝓝 0,H z=0)) (db : DifferentiableAt ℝ b 0)
    (tr : L.trace<0) (positive : 0<b 0)
    (law : ∀ᶠ z in 𝓝 0,fderiv ℝ H z (X z)=b z*H z) : L.det<0 := by
  have atzero:=law.self_of_nhds
  rw [zero,map_zero] at atzero
  have hzero: H 0=0:=(mul_eq_zero.mp atzero.symm).resolve_left positive.ne'
  have rem:=helicity_velocity_remainder reg zero
  rw [lin] at rem
  have coeff : jetOrder (fun z=>b z-b 0) 1 := by simpa [jetOrder] using db.isBigO_sub.norm_right
  obtain ⟨_,P,nz,_,transport⟩:=helicity_transport_jet ana hzero active rem coeff law
  exact planar_transport_negative_det L (homogeneousValue P) (b 0) tr positive
    (fun z=>(homogeneous_analytic P z).differentiableAt) nz transport

end
end Ericksen.Plane.Dilation
