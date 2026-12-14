import Ericksen.ReversedPressure
import Ericksen.PhysicalInverseGerms
import Ericksen.PhysicalSpeedBounds

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix

/-- The actual two Cartesian derivatives compose to the identity throughout
the physical target of an oriented local chart. -/
theorem chart_forward_inverse_matrix (c : Chart) {y : V} (hy : y∈c.target) :
    jac (placed c) (inverseCoord c y)*jac (inverseCoord c) y=1 := by
  apply jac_mul_of_inverse_germ
  · exact (c.smooth.contDiffAt (c.openSource.mem_nhds (c.inverseMapsTo _ hy))).differentiableAt (by simp)
  · exact (c.smoothInverse.contDiffAt (c.openTarget.mem_nhds hy)).differentiableAt (by simp)
  · exact Filter.mem_of_superset (c.openTarget.mem_nhds hy) (fun z hz => congrArg Current.coords (c.rightInv _ hz))

/-- Exchange the two Euclidean rulers, exchanging the domains and using the
actual smooth inverse as the forward placement. -/
def reciprocalChart (c : Chart) : Chart where
  source := c.target
  target := c.source
  base := ⟨placed c c.base.coords⟩
  hasBase := c.mapsTo _ c.hasBase
  openSource := c.openTarget
  openTarget := c.openSource
  place := fun y => ⟨inverseCoord c y.coords⟩
  inverse := fun x => ⟨placed c x.coords⟩
  mapsTo := c.inverseMapsTo
  inverseMapsTo := c.mapsTo
  leftInv := fun y hy => congrArg Material.mk (congrArg Current.coords (c.rightInv _ hy))
  rightInv := fun x hx => congrArg Current.mk (congrArg Material.coords (c.leftInv _ hx))
  smooth := c.smoothInverse
  smoothInverse := c.smooth
  oriented := fun y hy => by
    have e := congrArg Matrix.det (chart_forward_inverse_matrix c hy)
    rw [det_mul,det_one] at e
    have p : 0<(jac (placed c) (inverseCoord c y)).det := c.oriented _ (c.inverseMapsTo _ hy)
    change 0<(jac (inverseCoord c) y).det
    exact pos_of_mul_pos_right (e.symm ▸ zero_lt_one) p.le

/-- The reversed spatial mark is the original material base, and local unit
volume for the original chart gives local unit volume for the reversed chart. -/
theorem reciprocal_mark_volume (c : Chart) (iso : isochoric c) :
    placed (reciprocalChart c) (reciprocalChart c).base.coords=c.base.coords ∧ isochoric (reciprocalChart c) := by
  refine ⟨congrArg Material.coords (c.leftInv _ c.hasBase),?_⟩
  apply BlockStress.near_of_eventually c.openTarget (c.mapsTo _ c.hasBase)
  exact (inverse_strain_germ c iso).mono fun _ h => h.1

/-- The inverse deformation gradient has the reciprocal ordered spectrum.
The orthogonal frame is obtained from the actual forward singular factorization. -/
theorem inverse_gradient_spectrum {d : V} (pos : ∀ i,0<d i) {A J Q : Mat} (inv : A*J=1)
    (ort : Q.transpose*Q=1) (strain : A*A.transpose=BlockStress.conjugate Q (diagonal d)) :
    ∃ U : Mat,U.transpose*U=1 ∧ J*J.transpose=BlockStress.conjugate U (diagonal (fun i => (d i)⁻¹)) := by
  obtain ⟨W,wo,factor⟩ := spectral_rotation_factor d pos A Q ort strain
  let D := diagonal (fun i => Real.sqrt (d i))
  let I := diagonal (fun i => (Real.sqrt (d i))⁻¹)
  have idd : I*D=1 := by
    rw [diagonal_mul_diagonal]; simp [diagonal_one,inv_mul_cancel₀ (Real.sqrt_pos.mpr (pos _)).ne']
  have square : I*I=diagonal (fun i => (d i)⁻¹) := by
    rw [diagonal_mul_diagonal]; apply congrArg diagonal; funext i
    change (Real.sqrt (d i))⁻¹*(Real.sqrt (d i))⁻¹=_
    rw [←_root_.mul_inv_rev,Real.mul_self_sqrt (pos _).le]
  let B := W.transpose*I*Q.transpose
  have left : B*A=1 := by
    change Q*D*W=A at factor
    calc
      _=W.transpose*(I*(Q.transpose*Q)*D)*W := by rw [←factor]; simp only [B,Matrix.mul_assoc]
      _=1 := by rw [ort,mul_one,idd,mul_one,wo]
  have mat : J=B := by calc
    J=(B*A)*J := by rw [left,one_mul]
    _=B := by rw [Matrix.mul_assoc,inv,mul_one]
  refine ⟨W.transpose,by simpa using mul_eq_one_comm.mp wo,?_⟩
  rw [mat]; change B*B.transpose=_
  calc
    _=W.transpose*(I*(Q.transpose*Q)*I)*W := by simp only [B,transpose_mul,transpose_transpose,show I.transpose=I from diagonal_transpose _,Matrix.mul_assoc]
    _=_ := by rw [ort,mul_one,square]; simp only [BlockStress.conjugate,transpose_transpose,Matrix.mul_assoc]

/-- The physical reversed chart carries the reciprocal spectral germ at its
own spatial mark. -/
theorem reciprocal_spectral_germ {d} (g : BasedFrame d) (pos : ∀ i,0<d i) :
    let b := reciprocalChart g.chart
    ∀ᶠ x in 𝓝 (placed b b.base.coords), ∃ U : Mat,U.transpose*U=1 ∧
      spatialB b x=BlockStress.conjugate U (diagonal (fun i => (d i)⁻¹)) := by
  let c := g.chart
  let b := reciprocalChart c
  let f := placed c
  have base := (reciprocal_mark_volume c g.inc.1).1
  change ∀ᶠ x in 𝓝 (placed b b.base.coords),_
  rw [base]
  have nb := c.openSource.mem_nhds c.hasBase
  have ct : ContinuousAt f c.base.coords := (c.smooth.contDiffAt nb).continuousAt
  filter_upwards [nb,ct.tendsto.eventually g.frame] with x hx sp
  have ix : inverseCoord c (f x)=x := congrArg Material.coords (c.leftInv _ hx)
  have inv := chart_forward_inverse_matrix c (c.mapsTo _ hx)
  change jac f (inverseCoord c (f x))*jac (inverseCoord c) (f x)=1 at inv
  rw [ix] at inv
  have spec := sp.2.2.1
  change jac f (inverseCoord c (f x))*(jac f (inverseCoord c (f x))).transpose=_ at spec
  rw [ix] at spec
  exact inverse_gradient_spectrum pos inv sp.2.1 spec

end
end Ericksen.Plane
