import Ericksen.TwistStress

namespace Ericksen.Local
noncomputable section
open Set Filter Topology Matrix Cartesian BlockStress
namespace F5

private abbrev pr (i : Fin 3) := (ContinuousLinearMap.proj i : V →L[ℝ] ℝ)
def angle (M K R₀ : ℝ) (q : V) := M*q 1+K*Real.log (q 0/R₀)
def current (A M K E R₀ : ℝ) (q : V) := cyl (A*q 0) (angle M K R₀ q) (E*q 2)
private def strain (A M K E : ℝ) : Block := ⟨E^2,A^2,A*(A*K),(A*K)^2+(A*M)^2⟩

theorem current_jac (A M K E R₀ : ℝ) (q : V) (hp : 0<q 0) (h₀ : 0<R₀) :
    DifferentiableAt ℝ (current A M K E R₀) q ∧ jac (current A M K E R₀) q =
      F3.rotation (angle M K R₀ q) * (Ericksen.f5Matrix A M K E * F3.scaleColumns (q 0)) := by
  have logD : HasDerivAt (fun x : ℝ => Real.log (x/R₀)) (1/q 0) (q 0) := by
    convert (((hasDerivAt_id (q 0)).div_const R₀).log (div_ne_zero hp.ne' h₀.ne')) using 1
    simp [id]
    field_simp
  have dr := ((pr 0).hasFDerivAt (x := q)).const_mul A
  have dz := ((pr 2).hasFDerivAt (x := q)).const_mul E
  have da := (((pr 1).hasFDerivAt (x := q)).const_mul M).add
    ((logD.comp_hasFDerivAt q (pr 0).hasFDerivAt).const_mul K)
  constructor
  · apply differentiableAt_pi.mpr
    intro i
    fin_cases i
    · exact dr.differentiableAt.mul da.differentiableAt.cos
    · exact dr.differentiableAt.mul da.differentiableAt.sin
    · exact dz.differentiableAt
  · refine (F3.cylJac _ _ _ q dr da dz).trans ?_
    apply congrArg (fun T : Mat => F3.rotation (angle M K R₀ q)*T)
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Ericksen.f5Matrix,F3.scaleColumns,mul_apply,Fin.sum_univ_three,pr,basisVector] <;>
      (try field_simp [hp.ne']) <;> ring

private lemma gram (A M K E : ℝ) :
    Ericksen.f5Matrix A M K E * (Ericksen.f5Matrix A M K E).transpose =
      conjugate perm (strain A M K E).mat := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Ericksen.f5Matrix,conjugate,perm,Block.mat,strain,mul_apply,Fin.sum_univ_three] <;> ring

theorem regular_equilibrium (c : Chart) (g h : Motion) (A M K E R₀ : ℝ) (hA : 0<A)
    (h₀ : 0<R₀) (vol : A^2*M*E=1) (q : V) (base : c.base.coords=g.act (F3.source q))
    (hR : 0<q 0) (agree : (fun t => (c.place ⟨g.act (F3.source t)⟩).coords) =ᶠ[𝓝 q]
      h.act ∘ current A M K E R₀) : incompressible c := by
  let Y := current A M K E R₀
  let θ := angle M K R₀
  let J := fun t : V => F3.rotation (θ t)*Ericksen.f5Matrix A M K E*(F3.rotation (t 1)).transpose
  have pos : ∀ᶠ t : V in 𝓝 q, 0<t 0 := (continuous_apply 0).continuousAt (lt_mem_nhds hR)
  apply framed_equilibrium c g h F3.source Y q base agree (F3.source_map_nhds q hR) J (fun t => axes (θ t))
    (fun _ => 0) (fun _ => strain A M K E) (model := fun v => tensor (v 0))
  · filter_upwards [pos] with t ht
    have hy := current_jac A M K E R₀ t ht h₀
    refine ⟨(F3.source_smooth _).differentiableAt le_rfl,hy.1,?_,?_,?_,axes_orth _,?_⟩
    · apply (Matrix.isUnit_iff_isUnit_det _).mpr
      rw [F3.source_jac,det_mul,F3.rotation_det,one_mul]
      simp [F3.scaleColumns,det_fin_three,ht.ne']
    · rw [F3.source_jac,hy.2]
      unfold J
      let S := F3.rotation (t 1)
      let T := F3.rotation (θ t)*Ericksen.f5Matrix A M K E
      calc
        T*S.transpose*(S*F3.scaleColumns (t 0)) =
          T*(S.transpose*S)*F3.scaleColumns (t 0) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [F3.rotation_transpose_mul,mul_one,Matrix.mul_assoc]
    · simp [J,det_mul,F3.rotation_det,Ericksen.f5Volume,vol]
    · rw [gram_right _ _ (F3.rotation_transpose_mul _),gram_left,gram]
      simp [conjugate,axes,transpose_mul,Matrix.mul_assoc]
  · exact continuousAt_const
  · exact Filter.Eventually.of_forall fun _ => ⟨differentiableAt_const _,differentiableAt_const _,
      differentiableAt_const _,differentiableAt_const _⟩
  · intro W
    filter_upwards [pos] with t ht
    exact tensor_at_cyl _ _ _ _ (mul_pos hA ht)
  · intro W v _
    apply tensor_pressure
    change 0<radiusSq (cyl _ _ _)
    rw [radius_cyl]
    exact pow_pos (mul_pos hA hR) _

end F5

theorem incompressible_of_listed_F5 (c : Chart) (A M K E R₀ : ℝ) (hA : 0<A) (h₀ : 0<R₀)
    (vol : A^2*M*E=1) (w : listedFamily c (.logCylinder A M K E R₀ hA h₀ vol)) : incompressible c :=
  incompressible_of_listed_regular (.logCylinder A M K E R₀ hA h₀ vol)
    F3.source_map_nhds (fun c g h q => F5.regular_equilibrium c g h A M K E R₀ hA h₀ vol q) c w


end
end Ericksen.Local
