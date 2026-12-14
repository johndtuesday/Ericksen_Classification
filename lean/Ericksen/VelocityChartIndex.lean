import Ericksen.RealLinearWinding
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric

/-- Transport of a vector-field index through a real C¹ coordinate change.
The same invertible derivative acts on input displacements and on velocities,
so its winding sign cancels, including for a reversing chart. Only the
germ of the velocity transformation is required. -/
theorem planar_velocity_index_transport (F G φ : ℂ → ℂ) (k : ℤ)
    (regφ : ContDiffAt ℝ 1 φ 0) (inj : Function.Injective (fderiv ℝ φ 0))
    (zero : F 0=0) (cF : ContinuousAt F 0) (idx : planarLocalIndex F 0 k)
    (regG : ∀ᶠ z in 𝓝 (φ 0),ContinuousAt G z)
    (push : ∀ᶠ z in 𝓝 (0:ℂ),G (φ z)=fderiv ℝ φ z (F z)) :
    planarLocalIndex G (φ 0) k := by
  let L : ℂ ≃L[ℝ] ℂ:=(LinearEquiv.ofInjectiveEndo (fderiv ℝ φ 0).toLinearMap inj).toContinuousLinearEquiv
  have atMark : fderiv ℝ φ 0=L.toContinuousLinearMap:=rfl
  have der : HasFDerivAt φ L.toContinuousLinearMap 0:=atMark ▸ (regφ.differentiableAt le_rfl).hasFDerivAt
  have cφ:= (regφ.eventually (by decide)).mono (fun _ h=>h.continuousAt)
  obtain ⟨j,sign,lin⟩:=planar_equiv_winding L
  have disp:=planar_displacement_winding L der cφ lin
  have transformed : planarLocalIndex (fun z=>L (F z)) 0 (k*j):=
    planar_index_composition zero cF lin (by simpa using idx) ⟨1,zero_lt_one,L.continuous.continuousOn⟩
  obtain ⟨R,hR,nz⟩:=planar_index_punctured_nonzero idx
  have cD:=(regφ.fderiv_right (m:=0) (by decide)).continuousAt
  let eps:=(‖L.symm.toContinuousLinearMap‖+2)⁻¹
  have small : ∀ᶠ z in 𝓝 (0:ℂ),‖fderiv ℝ φ z-L.toContinuousLinearMap‖<eps:=by
    have e : 0<eps:=by dsimp [eps];positivity
    exact cD.eventually (atMark.symm ▸ (show ball L.toContinuousLinearMap eps ∈ 𝓝 L.toContinuousLinearMap from ball_mem_nhds _ e))
  have imageIndex : planarLocalIndex (G ∘ φ) 0 (k*j):=by
    apply planar_index_relative_error transformed 1 one_ne_zero
    · filter_upwards [cφ,regφ.continuousAt.eventually regG] with z a b
      exact b.comp a
    · filter_upwards [small,push,ball_mem_nhds (0:ℂ) hR] with z close same tiny
      intro ne
      simp only [Function.comp_apply,one_mul,same]
      apply planar_equiv_error_lt L (nz z tiny ne)
      exact ((fderiv ℝ φ z-L.toContinuousLinearMap).le_opNorm (F z)).trans
        (mul_le_mul_of_nonneg_right close.le (norm_nonneg _))
  obtain ⟨T,hT,nI⟩:=planar_index_punctured_nonzero imageIndex
  have openMap : map φ (𝓝 0)=𝓝 (φ 0):=(regφ.hasStrictFDerivAt' der le_rfl).map_nhds_eq_of_equiv
  have nozeros : ∀ᶠ y in 𝓝 (φ 0),y≠φ 0 → G y≠0:=by
    rw [←openMap]
    apply eventually_map.mpr
    filter_upwards [ball_mem_nhds (0:ℂ) hT] with z hz
    exact fun ne=>nI z hz (fun eq=>ne (congrArg φ eq))
  obtain ⟨m,hm,_⟩:=local_winding_of_punctured_germ G (φ 0) regG nozeros
  obtain ⟨S,hS,cs⟩:=Metric.mem_nhds_iff.mp regG
  have pulled:=planar_index_composition rfl regφ.continuousAt hm disp ⟨S,hS,fun z hz=>(cs hz.1).continuousWithinAt⟩
  have same:=planar_local_index_unique pulled imageIndex
  rcases sign with h|h <;> subst j <;> simp at same <;> rwa [←same]

end
end Ericksen.Plane.Dilation
