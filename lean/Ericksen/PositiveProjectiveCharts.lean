import Ericksen.WeightedProjectiveSlice

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Local Frame Phase Meridian Compatibility

private theorem compose_dilation (a b : ℝ) (S : Vec 17) :
    dilation a (dilation b S)=dilation (a*b) S := by
  ext i; simp [dilation,mul_pow,mul_assoc]

/-- Positive weighted rescaling of a state leaves its chart representative
unchanged. The same statement covers both signs of the selected slot. -/
theorem projective_slice_positive_orbit (j : Fin 17) (S : Vec 17) (nz : S j≠0) {a : ℝ} (pos : 0<a) :
    projectiveSlice j (dilation a S)=projectiveSlice j S := by
  unfold projectiveSlice
  rw [compose_dilation]
  apply congrArg (fun r => dilation r S)
  conv_lhs => rhs; rw [←Real.exp_log pos]
  rw [←Real.exp_add]
  congr 1
  simp only [dilation,Real.log_abs,Real.exp_log pos,Real.log_mul (pow_ne_zero _ pos.ne') nz,Real.log_pow]
  field_simp [show (weight j : ℝ)≠0 by exact_mod_cast (state_weight_pos j).ne']
  ring

/-- Equality in one nonzero signed chart is exactly equality of positive
weighted orbits. The selected sign is part of the representative. -/
theorem projective_slice_eq_iff (j : Fin 17) (S T : Vec 17) (ns : S j≠0) :
    projectiveSlice j S=projectiveSlice j T ↔ ∃ a : ℝ,0<a ∧ T=dilation a S := by
  constructor
  · intro h
    let a := Real.exp (-Real.log |S j|/(weight j:ℝ))
    let b := Real.exp (-Real.log |T j|/(weight j:ℝ))
    have bp : 0<b := Real.exp_pos _
    refine ⟨b⁻¹*a,mul_pos (inv_pos.mpr bp) (Real.exp_pos _),?_⟩
    have eq := congrArg (dilation b⁻¹) h
    change dilation b⁻¹ (dilation a S)=dilation b⁻¹ (dilation b T) at eq
    rw [compose_dilation,compose_dilation,inv_mul_cancel₀ bp.ne'] at eq
    have one : dilation 1 T=T := by ext i; simp [dilation]
    exact one.symm.trans eq.symm
  · rintro ⟨a,ha,rfl⟩; exact (projective_slice_positive_orbit j S ns ha).symm

/-- Renormalizing a representative at another nonzero pivot gives exactly
the direct chart value at that pivot. -/
theorem projective_chart_transition (j k : Fin 17) (S : Vec 17) (nk : S k≠0) :
    projectiveSlice k (projectiveSlice j S)=projectiveSlice k S :=
  projective_slice_positive_orbit k S nk (Real.exp_pos _)

end
end Ericksen.Plane
