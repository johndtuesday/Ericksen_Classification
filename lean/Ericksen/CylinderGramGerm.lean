import Ericksen.CylinderTraceForce

namespace Ericksen.Plane.Meridian
open Set Filter Topology Local Phase Cartesian Matrix
open scoped ContDiff
noncomputable section

/-- The actual Cartesian source Gram, evaluated after developing a
positive-radius polar chart, is the rotated unit-direction Gram. -/
theorem cartesian_gram_of_polar_germ {f F : V → V} {q : V} (hr : 0 < q 0)
    (diff : DifferentiableAt ℝ f (F3.source q))
    (agree : f ∘ F3.source =ᶠ[𝓝 q] F) :
    (jac f (F3.source q)).transpose * jac f (F3.source q) =
      rotatedCylinderTensor (cylindricalGram F q) (F3.source q) := by
  have chain : jac F q = jac f (F3.source q) * jac F3.source q := by
    rw [← jac_comp f F3.source q diff ((F3.source_smooth q).differentiableAt le_rfl)]
    ext i j
    exact congrArg (fun L : V →L[ℝ] V => L (basisVector j) i) agree.symm.fderiv_eq
  have scale : F3.scaleColumns (q 0)*F3.scaleColumns ((q 0)⁻¹) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [F3.scaleColumns,mul_apply,Fin.sum_univ_three,one_apply,hr.ne']
  have unit := mul_eq_one_comm.mpr (F3.rotation_transpose_mul (q 1))
  have D : jac F q * F3.scaleColumns ((q 0)⁻¹) = jac f (F3.source q)*F3.rotation (q 1) := by
    rw [chain,F3.source_jac,Matrix.mul_assoc,Matrix.mul_assoc,scale,mul_one]
  simp only [rotatedCylinderTensor,cylindricalGram]
  rw [show cylinderAxes (F3.source q) = F3.rotation (q 1) from cylinder_axes_at_polar hr _ _,D,transpose_mul]
  simp only [← Matrix.mul_assoc,unit,one_mul]
  rw [Matrix.mul_assoc _ (F3.rotation _) _,unit,mul_one]

/-- Cartesian divergence uses only the germ of the tensor, also as a germ
of the force, so one more derivative of the force is legitimate. -/
theorem divergence_germ_congr {T S : V → Mat} {o : V} (germ : T =ᶠ[𝓝 o] S) :
    divergence T =ᶠ[𝓝 o] divergence S := by
  filter_upwards [germ.eventuallyEq_nhds] with y eq
  funext i
  apply Finset.sum_congr rfl
  intro j _
  have entry := eq.fun_comp (fun M : Mat => M i j)
  exact congrArg (fun L : V →L[ℝ] ℝ => L (basisVector j)) entry.fderiv_eq

/-- For a regular placement germ at the unit radial point, one mixed
closedness equation for its actual Cartesian Gram eliminates the last
axial shear. The full trace is given on the positive-radius profile. -/
theorem closed_profile_constant_height {f : V → V} {a κ σ b θ₀ τ : ℝ} {h : ℝ → ℝ}
    (hb : b ≠ 0) (reg : ContDiffOn ℝ 2 h (Ioi 0))
    (trace : ∀ q : V, 0 < q 0 → (cylindricalGram (cylinderProfile a κ σ b θ₀ h) q).trace = τ)
    (diff : ∀ᶠ y in 𝓝 (![1,0,0] : V), DifferentiableAt ℝ f y)
    (agree : f ∘ F3.source =ᶠ[𝓝 (![1,0,0] : V)] cylinderProfile a κ σ b θ₀ h)
    (closed : let force := divergence (fun y => (jac f y).transpose*jac f y)
      partialD 0 (fun y => force y 2) ![1,0,0] = partialD 2 (fun y => force y 0) ![1,0,0]) :
    ∀ r : ℝ, 0 < r → h r = h 1 := by
  let o : V := ![1,0,0]
  have ho : F3.source o = o := by simp [F3.source,cyl,o]
  have hp : 0 < o 0 := by norm_num [o]
  have affine := constant_trace_affine_height reg trace
  let s := deriv h 1
  have hs (r : ℝ) (hr : 0 < r) : deriv h r = s := by
    have eq : h =ᶠ[𝓝 r] fun u => s*(u-1)+h 1 := (lt_mem_nhds hr).mono affine
    rw [eq.deriv_eq]
    simp
  let M : Mat := !![a,0,0; a*σ,a*κ,0; s,0,b]
  let K := M.transpose*M
  let T := fun y : V => (jac f y).transpose * jac f y
  have pull : ∀ᶠ q in 𝓝 o, T (F3.source q) = rotatedCylinderTensor K (F3.source q) := by
    have smooth : ∀ᶠ q in 𝓝 o, DifferentiableAt ℝ f (F3.source q) := by
      apply (F3.source_smooth o).continuousAt.tendsto.eventually
      rwa [ho]
    have pos : ∀ᶠ q : V in 𝓝 o, 0 < q 0 := (continuous_apply (0 : Fin 3)).continuousAt.eventually (lt_mem_nhds hp)
    filter_upwards [pos,smooth,agree.eventuallyEq_nhds] with q hq d eq
    rw [show T (F3.source q) = _ from cartesian_gram_of_polar_germ hq d eq]
    apply congrArg (fun A => rotatedCylinderTensor A (F3.source q))
    dsimp only [cylindricalGram]
    rw [cylinder_profile_jac _ _ _ _ _ _ hq ((reg.contDiffAt (isOpen_Ioi.mem_nhds hq)).differentiableAt (by norm_num)),
      hs _ hq,transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (F3.rotation _).transpose,F3.rotation_transpose_mul,one_mul]
  have germ : T =ᶠ[𝓝 o] rotatedCylinderTensor K := by
    have maps : map F3.source (𝓝 o) = 𝓝 o := (F3.source_map_nhds o hp).trans (congrArg nhds ho)
    rw [← maps]
    exact pull
  have force := divergence_germ_congr germ
  have derivEq (i j : Fin 3) : partialD i (fun y => divergence T y j) o =
      partialD i (fun y => divergence (rotatedCylinderTensor K) y j) o :=
    congrArg (fun L : V →L[ℝ] ℝ => L (basisVector i)) (force.fun_comp (fun v : V => v j)).fderiv_eq
  have vanish : K 2 0 = 0 := closed_rotated_tensor_no_shear K ((derivEq 0 2).symm.trans (closed.trans (derivEq 2 0)))
  have entry : K 2 0 = b*s := by simp [K,M,Matrix.mul_apply,Fin.sum_univ_three]
  have zero := (mul_eq_zero.mp (entry.symm.trans vanish)).resolve_left hb
  intro r hr
  simpa [show deriv h 1 = 0 from zero] using affine r hr

end
end Ericksen.Plane.Meridian
