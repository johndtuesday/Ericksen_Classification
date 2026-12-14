import Ericksen.LocalCylinderTrace
import Ericksen.DependentCylinderFamily

namespace Ericksen.Plane.Meridian
open Set Filter Topology Local Phase Cartesian Matrix
open scoped ContDiff
noncomputable section

/-- The source Gram of the placement, in actual Cartesian coordinates. -/
def placementGram (f : V → V) (y : V) : Mat := (jac f y).transpose * jac f y

/-- A locally constant slope freezes the Gram components in the source
cylindrical frame at an arbitrary regular mark. -/
theorem gram_germ_of_fixed_slope {f : V → V} {h : ℝ → ℝ} {a κ σ b δ s : ℝ} {q : V}
    (hr : 0 < q 0) (reg : ∀ᶠ t in 𝓝 (q 0), DifferentiableAt ℝ h t)
    (slope : deriv h =ᶠ[𝓝 (q 0)] fun _ => s)
    (diff : ∀ᶠ y in 𝓝 (F3.source q), DifferentiableAt ℝ f y)
    (agree : f ∘ F3.source =ᶠ[𝓝 q] cylinderProfile a κ σ b δ h) :
    let M : Mat := !![a,0,0; a*σ,a*κ,0; s,0,b]
    placementGram f =ᶠ[𝓝 (F3.source q)] rotatedCylinderTensor (M.transpose*M) := by
  dsimp only
  rw [← F3.source_map_nhds q hr]
  change ∀ᶠ p in 𝓝 q, placementGram f (F3.source p) = _
  have radial := (continuous_apply (0 : Fin 3)).continuousAt (x := q)
  filter_upwards [radial.eventually (lt_mem_nhds hr),radial.eventually reg,radial.eventually slope,
    (F3.source_smooth q).continuousAt.eventually diff,agree.eventuallyEq_nhds] with p hp dh hs df eq
  rw [show placementGram f (F3.source p) = _ from cartesian_gram_of_polar_germ hp df eq]
  apply congrArg (fun A => rotatedCylinderTensor A (F3.source p))
  dsimp only [cylindricalGram]
  rw [cylinder_profile_jac _ _ _ _ _ _ hp dh,hs,transpose_mul,Matrix.mul_assoc,
    ← Matrix.mul_assoc (F3.rotation _).transpose,F3.rotation_transpose_mul,one_mul]

/-- On a constant-trace germ the physical radial–axial force defect at
the mark is exactly minus b times the residual height derivative over r². -/
theorem marked_profile_reading {f : V → V} {a κ σ b δ τ : ℝ} {h : ℝ → ℝ} {q : V}
    (hr : 0 < q 0) (reg : ContDiffAt ℝ 1 h (q 0))
    (trace : ∀ᶠ p in 𝓝 q, (cylindricalGram (cylinderProfile a κ σ b δ h) p).trace = τ)
    (diff : ∀ᶠ y in 𝓝 (F3.source q), DifferentiableAt ℝ f y)
    (agree : f ∘ F3.source =ᶠ[𝓝 q] cylinderProfile a κ σ b δ h) :
    radialAxialDefect (divergence (placementGram f)) (F3.source q) = -(b*deriv h (q 0))/(q 0)^2 := by
  have slope := slope_germ_of_profile_trace hr reg trace
  have germ := gram_germ_of_fixed_slope hr ((reg.eventually (by norm_num)).mono fun _ d => d.differentiableAt le_rfl)
    slope diff agree
  let M : Mat := !![a,0,0; a*σ,a*κ,0; deriv h (q 0),0,b]
  have ρ : radiusSq (F3.source q)=(q 0)^2 := BlockStress.radius_cyl _ _ _
  have pos : 0 < radiusSq (F3.source q) := ρ.symm ▸ sq_pos_of_pos hr
  have entry : (M.transpose*M) 2 0=b*deriv h (q 0) := by simp [M,mul_apply,Fin.sum_univ_three]
  exact (radial_axial_congr (divergence_germ_congr germ)).trans
    ((radial_axial_reading (M.transpose*M) pos).trans (by rw [entry,ρ]))

/-- A single physical force reading at the mark, with local trace and
regularity, yields constant height on a neighborhood of its radius. -/
theorem constant_height_at_mark {f : V → V} {a κ σ b δ τ : ℝ} {h : ℝ → ℝ} {q : V}
    (hr : 0 < q 0) (hb : b ≠ 0) (reg : ContDiffAt ℝ 1 h (q 0))
    (trace : ∀ᶠ p in 𝓝 q, (cylindricalGram (cylinderProfile a κ σ b δ h) p).trace = τ)
    (diff : ∀ᶠ y in 𝓝 (F3.source q), DifferentiableAt ℝ f y)
    (agree : f ∘ F3.source =ᶠ[𝓝 q] cylinderProfile a κ σ b δ h)
    (closed : radialAxialDefect (divergence (placementGram f)) (F3.source q)=0) :
    h =ᶠ[𝓝 (q 0)] fun _ => h (q 0) := by
  have measurement := (marked_profile_reading hr reg trace diff agree).symm.trans closed
  have zero := (mul_eq_zero.mp (neg_eq_zero.mp ((div_eq_zero_iff.mp measurement).resolve_right
    (pow_ne_zero 2 hr.ne')))).resolve_left hb
  apply height_germ_of_zero_slope ((reg.eventually (by norm_num)).mono fun _ d => d.differentiableAt le_rfl)
  simpa only [zero] using slope_germ_of_profile_trace hr reg trace

/-- Family membership with a local trace germ and one radial–axial test
at the given Cartesian base. All angle and height origins are allowed. -/
theorem arbitrary_marked_cylinder {c : Chart} {q : V} {a κ σ b δ τ : ℝ} {h : ℝ → ℝ}
    (ha : 0 < a) (vol : a^2*κ*b=1) (hr : 0 < q 0) (mark : F3.source q=c.base.coords)
    (reg : ContDiffAt ℝ 1 h (q 0))
    (trace : ∀ᶠ p in 𝓝 q, (cylindricalGram (cylinderProfile a κ σ b δ h) p).trace = τ)
    (agree : placed c ∘ F3.source =ᶠ[𝓝 q] cylinderProfile a κ σ b δ h)
    (closed : radialAxialDefect (divergence (placementGram (placed c))) c.base.coords=0) :
    listedFamily c (.logCylinder a κ σ b 1 ha one_pos vol) := by
  have hb : b≠0 := fun hz => by simp [hz] at vol
  have diff : ∀ᶠ y in 𝓝 (F3.source q), DifferentiableAt ℝ (placed c) y := by
    rw [mark]
    filter_upwards [c.openSource.mem_nhds c.hasBase] with y hy
    exact (c.smooth.contDiffAt (c.openSource.mem_nhds hy)).differentiableAt (by simp)
  have flat := constant_height_at_mark hr hb reg trace diff agree (mark ▸ closed)
  apply listed_log_profile ha (by linear_combination vol) hr mark (θ₀ := δ) (h₀ := h (q 0))
  apply agree.trans
  filter_upwards [(continuous_apply (0 : Fin 3)).continuousAt.eventually flat] with p hp
  simp only [cylinderProfile,hp]

end
end Ericksen.Plane.Meridian
