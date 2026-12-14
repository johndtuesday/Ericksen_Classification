import Ericksen.PairedLatitudeContinuation

namespace Ericksen.Variable
open Set Filter Topology Ericksen.Plane Ericksen.Local Ericksen.Frame
noncomputable section

/-- The complete scalar implication of Lemma I.1. Local C² forward and reverse
pressure equations, reciprocal norm, signed volume, and the two interior
latitudes imply the constant-affine or nonconstant-quadratic alternative. -/
theorem paired_norm_classification {N M y : ℝ→ℝ} {x κ A B : ℝ} (hx : x∈Ioo (-1:ℝ) 1)
    (hy : y x∈Ioo (-1:ℝ) 1) (k : κ≠0) (pos : 0<N x)
    (sm : ContDiffAt ℝ 2 N x) (im : ContDiffAt ℝ 2 M (y x))
    (vol : ∀ᶠ t in 𝓝 x,HasDerivAt y (κ/(Real.sqrt (N t))^3) t)
    (recip : (fun t=>M (y t)) =ᶠ[𝓝 x] fun t=>(N t)⁻¹)
    (fEq : angularNormOperator N =ᶠ[𝓝 x] fun _=>A) (iEq : angularNormOperator M =ᶠ[𝓝 (y x)] fun _=>B) :
    (∃ μ c : ℝ,0<μ ∧ (N =ᶠ[𝓝 x] fun _=>μ) ∧ y =ᶠ[𝓝 x] fun t=>κ/(Real.sqrt μ)^3*t+c) ∨
      ∃ μ b : ℝ,b*μ≠0 ∧ (N =ᶠ[𝓝 x] fun t=>μ+b*t^2) ∧ y =ᶠ[𝓝 x] fun t=>κ*t/(μ*Real.sqrt (N t)) := by
  exact paired_norm_alternatives k pos sm im vol recip fEq iEq
    (paired_scalar_continuation hx hy k pos sm fEq vol recip)

/-- The forward pressure equation and signed volume construct an analytic reverse
norm germ at the actual target latitude. Its reciprocal reading holds on the
original forward germ, before imposing any reverse pressure equation. -/
theorem analytic_reciprocal_reading {N y : ℝ→ℝ} {x κ A : ℝ} (hx : x∈Ioo (-1:ℝ) 1)
    (k : κ≠0) (pos : 0<N x) (sm : ContDiffAt ℝ 2 N x)
    (fEq : angularNormOperator N =ᶠ[𝓝 x] fun _=>A)
    (vol : ∀ᶠ t in 𝓝 x,HasDerivAt y (κ/(Real.sqrt (N t))^3) t) :
    ∃ M : ℝ→ℝ,AnalyticAt ℝ M (y x) ∧ (fun t=>M (y t)) =ᶠ[𝓝 x] fun t=>(N t)⁻¹ := by
  obtain ⟨a,b,eq⟩:=local_legendre_representation hx sm fEq
  have an:=((legendre_extension_analytic A a b x hx).congr eq.symm)
  have ay:=analytic_of_local_primitive
    (analyticAt_const.div ((meridian_sqrt_analytic an pos).pow 3) (pow_ne_zero _ (Real.sqrt_pos.mpr pos).ne')) vol
  let v:=κ/(Real.sqrt (N x))^3
  have nd : v≠0:=div_ne_zero k (pow_ne_zero _ (Real.sqrt_pos.mpr pos).ne')
  have ds : HasStrictDerivAt y v x:=by dsimp [v];rw [←vol.self_of_nhds.deriv];exact ay.hasStrictFDerivAt.hasStrictDerivAt
  let e:=(ds.hasStrictFDerivAt_equiv nd).toPartialHomeomorph y
  have hs : x∈e.source:=(ds.hasStrictFDerivAt_equiv nd).mem_toPartialHomeomorph_source
  have left (t) (h : t∈e.source) : e.symm (y t)=t:=e.left_inv h
  have ai:=latitude_inverse_germ ay vol.self_of_nhds nd (Filter.mem_of_superset (e.open_source.mem_nhds hs) left)
  refine ⟨fun z=>(N (e.symm z))⁻¹,?_,?_⟩
  · exact (((left x hs).symm ▸ an : AnalyticAt ℝ N (e.symm (y x))).comp ai.2).inv (by
      change N (e.symm (y x))≠0;rw [left x hs];exact pos.ne')
  · filter_upwards [e.open_source.mem_nhds hs] with t ht
    rw [left t ht]

end
end Ericksen.Variable
