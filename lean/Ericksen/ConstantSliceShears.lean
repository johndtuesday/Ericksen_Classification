import Ericksen.PairedLeafEvolution
namespace Ericksen.OneTwist
open Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Plane
open scoped ContDiff
noncomputable section

/-- A scalar constant only on the horizontal slice through the mark has
zero derivative along either horizontal axis at the mark. -/
theorem leaf_constant_direction {g : V → ℝ} {z : V} (dg : DifferentiableAt ℝ g z)
    (flat : ∀ᶠ y in 𝓝 z,y 0=z 0 → g y=g z) {i : Fin 3} (hi : i≠0) : pd i g z=0 := by
  let ray:=fun t : ℝ=>z+t • basisVector i
  have dr : HasDerivAt ray (basisVector i) 0 := by simpa [ray] using
    (((hasDerivAt_id (0:ℝ)).smul_const (basisVector i : V)).const_add z)
  have pt : ray 0=z:=by simp [ray]
  have lim : Tendsto ray (𝓝 0) (𝓝 z) := by simpa only [pt] using dr.continuousAt.tendsto
  have eq : (fun t=>g (ray t)) =ᶠ[𝓝 0] fun _=>g z := by
    filter_upwards [lim.eventually flat] with t h
    exact h (by simp [ray,basisVector,hi,Ne.symm hi])
  have d : DifferentiableAt ℝ g (ray 0) := by rwa [pt]
  have rate:=d.hasFDerivAt.comp_hasDerivAt 0 dr
  have comp : HasDerivAt (fun t=>g (ray t)) (pd i g z) 0 := by simpa only [pt] using rate
  exact comp.unique ((hasDerivAt_const (0:ℝ) (g z)).congr_of_eventuallyEq eq)

/-- Local constancy on a single horizontal slice forces both first
horizontal derivatives and the pure x second derivative to vanish.
No condition is made on neighboring slice labels. -/
theorem leaf_constant_lapse_partials {u : V → ℝ} {z : V} (su : ContDiffAt ℝ 2 u z)
    (flat : ∀ᶠ y in 𝓝 z,y 0=z 0 → u y=u z) :
    pd 1 u z=0 ∧ pd 2 u z=0 ∧ pd 1 (pd 1 u) z=0 := by
  have ux:=leaf_constant_direction (su.differentiableAt (by decide)) flat (by decide : (1:Fin 3)≠0)
  refine ⟨ux,leaf_constant_direction (su.differentiableAt (by decide)) flat (by decide : (2:Fin 3)≠0),?_⟩
  have dx : DifferentiableAt ℝ (pd 1 u) z := ((su.fderiv_right (m:=1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt le_rfl
  apply leaf_constant_direction dx _ (by decide : (1:Fin 3)≠0)
  filter_upwards [eventually_eventually_nhds.mpr flat,su.eventually (by norm_num)] with y ly sy
  intro t
  rw [ux]
  apply leaf_constant_direction (sy.differentiableAt (by decide)) _ (by decide : (1:Fin 3)≠0)
  filter_upwards [ly] with w hw
  exact fun same=>(hw (same.trans t)).trans (ly.self_of_nhds t).symm

/-- The first diagonal comparison rules out shear at any point where
the first horizontal gradient and pure x lapse curvature readings all
vanish. This requires difference only of the horizontal weights. -/
theorem lapse_jet_excludes_shear {u v P Q : V → ℝ} {z : V} {d₁ d₂ d₃ : ℝ}
    (p₁ : 0<d₁) (p₂ : 0<d₂) (ne : d₁≠d₂) (law : pairedNormalLogAt u v P Q d₁ d₂ d₃ z)
    (ux : pd 1 u z=0) (uy : pd 2 u z=0) (xx : pd 1 (pd 1 u) z=0) :
    pd 2 P z=0 ∧ pd 1 Q z=0 := by
  have row:=law.2.2.1
  simp only [ux,uy,xx,zero_pow (by decide : 2≠0),mul_zero,zero_mul,add_zero,sub_zero,zero_sub] at row
  have fac : (d₁-d₂)/(4*Real.exp (2*u z))≠0 := div_ne_zero (sub_ne_zero.mpr ne) (by positivity)
  have sum:=(mul_eq_zero.mp row.symm).resolve_left fac
  have ca : 0<d₁/d₂*Real.exp (-(2*u z+2*v z))^2/Real.exp (2*v z) := by positivity
  have cb : 0<3*Real.exp (2*v z) := by positivity
  constructor
  · by_contra nonzero
    linarith only [sum,mul_nonneg cb.le (sq_nonneg (pd 1 Q z)),mul_pos ca (sq_pos_of_ne_zero nonzero)]
  · by_contra nonzero
    linarith only [sum,mul_nonneg ca.le (sq_nonneg (pd 2 P z)),mul_pos cb (sq_pos_of_ne_zero nonzero)]

/-- Leafwise constant physical lapse forces both shear readings to
vanish at that leaf. Constancy is required only on the slice through z. -/
theorem constant_slice_excludes_shears {u v P Q : V → ℝ} {z : V} {d₁ d₂ d₃ : ℝ}
    (p₁ : 0<d₁) (p₂ : 0<d₂) (ne : d₁≠d₂) (law : pairedNormalLogAt u v P Q d₁ d₂ d₃ z)
    (su : ContDiffAt ℝ 2 u z) (flat : ∀ᶠ y in 𝓝 z,y 0=z 0 → Real.exp (u y)=Real.exp (u z)) :
    pd 2 P z=0 ∧ pd 1 Q z=0 := by
  obtain ⟨ux,uy,xx⟩:=leaf_constant_lapse_partials su (flat.mono fun _ h t=>Real.exp_injective (h t))
  exact lapse_jet_excludes_shear p₁ p₂ ne law ux uy xx
end
end Ericksen.OneTwist
