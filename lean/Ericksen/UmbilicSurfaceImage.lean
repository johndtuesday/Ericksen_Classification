import Ericksen.PrincipalSurfaceImage

namespace Ericksen.Variable
open Set Metric Filter Topology Matrix Ericksen.Local Ericksen.Phase Ericksen.Plane Ericksen.Frame
open scoped ContDiff
noncomputable section

/-- Along a unit normal ray from a sphere center, its squared-radius
defining function has derivative twice the signed radius. -/
theorem sphere_radius_reading (C : V) {n : V} (nn : dot n n=1) (r : ℝ) :
    surfaceRadiusSquared C 0 (C+r • n)=r^2 ∧
      fderiv ℝ (surfaceRadiusSquared C 0) (C+r • n) n=2*r := by
  have law (s : ℝ) : surfaceRadiusSquared C 0 (C+s • n)=s^2 := by
    unfold surfaceRadiusSquared;rw [add_sub_cancel_left]
    change dotProduct _ _-(dotProduct 0 _)^2=_
    rw [zero_dotProduct,smul_dotProduct,dotProduct_smul]
    change s*(s*dot n n)-(0:ℝ)^2=s^2
    rw [nn];ring
  have dl : HasDerivAt (fun s : ℝ=>C+s • n) n r := by
    simpa using (hasDerivAt_const r C).add ((hasDerivAt_id r).smul_const n)
  have d:=((surface_radius_smooth C 0).differentiable (by simp) (C+r • n)).hasFDerivAt.comp_hasDerivAt r dl
  rw [show surfaceRadiusSquared C 0 ∘ (fun s : ℝ=>C+s • n)=fun s=>s^2 from funext law] at d
  exact ⟨law r,d.unique (by simpa using (hasDerivAt_id r).pow 2)⟩

/-- A regular constant-umbilic germ is relatively open in its actual plane
or sphere. The scalar Weingarten equation and the unit normal are taken
in arbitrary original parameters. No chosen principal coordinates or
smooth tangent eigenvectors enter either conclusion. -/
theorem umbilic_immersion_open_image {X N : P→V} {k : ℝ} {z : P}
    (sx : ContDiffAt ℝ 1 X z) (rank : Function.Injective (fderiv ℝ X z))
    (law : ∀ᶠ u in 𝓝 z,DifferentiableAt ℝ X u ∧ DifferentiableAt ℝ N u ∧
      fderiv ℝ N u=(-k) • fderiv ℝ X u)
    (norm : ∀ᶠ u in 𝓝 z,dot (N u) (N u)=1 ∧ ∀ w,dot (N u) (fderiv ℝ X u w)=0) :
    (k=0 → (∀ᶠ u in 𝓝 z,dot (N z) (X u)=dot (N z) (X z)) ∧
      ∀ U∈𝓝 z,∀ᶠ y in 𝓝 (X z),dot (N z) y=dot (N z) (X z) → ∃ u∈U,X u=y) ∧
    (k≠0 → ∃ C : V,(∀ᶠ u in 𝓝 z,surfaceRadiusSquared C 0 (X u)=k⁻¹^2) ∧
      ∀ U∈𝓝 z,∀ᶠ y in 𝓝 (X z),surfaceRadiusSquared C 0 y=k⁻¹^2 → ∃ u∈U,X u=y) := by
  obtain ⟨r,hr,data⟩:=Metric.mem_nhds_iff.mp (law.and norm)
  obtain ⟨plane,sphere⟩:=umbilic_parallel_layers (X:=X) (N:=N) isOpen_ball (convex_ball z r).isPreconnected
    (fun u hu=>(data hu).1) (fun u hu=>(data hu).2) (mem_ball_self hr)
  constructor
  · intro hk
    have loc : (axisForm (N z) ∘ X) =ᶠ[𝓝 z] fun _=>axisForm (N z) (X z) := by
      filter_upwards [ball_mem_nhds z hr] with u hu
      simpa only [Function.comp_apply,axisForm_apply,zero_smul,add_zero] using (plane hk u hu).2 0
    have live : fderiv ℝ (axisForm (N z)) (X z) (N z)≠0 := by
      rw [(axisForm (N z)).hasFDerivAt.fderiv,axisForm_apply,norm.self_of_nhds.1];norm_num
    exact ⟨loc,fun U hu=>surface_fills_regular_level sx (axisForm (N z)).contDiff.contDiffAt rank live loc hu⟩
  · intro hk
    obtain ⟨C,all⟩:=sphere hk
    have pair : ∀ᶠ u in 𝓝 z,surfaceRadiusSquared C 0 (X u)=k⁻¹^2 ∧
        fderiv ℝ (surfaceRadiusSquared C 0) (X u) (N u)=2*(-k⁻¹) := by
      filter_upwards [ball_mem_nhds z hr,norm] with u hu nu
      have eq : X u=C+(-k⁻¹) • N u := by simpa using (all u hu 0).1
      simpa only [eq,neg_sq] using sphere_radius_reading C nu.1 (-k⁻¹)
    have base:=pair.self_of_nhds
    have reg : fderiv ℝ (surfaceRadiusSquared C 0) (X z) (N z)≠0 := by
      rw [base.2];exact mul_ne_zero (by norm_num) (neg_ne_zero.mpr (inv_ne_zero hk))
    have loc : (surfaceRadiusSquared C 0 ∘ X) =ᶠ[𝓝 z] fun _=>surfaceRadiusSquared C 0 (X z) :=
      pair.mono fun _ h=>h.1.trans base.1.symm
    refine ⟨C,pair.mono (fun _ h=>h.1),fun U hu=>?_⟩
    simpa only [base.1] using surface_fills_regular_level sx
      (contDiffAt_infty.mp (surface_radius_smooth C 0).contDiffAt 1) rank reg loc hu

end
end Ericksen.Variable
