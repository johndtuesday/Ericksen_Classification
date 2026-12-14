import Ericksen.LocalShellPoisson

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes

/-- The constant-source equation in every nonpolar, positive-radius
shell representation on a single physical neighborhood of the mark. -/
def shellPoissonGerm (Q : V → ℝ) (Y : Generator 1) (p x : V) (K : ℝ) : Prop :=
  ∀ᶠ z in 𝓝 x,∀ (U : Mat) (r θ φ ω : ℝ),U.transpose*U=1 → U.det=1 →
    Y.spin=ω • U.mulVec (basisVector 2) → 0<r → Real.sin θ≠0 → z=shellPoint p U r θ φ →
    shellOperator ω (shellProfile Q p U r) θ φ=K

/-- Local Poisson data and the actual similarity orbit give the normalized
shell equation with the same source on all regular angular patches. -/
theorem shell_poisson_of_orbits (Q : V → ℝ) (Y : Generator 1) (p x : V) (K : ℝ)
    (cen : Y.field p=0) (reg : ContDiffAt ℝ 2 Q x)
    (data : ∀ᶠ y in 𝓝 x,shearLaplacian Q y=K ∧ ∀ᶠ t in 𝓝 (0:ℝ),Q (properRay Y p y t)=Real.exp (2*t)*Q y) :
    shellPoissonGerm Q Y p x K := by
  have sm:=reg.eventually (by norm_num)
  have eu:=(sm.and data).mono fun y h=>proper_orbit_euler Q Y p y cen (h.1.differentiableAt (by decide)) h.2.2
  filter_upwards [sm,data,eventually_eventually_nhds.mpr eu] with z sz hz ez
  intro U r θ φ ω ort pos spin hr ns pt
  subst z
  exact (local_shell_laplacian Q Y p U r θ φ ω cen ort pos spin hr.ne' ns sz ez).trans hz.1

/-- The centered squared norm inherits the local C² regularity of a
placement, independently of the position of the chosen center. -/
theorem squared_radius_regular (G : V → V) (x p : V) (reg : ContDiffAt ℝ 2 G x) :
    ContDiffAt ℝ 2 (fun y=>dot (G y-p) (G y-p)) x := by
  let F:=fun y=>G y-p
  have sm : ContDiffAt ℝ 2 F x:=reg.sub contDiffAt_const
  exact ContDiffAt.sum fun i _=>(contDiffAt_pi.mp sm i).mul (contDiffAt_pi.mp sm i)

/-- The original forward physical placement gives the signed angular Poisson
equation in every regular aligned shell through the physical neighborhood. -/
theorem forward_physical_shell {d : V} (f : BasedFrame d) (Y D : Generator 1) (sd : D.spin=0)
    (push : ∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x (Y.field x)=D.field (placed f.chart x)) :
    ∃ p q P,Y.field q=0 ∧ D.field p=0 ∧ pressureBalances (pullMetric (placed f.chart)) P f.chart.base.coords ∧
      shellPoissonGerm (fun y=>dot (placed f.chart y-p) (placed f.chart y-p)) Y q f.chart.base.coords
        (2*(fderiv ℝ P f.chart.base.coords (Y.field f.chart.base.coords)+(diagonal d).trace)) := by
  obtain ⟨p,q,P,yq,dp,bal,eq⟩:=forward_mixed_poisson f Y D sd push
  exact ⟨p,q,P,yq,dp,bal,shell_poisson_of_orbits _ Y q _ _ yq
    (squared_radius_regular _ _ _ ((f.chart.smooth.contDiffAt (f.chart.openSource.mem_nhds f.chart.hasBase)).of_le (by decide))) eq⟩

/-- The original inverse physical placement gives the signed angular Poisson
equation in every regular aligned shell through the physical neighborhood. -/
theorem inverse_physical_shell {d : V} (f : BasedFrame d) (D Y : Generator 1) (sd : D.spin=0)
    (push : ∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x (D.field x)=Y.field (placed f.chart x)) :
    ∃ p q P,D.field p=0 ∧ Y.field q=0 ∧ pressureBalances (pullMetric (inverseCoord f.chart)) P f.point ∧
      shellPoissonGerm (fun y=>dot (inverseCoord f.chart y-p) (inverseCoord f.chart y-p)) Y q f.point
        (2*(fderiv ℝ P f.point (Y.field f.point)+(diagonal d).adjugate.trace)) := by
  obtain ⟨p,q,P,dp,yq,bal,eq⟩:=inverse_mixed_poisson f D Y sd push
  exact ⟨p,q,P,dp,yq,bal,shell_poisson_of_orbits _ Y q _ _ yq
    (squared_radius_regular _ _ _ ((f.chart.smoothInverse.contDiffAt (f.chart.openTarget.mem_nhds (f.chart.mapsTo _ f.chart.hasBase))).of_le (by decide))) eq⟩
end
end Ericksen.Plane.Dilation
