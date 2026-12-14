import Ericksen.LongitudeMeridianJets

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Local Frame Phase Matrix

private def latitudeLine (r t : ℝ) : P := ![r,r*t]

private theorem line_derivative (r t : ℝ) : HasDerivAt (latitudeLine r) (r • basisVector 1) t := by
  apply hasDerivAt_pi.mpr; intro i; fin_cases i
  · simpa [latitudeLine,basisVector] using (hasDerivAt_const t r)
  · simpa [latitudeLine,basisVector] using (hasDerivAt_id' t).const_mul r

/-- On an open physical meridian germ, inclination rigidity applies on
a short vertical segment through its mark, at arbitrary radius and height. -/
theorem axial_longitude_zero_at {ψ : P → ℝ} {p : P} {c K h : ℝ} (hp : 0<p 0)
    (reg : ∀ᶠ y in 𝓝 p,ContDiffAt ℝ 2 ψ y)
    (euler : ∀ᶠ y in 𝓝 p,fderiv ℝ ψ y y=c)
    (energy : ∀ᶠ y in 𝓝 p,(y 0)^2*((partial₂ 0 ψ y)^2+(partial₂ 1 ψ y)^2)=K)
    (pressure : ∀ᶠ y in 𝓝 p,3*(y 0*partial₂ 0 ψ y)+(y 0)^2*
      (partial₂ 0 (partial₂ 0 ψ) y+partial₂ 1 (partial₂ 1 ψ) y)=h) :
    h=2*c ∧ partial₂ 1 ψ p=0 := by
  let r := p 0
  let t₀ := p 1/r
  let q := latitudeLine r
  let v := fun t => r*partial₂ 1 ψ (q t)
  have nonzero : r≠0 := hp.ne'
  have base : q t₀=p := by
    ext i; fin_cases i
    · rfl
    · change r*(p 1/r)=p 1; field_simp
  have near : Tendsto q (𝓝 t₀) (𝓝 p) := base ▸ (line_derivative r t₀).continuousAt.tendsto
  have ode : ∀ᶠ t in 𝓝 t₀, HasDerivAt v (((h-2*c)+t*v t)/(1+t^2)) t := by
    filter_upwards [near.eventually reg,near.eventually (eventually_eventually_nhds.mpr euler),near.eventually pressure] with t sm eu pr
    have d := ((longitude_partial_diff sm 1).hasFDerivAt.comp_hasDerivAt t (line_derivative r t)).const_mul r
    have jet := longitude_axial_jet (q:=q t) hp sm eu pr
    have tt : q t 1/q t 0=t := by change r*t/r=t; field_simp
    rw [tt] at jet
    convert d using 1
    rw [map_smul]; dsimp only [smul_eq_mul]
    apply (div_eq_iff (by positivity : (1+t^2)≠0)).mpr
    change (h-2*c)+t*(r*partial₂ 1 ψ (q t)) = _
    change (1+t^2)*(r^2*fderiv ℝ (partial₂ 1 ψ) (q t) (basisVector 1))=h-2*c+t*(r*partial₂ 1 ψ (q t)) at jet
    linear_combination (norm:=ring_nf) -jet
  have norm : ∀ᶠ t in 𝓝 t₀,(c-t*v t)^2+(v t)^2=K := by
    filter_upwards [near.eventually energy,near.eventually euler] with t en eu
    rw [longitude_derivative_coordinates] at eu
    change r*partial₂ 0 ψ (q t)+(r*t)*partial₂ 1 ψ (q t)=c at eu
    have val : c-t*v t=r*partial₂ 0 ψ (q t) := by dsimp [v]; linarith only [eu]
    rw [val]
    change (r*_)^2+(r*_)^2=K
    convert en using 1; change _ = r^2*_; ring
  obtain ⟨B,hv⟩ := longitude_inclination_rigidity ode norm
  have van := hv.self_of_nhds
  change r*partial₂ 1 ψ (q t₀)=0 at van
  rw [base] at van
  exact ⟨sub_eq_zero.mp B,(mul_eq_zero.mp van).resolve_left nonzero⟩

/-- The pressure-normalized, fixed-energy Euler phase is locally a
logarithm of source radius. Its coefficient is the Euler reading, and
its pressure forcing is twice that reading. -/
theorem local_longitude_log_profile {ψ : P → ℝ} {p : P} {c K h : ℝ} (hp : 0<p 0) (cp : ContDiffAt ℝ 2 ψ p)
    (euler : ∀ᶠ y in 𝓝 p,fderiv ℝ ψ y y=c)
    (energy : ∀ᶠ y in 𝓝 p,(y 0)^2*((partial₂ 0 ψ y)^2+(partial₂ 1 ψ y)^2)=K)
    (pressure : ∀ᶠ y in 𝓝 p,3*(y 0*partial₂ 0 ψ y)+(y 0)^2*
      (partial₂ 0 (partial₂ 0 ψ) y+partial₂ 1 (partial₂ 1 ψ) y)=h) :
    h=2*c ∧ K=c^2 ∧ ∃ δ : ℝ,ψ =ᶠ[𝓝 p] fun y => c*Real.log (y 0)+δ := by
  have reg : ∀ᶠ y in 𝓝 p, ContDiffAt ℝ 2 ψ y := cp.eventually (by norm_num)
  have both := axial_longitude_zero_at hp reg euler energy pressure
  have columns : ∀ᶠ y in 𝓝 p, partial₂ 1 ψ y=0 ∧ y 0*partial₂ 0 ψ y=c := by
    filter_upwards [(continuousAt_apply (x:=p) (i:=0)).eventually (lt_mem_nhds hp),eventually_eventually_nhds.mpr reg,
      eventually_eventually_nhds.mpr euler,eventually_eventually_nhds.mpr energy,eventually_eventually_nhds.mpr pressure] with y hy sm eu en pr
    have ax := (axial_longitude_zero_at hy sm eu en pr).2
    have v := eu.self_of_nhds; rw [longitude_derivative_coordinates,ax,mul_zero,add_zero] at v
    exact ⟨ax,v⟩
  let W := fun y : P => ψ y-c*Real.log (y 0)
  have zero : ∀ᶠ y in 𝓝 p,HasFDerivAt W (0 : P →L[ℝ] ℝ) y := by
    filter_upwards [(continuousAt_apply (x:=p) (i:=0)).eventually (lt_mem_nhds hp),columns,reg] with y hy col sm
    let pr := (ContinuousLinearMap.proj 0 : P →L[ℝ] ℝ)
    have logd := (Real.hasDerivAt_log hy.ne').comp_hasFDerivAt y pr.hasFDerivAt
    have d := (sm.differentiableAt (by norm_num)).hasFDerivAt.sub (logd.const_mul c)
    apply d.congr_fderiv
    ext v
    simp [pr,longitude_derivative_coordinates ψ y v,col.1]
    field_simp [hy.ne']; linear_combination (norm:=ring_nf) v 0*col.2
  have en := energy.self_of_nhds
  rw [columns.self_of_nhds.1,zero_pow (by decide : 2≠0),add_zero,←mul_pow,columns.self_of_nhds.2] at en
  refine ⟨both.1,en.symm,W p,?_⟩
  filter_upwards [stationary_longitude_germ zero] with y hy
  exact (sub_eq_iff_eq_add.mp hy).trans (add_comm _ _)

end
end Ericksen.Plane
