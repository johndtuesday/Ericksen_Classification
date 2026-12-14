import Ericksen.InverseAngularCurrent

namespace Ericksen.Plane.Meridian
open Set Filter Topology Local Phase Frame RadialLift Cartesian Matrix
noncomputable section

private theorem partial_analytic {f : P → ℝ} {y : P} (a : AnalyticAt ℝ f y) (i : Fin 2) :
    AnalyticAt ℝ (partial₂ i f) y :=
  ((ContinuousLinearMap.apply ℝ ℝ (basisVector i : P)).analyticAt _).comp a.fderiv

theorem inverse_mobility_analytic {R Z : P → ℝ} {y : P} (v : ℝ) (hy : 0<y 0)
    (rr : AnalyticAt ℝ R y) (rz : AnalyticAt ℝ Z y) (i j : Fin 2) :
    AnalyticAt ℝ (fun z => inverseRotationMobility R Z v z i j) y := by
  have gram (a b : Fin 2) : AnalyticAt ℝ (fun z => meridianGram R Z z a b) y :=
    ((partial_analytic rr a).mul (partial_analytic rr b)).add ((partial_analytic rz a).mul (partial_analytic rz b))
  have scalar : AnalyticAt ℝ (fun z : P => v^2*(R z)^2/(z 0)^2) y :=
    (analyticAt_const.mul (rr.pow 2)).div (((ContinuousLinearMap.proj 0 : P →L[ℝ] ℝ).analyticAt _).pow 2)
      (pow_ne_zero 2 hy.ne')
  apply scalar.mul
  fin_cases i <;> fin_cases j <;> simp only [adjugate_fin_two,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons,
    Matrix.cons_val_fin_one] <;> first | exact gram _ _ | exact (gram _ _).neg

private theorem angle_density_analytic {R Z ψ : P → ℝ} {y : P} (w v : ℝ)
    (rr : AnalyticAt ℝ R y) (rz : AnalyticAt ℝ Z y) (rp : AnalyticAt ℝ ψ y) :
    AnalyticAt ℝ (inverseAngleDensity R Z ψ w v) y := by
  let a := partial_analytic rr
  let b := partial_analytic rz
  let c := partial_analytic rp
  exact (analyticAt_const.mul ((ContinuousLinearMap.proj 0 : P →L[ℝ] ℝ).analyticAt _)).mul
    (((((a 0).mul (b 1)).sub ((a 1).mul (b 0))).pow 2).add (((rr.mul analyticAt_const).pow 2).mul
      (((((a 0).mul (c 1)).sub ((a 1).mul (c 0))).pow 2).add ((((b 0).mul (c 1)).sub ((b 1).mul (c 0))).pow 2))))

private theorem weighted_row_analytic {M : P → Fin 2 → Fin 2 → ℝ} {ψ : P → ℝ} {y : P} (i : Fin 2)
    (entries : ∀ i j,AnalyticAt ℝ (fun z => M z i j) y) (rp : AnalyticAt ℝ ψ y) :
    AnalyticAt ℝ (fun z : P => (z 0)^3*quotientFlux M ψ i z) y := by
  apply (((ContinuousLinearMap.proj 0 : P →L[ℝ] ℝ).analyticAt _).pow 3).mul
  exact Finset.univ.analyticAt_sum (fun j _ => (entries i j).mul (partial_analytic rp j))

/-- Taking the true divergence drops the angular component. The two
remaining terms give the negative of the weighted quotient operator. -/
theorem inverse_angular_divergence {R Z ψ : P → ℝ} {p : V} (w v : ℝ) (hr : 0<p 0)
    (rr : AnalyticAt ℝ R (radiusHeight p)) (rz : AnalyticAt ℝ Z (radiusHeight p))
    (rp : AnalyticAt ℝ ψ (radiusHeight p)) :
    vectorDiv (inverseAngularFlux R Z ψ w v) p= -weightedFluxDivergence (inverseRotationMobility R Z v) ψ (radiusHeight p) := by
  let y := radiusHeight p
  let F := fun i (z : P) => (z 0)^3*quotientFlux (inverseRotationMobility R Z v) ψ i z
  have diff (i) : DifferentiableAt ℝ (F i) y :=
    (weighted_row_analytic i (inverse_mobility_analytic v hr rr rz) rp).differentiableAt
  have pass {A : P → ℝ} (h : DifferentiableAt ℝ A y) (i : Fin 3) :
      partialD i (A ∘ radiusHeight) p=fderiv ℝ A y (radiusHeight (basisVector i)) := by
    simp [partialD,fderiv_comp p h radiusHeight.differentiableAt,radiusHeight.fderiv,y]
  have e0 : radiusHeight (basisVector 0)=basisVector 0 := by ext j; fin_cases j <;> rfl
  have e1 : radiusHeight (basisVector 1)=0 := by ext j; fin_cases j <;> rfl
  have e2 : radiusHeight (basisVector 2)=basisVector 1 := by ext j; fin_cases j <;> rfl
  unfold vectorDiv weightedFluxDivergence
  rw [Fin.sum_univ_three,Fin.sum_univ_two]
  change partialD 0 ((fun z => -(F 0 z)) ∘ radiusHeight) p+
    partialD 1 (inverseAngleDensity R Z ψ w v ∘ radiusHeight) p+
    partialD 2 ((fun z => -(F 1 z)) ∘ radiusHeight) p= -(fderiv ℝ (F 0) y (basisVector 0)+fderiv ℝ (F 1) y (basisVector 1))
  rw [pass (diff 0).neg,pass (angle_density_analytic w v rr rz rp).differentiableAt,pass (diff 1).neg,
    e0,e1,e2,(diff 0).hasFDerivAt.neg.fderiv,(diff 1).hasFDerivAt.neg.fderiv]
  simp [add_comm]

/-- Analytic continuation of a matrix-valued mobility equation on the open
positive half-plane. No ellipticity or behavior at the axis is needed here. -/
theorem weighted_source_of_analytic_germ {M : P → Fin 2 → Fin 2 → ℝ} {ψ : P → ℝ} {x : P} {k : ℝ}
    (hx : 0<x 0) (reg : ∀ i j,AnalyticOnNhd ℝ (fun y => M y i j) {y | 0<y 0})
    (rp : AnalyticOnNhd ℝ ψ {y | 0<y 0}) (source : ∀ᶠ y in 𝓝 x,weightedFluxDivergence M ψ y=k*y 0) :
    ∀ y : P, 0<y 0 → weightedFluxDivergence M ψ y=k*y 0 := by
  have lhs : AnalyticOnNhd ℝ (weightedFluxDivergence M ψ) {y | 0<y 0} := by
    intro y hy
    have row (i) := weighted_row_analytic i (fun a b => reg a b y hy) (rp y hy)
    change AnalyticAt ℝ (fun z : P => ∑ i : Fin 2, partial₂ i (fun t => (t 0)^3*quotientFlux M ψ i t) z) y
    simp only [Fin.sum_univ_two]
    exact (partial_analytic (row 0) 0).add (partial_analytic (row 1) 1)
  have con : IsPreconnected {y : P | 0<y 0} :=
    (convex_halfSpace_gt (f:=fun y : P => y 0) ⟨fun _ _ => rfl,fun _ _ => rfl⟩ 0).isPreconnected
  exact fun _ hy => lhs.eqOn_of_preconnected_of_eventuallyEq
    (fun y _ => analyticAt_const.mul ((ContinuousLinearMap.proj 0 : P →L[ℝ] ℝ).analyticAt y)) con hx source hy

/-- Both rates retain their physical normalization when the polar placement
germ transports the actual source rotation to its target counterpart. -/
theorem signed_rotation_intertwines {f : V → V} {q : V} {R Z ψ : P → ℝ} {w v : ℝ}
    (hr : 0<q 0) (hw : w≠0) (df : ∀ᶠ x in 𝓝 (F3.source q),DifferentiableAt ℝ f x)
    (reg : ∀ᶠ p in 𝓝 q,DifferentiableAt ℝ R (radiusHeight p) ∧ DifferentiableAt ℝ Z (radiusHeight p) ∧
      DifferentiableAt ℝ ψ (radiusHeight p))
    (agree : f ∘ F3.source =ᶠ[𝓝 q] quotientPlacement R Z ψ (v/w) v) :
    ∀ᶠ x in 𝓝 (F3.source q),fderiv ℝ f x ((axisRotation w).field x)=(axisRotation v).field (f x) := by
  have scale (t : ℝ) (x : V) : w • (axisRotation t).field x=(axisRotation (w*t)).field x := by
    simp only [axis_rotation_field]; ext i; fin_cases i <;> simp <;> ring
  filter_upwards [rotation_intertwines_on_germ hr df reg agree] with x law
  have val := congrArg (fun z : V => w • z) law.2
  dsimp only at val
  rw [←map_smul,scale,scale,mul_one,show w*(v/w)=v by field_simp] at val
  exact val

/-- The inverse longitudinal equation on an actual material quotient germ.
The analytic input here is local to the regular marked parameter. -/
theorem inverse_source_from_incompressible {c : Chart} {q : V} {R Z ψ : P → ℝ} {w v : ℝ}
    (inc : incompressible c) (hr : 0<q 0) (mark : F3.source q=c.base.coords) (hw : w≠0)
    (reg : ∀ᶠ y in 𝓝 (radiusHeight q),AnalyticAt ℝ R y ∧ AnalyticAt ℝ Z y ∧ AnalyticAt ℝ ψ y)
    (agree : placed c ∘ F3.source =ᶠ[𝓝 q] quotientPlacement R Z ψ (v/w) v) :
    ∀ᶠ y in 𝓝 (radiusHeight q), weightedFluxDivergence (inverseRotationMobility R Z v) ψ y=
      -(forceSlope (inverseCoord c) (axisRotation v) (placed c c.base.coords))*y 0 := by
  have src := (F3.source_smooth q).continuousAt.eventually
    (show c.source ∈ 𝓝 (F3.source q) by rw [mark]; exact c.openSource.mem_nhds c.hasBase)
  have ds : ∀ᶠ x in 𝓝 (F3.source q),DifferentiableAt ℝ (placed c) x := by
    rw [mark]; filter_upwards [c.openSource.mem_nhds c.hasBase] with x hx
    exact (c.smooth.contDiffAt (c.openSource.mem_nhds hx)).differentiableAt (by simp)
  have jets := radiusHeight.continuous.continuousAt.eventually reg
  have push := signed_rotation_intertwines hr hw ds (jets.mono fun _ a =>
    ⟨a.1.differentiableAt,a.2.1.differentiableAt,a.2.2.differentiableAt⟩) agree
  rw [mark] at push
  have div := inverse_polar_divergence_germ inc mark (axisRotation w) (axisRotation v) push
  have positive : ∀ᶠ p in 𝓝 q, 0<p 0 := (continuous_apply (0:Fin 3)).continuousAt.eventually (lt_mem_nhds hr)
  have eq : piolaFlux F3.source (killingFlux (fun x => (pullMetric (placed c) x).adjugate) (axisRotation w)) =ᶠ[𝓝 q]
      inverseAngularFlux R Z ψ w v := by
    filter_upwards [positive,src,jets,agree.eventuallyEq_nhds] with p hp hs a matchGerm
    exact piola_inverse_angular_at hp hw ((c.smooth.contDiffAt (c.openSource.mem_nhds hs)).differentiableAt (by simp))
      a.1.differentiableAt a.2.1.differentiableAt a.2.2.differentiableAt matchGerm
  apply radius_height_germ (q:=q)
  filter_upwards [positive,div,eq.eventuallyEq_nhds,jets] with p hp measured germ a
  rw [vector_div_of_germ germ,inverse_angular_divergence w v hp a.1 a.2.1 a.2.2] at measured
  change weightedFluxDivergence _ _ _= -_*p 0
  linear_combination -measured

/-- Physical inverse pressure on the entire specified analytic development.
Only the placement germ and the actual inverse contraction are read from
the chart. A spectral frame is unnecessary for the equation. -/
theorem inverse_rotation_equation {c : Chart} {q : V} {R Z ψ : P → ℝ} {w v : ℝ}
    (inc : incompressible c) (hr : 0<q 0) (mark : F3.source q=c.base.coords) (hw : w≠0)
    (rr : AnalyticOnNhd ℝ R {y | 0<y 0}) (rz : AnalyticOnNhd ℝ Z {y | 0<y 0})
    (rp : AnalyticOnNhd ℝ ψ {y | 0<y 0})
    (agree : placed c ∘ F3.source =ᶠ[𝓝 q] quotientPlacement R Z ψ (v/w) v) :
    ∀ y : P,0<y 0 → weightedFluxDivergence (inverseRotationMobility R Z v) ψ y=
      -(forceSlope (inverseCoord c) (axisRotation v) (placed c c.base.coords))*y 0 := by
  have hx : 0<radiusHeight q 0 := hr
  have reg : ∀ᶠ y in 𝓝 (radiusHeight q), AnalyticAt ℝ R y ∧ AnalyticAt ℝ Z y ∧ AnalyticAt ℝ ψ y := ((continuous_apply (0:Fin 2)).continuousAt.eventually (lt_mem_nhds hx)).mono
    fun z hz => And.intro (rr z hz) ⟨rz z hz,rp z hz⟩
  exact weighted_source_of_analytic_germ hx (fun i j z hz => inverse_mobility_analytic v hz (rr _ hz) (rz _ hz) i j) rp
    (inverse_source_from_incompressible inc hr mark hw reg agree)

end
end Ericksen.Plane.Meridian
