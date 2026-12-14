import Ericksen.TiltPressure
namespace Ericksen.Tilt
noncomputable section
open Set Filter Topology Matrix Local Phase Frame Compatibility Cartesian
open scoped ContDiff

/-- Geometric data in translation-adapted Cartesian coordinates. There are no
pressure potentials, Poisson constants, force equations or Killing fields in
these data. The scalar profiles may use either regular sign of the mixed entry. -/
structure AdaptedTranslation (c : Chart) (s : Profiles) where
  θ : V → ℝ
  τ : V → ℝ
  ψ : V → ℝ
  nonzero : s.k≠0
  shape : pullMetric (placed c) =ᶠ[𝓝 c.base.coords] materialMetric s θ τ
  smooth : ∀ᶠ x in 𝓝 c.base.coords, ContDiffAt ℝ 2 θ x ∧ ContDiffAt ℝ 2 τ x ∧ ContDiffAt ℝ 2 ψ x ∧ s.Regular (τ x)
  gradient : ∀ᶠ x in 𝓝 c.base.coords,∀ v : V,fderiv ℝ ψ x v=dot (τ x • normal θ x) v
  vertical : ∀ᶠ x in 𝓝 c.base.coords,along axial τ x=0 ∧ along axial θ x=0

private theorem metric_force_smooth (c : Chart) {x : V} (hx : x∈c.source) :
    ContDiffAt ℝ 1 (forceForm (pullMetric (placed c))) x := by
  let f := placed c; let J := chartJac f
  have sf : ContDiffAt ℝ ∞ f x := c.smooth.contDiffAt (c.openSource.mem_nhds hx)
  have ent (a i : Fin 3) : ContDiffAt ℝ 2 (fun y => J y a i) x :=
    ((contDiffAt_pi.mp sf a).fderiv_right (m := 2) (by decide)).clm_apply contDiffAt_const
  have met (a b : Fin 3) : ContDiffAt ℝ 2 (fun y => pullMetric f y a b) x := by
    change ContDiffAt ℝ 2 (fun y => ∑ i,J y i a*J y i b) x
    exact ContDiffAt.sum fun i _ => (ent i a).mul (ent i b)
  apply ContDiffAt.sum; intro i _
  apply ContDiffAt.smul _ contDiffAt_const
  exact ContDiffAt.sum fun j _ => ((met i j).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const

/-- The pressure in the source metric balance need only be differentiable
on its germ. Smoothness of the actual chart upgrades that potential to C²
at the mark, so all Cartesian mixed components of the force agree. -/
theorem source_metric_closed_of_pressure (c : Chart) {x : V} (hx : x ∈ c.source)
    {p : V → ℝ} (bal : pressureBalances (pullMetric (placed c)) p x) (i j : Fin 3) :
    partialD i (fun y => divergence (pullMetric (placed c)) y j) x =
      partialD j (fun y => divergence (pullMetric (placed c)) y i) x := by
  have pr := (pressure_iff_primitive _ _ _).mp bal
  have reg : ContDiffAt ℝ 2 p x := contDiffAt_succ_iff_hasFDerivAt.mpr
    ⟨_,⟨_,pr,fun _ h => h⟩,metric_force_smooth c hx⟩
  have partialEq (a b : Fin 3) : partialD a (fun y => divergence (pullMetric (placed c)) y b) x =
      partialD a (partialD b p) x := by
    have eq : (fun y => divergence (pullMetric (placed c)) y b) =ᶠ[𝓝 x] partialD b p :=
      bal.mono (fun y hy => hy.2 b)
    exact congrArg (fun L : V →L[ℝ] ℝ => L (basisVector a)) eq.fderiv_eq
  rw [partialEq,partialEq]
  have sym := commutes_on_scalar (fun _ => basisVector i) (fun _ => basisVector j) p x
    reg (differentiableAt_const _) (differentiableAt_const _)
  simpa [partialD,along,bracket,sub_eq_zero] using sym

theorem AdaptedTranslation.physical_quotient {c : Chart} {s : Profiles} (h : AdaptedTranslation c s)
    (inc : incompressible c) (v : V) (push : ∀ᶠ x in 𝓝 c.base.coords,fderiv ℝ (placed c) x (basisVector 2)=v) :
    ∃ P Q : ℝ, ∃ U : Set V, ∃ q : QuotientEquilibrium {s with P,Q} U,
      c.base.coords∈U ∧ q.angle=h.θ ∧ q.tilt=h.τ ∧ q.shear=h.ψ := by
  let C := pullMetric (placed c); let o := c.base.coords
  let W := axialFormField h.θ h.τ
  let H := horizontalMetric h.θ (s.A ∘ h.τ) (s.M ∘ h.τ) (s.D ∘ h.τ)
  let φ := fun x : V => h.ψ x+x 2
  obtain ⟨p,p₀,q₀,bp,col⟩ := translation_column_pressures c inc (basisVector 2) v push
  let P := p₀/s.k; let Q := -q₀
  let s' : Profiles := {s with P,Q}
  have cgrad : ∀ᶠ x in 𝓝 o,∀ u : V,fderiv ℝ φ x u=dot (W x) u := by
    filter_upwards [h.gradient,h.smooth] with x g sm
    intro u
    have add := fderiv_add (sm.2.2.1.differentiableAt (by norm_num)) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _:Fin 3 => ℝ) 2).differentiableAt
    change fderiv ℝ (fun y => h.ψ y+(ContinuousLinearMap.proj (R := ℝ) (φ := fun _:Fin 3 => ℝ) 2) y) x u=_
    rw [add,ContinuousLinearMap.add_apply,g]
    change _+fderiv ℝ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _:Fin 3 => ℝ) 2) x u=dotProduct (axial x+h.τ x • normal h.θ x) u
    rw [add_dotProduct,(ContinuousLinearMap.proj (R := ℝ) (φ := fun _:Fin 3 => ℝ) 2).hasFDerivAt.fderiv]
    simp [dot,dotProduct,axial,basisVector,add_comm]
  have fl : ∀ᶠ x in 𝓝 o,vectorDiv (fun y => h.τ y • normal h.θ y) x=P ∧
      vectorDiv (fun y => (s.k*h.τ y*s.D (h.τ y)) • normal h.θ y+(-s.k*h.τ y*s.M (h.τ y)) • tangent h.θ y) x=Q := by
    filter_upwards [eventually_eventually_nhds.mpr h.shape,h.smooth,h.vertical,col] with x m a vert c₀
    apply quotient_longitudinal s _ _ m h.nonzero (a.1.differentiableAt (by norm_num)) (a.2.1.differentiableAt (by norm_num)) a.2.2.2 vert.1 P Q
    · rw [show s.k*P=p₀ by dsimp [P]; field_simp [h.nonzero]]; exact c₀.1
    · simpa [Q] using c₀.2
  let p' := reducedPressure p φ W P s.k
  have wr : ∀ᶠ x in 𝓝 o,ContDiffAt ℝ 2 W x ∧ ContDiffAt ℝ 2 φ x := by
    filter_upwards [h.smooth] with x sm
    have n : ContDiffAt ℝ 2 (normal h.θ) x := by
      apply contDiffAt_pi.mpr; intro i; fin_cases i <;> first | exact sm.1.cos | exact sm.1.sin | exact contDiffAt_const
    exact ⟨contDiffAt_const.add (sm.2.1.smul n),sm.2.2.1.add (ContinuousLinearMap.proj (R := ℝ) (φ := fun _:Fin 3 => ℝ) 2).contDiff.contDiffAt⟩
  have lap : ∀ᶠ x in 𝓝 o,vectorDiv W x=P := by
    filter_upwards [fl] with x e
    have id : vectorDiv W x=vectorDiv (fun y => h.τ y • normal h.θ y) x := by
      apply Finset.sum_congr rfl; intro i _
      simp only [partialD,W,axialFormField,Pi.add_apply,axial,fderiv_const_add]
    exact id.trans e.1
  have hreg : ∀ᶠ x in 𝓝 o, ContDiffAt ℝ 2 φ x ∧ DifferentiableAt ℝ W x ∧ ∀ i j,DifferentiableAt ℝ (fun y => H y i j) x := by
    filter_upwards [wr,eventually_eventually_nhds.mpr h.shape,c.openSource.mem_nhds c.hasBase] with x a m hx
    have dw := a.1.differentiableAt (by norm_num)
    refine ⟨a.2,dw,?_⟩; intro i j
    have eq : (fun y => H y i j) =ᶠ[𝓝 x] fun y => C y i j-s.k*(W y i*W y j) := by
      filter_upwards [m] with y hy
      have e := congrFun (congrFun hy i) j
      change C y i j=H y i j+s.k*(W y i*W y j) at e; linarith
    exact ((pullMetric_diff _ ((c.smooth.contDiffAt (c.openSource.mem_nhds hx)).of_le (show (2 : WithTop ℕ∞)≤∞ by decide)) i j).sub
      ((differentiableAt_const _).mul ((differentiableAt_pi.mp dw i).mul (differentiableAt_pi.mp dw j)))).congr_of_eventuallyEq eq
  have bal : pressureBalances H p' o := remove_gradient_dyad H C p φ W P s.k o bp h.shape hreg cgrad lap
  have smooth : ∀ᶠ x in 𝓝 o,ContDiffAt ℝ 2 p' x := by
    filter_upwards [wr,eventually_eventually_nhds.mpr ((pressure_iff_primitive _ _ _).mp bp),c.openSource.mem_nhds c.hasBase] with x w b hx
    have ps : ContDiffAt ℝ 2 p x := contDiffAt_succ_iff_hasFDerivAt.mpr ⟨_,⟨_,b,fun _ h => h⟩,metric_force_smooth c hx⟩
    have en : ContDiffAt ℝ 2 (kinetic W) x := by
      have d : ContDiffAt ℝ 2 (fun z => dot (W z) (W z)) x := ContDiffAt.sum fun i _ =>
        (contDiffAt_pi.mp w.1 i).mul (contDiffAt_pi.mp w.1 i)
      simpa only [kinetic,div_eq_mul_inv] using d.mul (contDiffAt_const (c := (2:ℝ)⁻¹))
    exact ps.sub (contDiffAt_const.mul (en.add (contDiffAt_const.mul w.2)))
  obtain ⟨U,op,mark,_,bd⟩ := BlockStress.near_of_eventually c.openSource c.hasBase
    (h.smooth.and (h.gradient.and (fl.and (smooth.and (eventually_eventually_nhds.mpr bal)))))
  have axis (x) (hx : x∈U) (X : V → V) : along X h.ψ x=h.τ x*dot (normal h.θ x) (X x) := by
    unfold along; rw [(bd x hx).2.1]; exact smul_dotProduct _ _ _
  let q : QuotientEquilibrium s' U := {
    angle := h.θ, tilt := h.τ, shear := h.ψ, pressure := p', openSet := op, speed := h.nonzero
    regular := fun x hx => let r := (bd x hx).1.2.2.2; ⟨r.nonzero,r.branch,r.A,r.M,r.D⟩
    angleSmooth := fun x hx => (bd x hx).1.1
    shearSmooth := fun x hx => (bd x hx).1.2.2.1
    tiltSmooth := fun x hx => (bd x hx).1.2.1
    pressureSmooth := fun x hx => (bd x hx).2.2.2.1
    normalShear := fun x hx => by rw [axis x hx,(angle_frame_gram _ _).1,mul_one]
    tangentShear := fun x hx => by rw [axis x hx,(angle_frame_gram _ _).2.2,mul_zero]
    forward := fun x hx => (bd x hx).2.2.1.1
    inverse := fun x hx => (bd x hx).2.2.1.2
    transverse := fun x hx => (bd x hx).2.2.2.2 }
  exact ⟨P,Q,U,q,mark,rfl,rfl,rfl⟩

end
end Ericksen.Tilt
