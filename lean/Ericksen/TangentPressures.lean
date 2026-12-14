import Ericksen.TangentStrain
import Ericksen.PressureContinuation

namespace Ericksen.Frame
noncomputable section
open Set Filter Topology Metric Local Phase
open scoped ContDiff

def stateForm (d : Vec 3) (B : RulerData → Mat) (X : RulerData) : V →L[ℝ] ℝ :=
  ∑ i, (∑ j, fderiv ℝ (fun z => B z i j) X (cartesianRate d j X)) •
    (ContinuousLinearMap.proj i : V →L[ℝ] ℝ)

private theorem field_analytic (d : Vec 3) (v : V) :
    AnalyticOnNhd ℝ (fun X => cartesianDifferential d X v) univ := by
  intro x _; simp only [cartesianDifferential,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smulRight_apply]
  exact Finset.univ.analyticAt_sum fun i _ => (analyticAt_const (v := v i)).smul (cartesianRate_analytic d i x trivial)

def stateCurl (d : Vec 3) (B : RulerData → Mat) (v w : V) (X : RulerData) :=
  fderiv ℝ (stateForm d B) X (cartesianDifferential d X v) w -
    fderiv ℝ (stateForm d B) X (cartesianDifferential d X w) v

private theorem apply_analytic {X E F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : X → E →L[ℝ] F} {g : X → E} {x : X} (a : AnalyticAt ℝ f x) (b : AnalyticAt ℝ g x) :
    AnalyticAt ℝ (fun y => f y (g y)) x :=
  ((ContinuousLinearMap.id ℝ (E →L[ℝ] F)).analyticAt_bilinear (f x,g x)).comp (f := fun y => (f y,g y)) (a.prod b)

theorem state_form_analytic (d : Vec 3) {B : RulerData → Mat}
    (reg : ∀ i j, AnalyticOnNhd ℝ (fun z => B z i j) univ) : AnalyticOnNhd ℝ (stateForm d B) univ := by
  intro x _; apply Finset.univ.analyticAt_sum; intro i _
  exact (Finset.univ.analyticAt_sum fun j _ => apply_analytic (reg i j x trivial).fderiv
    (cartesianRate_analytic d j x trivial)).smul analyticAt_const

theorem state_curl_analytic (d : Vec 3) {B : RulerData → Mat}
    (reg : ∀ i j, AnalyticOnNhd ℝ (fun z => B z i j) univ) (v w : V) :
    AnalyticOnNhd ℝ (stateCurl d B v w) univ := by
  intro x _
  have a (v w : V) : AnalyticAt ℝ (fun X => fderiv ℝ (stateForm d B) X (cartesianDifferential d X v) w) x :=
    apply_analytic (apply_analytic (state_form_analytic d reg x trivial).fderiv (field_analytic d v x trivial)) (analyticAt_const (v := w))
  exact (a v w).sub (a w v)

theorem state_form_eq_force {d B S} {y : V} (reg : ∀ i j, AnalyticOnNhd ℝ (fun z => B z i j) univ)
    (law : spatialLaw (cartesianRate d) S y) : stateForm d B (S y)=forceForm (B ∘ S) y := by
  unfold stateForm forceForm; apply Finset.sum_congr rfl; intro i _
  congr 1; apply Finset.sum_congr rfl; intro j _
  have h := fderiv_comp y (reg i j (S y) trivial).differentiableAt law.1
  exact ((congrArg (fun L : V →L[ℝ] ℝ => L (basisVector j)) h).trans
    (congrArg (fderiv ℝ (fun z => B z i j) (S y)) (law.2 j))).symm

theorem state_curl_eq_derivative {d B S} {y : V}
    (reg : ∀ i j, AnalyticOnNhd ℝ (fun z => B z i j) univ)
    (law : spatialLaw (cartesianRate d) S y) (v w : V) :
    stateCurl d B v w (S y)=fderiv ℝ (stateForm d B ∘ S) y v w-fderiv ℝ (stateForm d B ∘ S) y w v := by
  rw [fderiv_comp _ (state_form_analytic d reg (S y) trivial).differentiableAt law.1,
    (derivative_of_spatialLaw law).fderiv]; rfl

private theorem scaled_pressure {d} (g : BasedFrame d) {P : V → Mat} {A : RulerData → Mat} {p : V → ℝ}
    (eq : ∀ᶠ x in 𝓝 (0:V), A (g.readings x)=P (undilate g.point g.scale x))
    (reg : ∀ y∈g.chart.target, ∀ i j, DifferentiableAt ℝ (fun z => P z i j) y)
    (bal : pressureBalances P p g.point) :
    pressureBalances (A ∘ g.readings) (p ∘ undilate g.point g.scale) 0 := by
  let D := undilate g.point g.scale
  have ct : Continuous D := continuous_const.add (continuous_const.smul continuous_id)
  have pull : Tendsto D (𝓝 0) (𝓝 g.point) := by simpa [D,undilate] using (ct.continuousAt (x := (0:V))).tendsto
  filter_upwards [eventually_eventually_nhds.mpr eq,pull.eventually bal,
    pull.eventually (g.chart.openTarget.mem_nhds (g.chart.mapsTo _ g.chart.hasBase))] with x hx b mem
  have h := dilated_pressure_at (T := P) (t := A ∘ g.readings) (p := p) (v := 0) hx
    (reg _ mem) b.1 b.2 rfl
  exact ⟨h.1,h.2.1⟩

private theorem transfer_pressure {d box g s t}
    (q : AnalyticTranslationTangent (d := d) box g s t) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (nz : ∀ n, brackets (g n).state≠0) {B : RulerData → Mat}
    (reg : ∀ i j, AnalyticOnNhd ℝ (fun z => B z i j) univ)
    (base : ∀ n, ∃ p, pressureBalances (B ∘ (g n).readings) p 0) :
    ∀ y∈box.domain, ∃ p, pressureBalances (B ∘ rayEndpoint box.flow q.base) p y := by
  let T := rayEndpoint box.flow q.base
  let form := stateForm d B
  have inside : (0:V)∈box.domain := mem_ball_self box.flow.time_pos
  have closed (v w : V) : ∀ x∈box.domain, stateCurl d B v w (T x)=0 := by
    apply analytic_identity_limit box pos inj (g ∘ q.index) (fun n => nz _) q.extension q.normalized q.initial_limit
      _ (state_curl_analytic d reg v w)
    intro n; let a := q.extension n; let gₙ := g (q.index n)
    obtain ⟨p,b⟩ := base (q.index n)
    have dl := a.law pos inj (nz _)
    have ag : a.map =ᶠ[𝓝 0] gₙ.readings := a.agrees
    have on : form ∘ a.map =ᶠ[𝓝 0] forceForm (B ∘ gₙ.readings) := by
      filter_upwards [eventually_eventually_nhds.mpr ag,isOpen_ball.mem_nhds inside] with x eq hx
      change a.map =ᶠ[𝓝 x] gₙ.readings at eq
      change stateForm d B (a.map x)=_
      rw [state_form_eq_force reg (dl x hx)]
      unfold forceForm divergence
      apply Finset.sum_congr rfl; intro i _; congr 1; apply Finset.sum_congr rfl; intro j _
      have entries : (fun z => B (a.map z) i j) =ᶠ[𝓝 x] (fun z => B (gₙ.readings z) i j) :=
        eq.mono fun z h => congrArg (fun X => B X i j) h
      exact DFunLike.congr_fun (entries.fderiv_eq (𝕜 := ℝ)) _
    have prim : ∀ᶠ x in 𝓝 (0:V), HasFDerivAt p ((form ∘ a.map) x) x := by
      filter_upwards [on,(pressure_iff_primitive _ _ _).mp b] with x e h; exact e.symm ▸ h
    filter_upwards [ag,isOpen_ball.mem_nhds inside,eventually_eventually_nhds.mpr prim] with x e hx pr
    change stateCurl d B v w (gₙ.readings x)=0
    rw [← e,state_curl_eq_derivative reg (dl x hx)]
    apply sub_eq_zero.mpr
    exact symmetric_of_pressure (((state_form_analytic d reg _ trivial).comp (a.analytic x hx)).contDiffAt) pr v w
  intro y hy
  obtain ⟨p,pr⟩ := pressure_of_closed_form (o := y) (F := form ∘ T) (by
    filter_upwards [isOpen_ball.mem_nhds hy] with z hz; refine ⟨((state_form_analytic d reg _ trivial).comp (q.analytic z hz)).contDiffAt,?_⟩
    intro v w; apply sub_eq_zero.mp
    exact (state_curl_eq_derivative reg (q.law z hz) v w).symm.trans (closed v w z hz))
  refine ⟨p,(pressure_iff_primitive _ _ _).mpr ?_⟩
  filter_upwards [isOpen_ball.mem_nhds hy,pr] with z hz h
  exact (state_form_eq_force reg (q.law z hz)) ▸ h

theorem AnalyticTranslationTangent.pressure_germs {d box g s t} (q : AnalyticTranslationTangent (d := d) box g s t)
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (nz : ∀ n, brackets (g n).state≠0) :
    let T := rayEndpoint box.flow q.base
    ∀ y∈box.domain, ∃ p r, pressureBalances (stateStrain d ∘ T) p y ∧
      pressureBalances (fun z => (stateStrain d (T z)).adjugate) r y := by
  dsimp only
  have one := transfer_pressure q pos inj nz (fun i j => (strain_entries_analytic d i j).1) (by
    intro n; let f := g n; obtain ⟨p,_,h,_⟩ := Spectrum.linear_pressures f.chart f.inc
    exact ⟨_,scaled_pressure f ((f.strain_germ pos inj (nz _)).mono fun _ h => h.2.1)
      (fun z hz i j => (strain_entries_smooth f.chart z hz i j).1.differentiableAt (by simp)) h⟩)
  have two := transfer_pressure q pos inj nz (B := fun X => (stateStrain d X).adjugate)
    (fun i j => (strain_entries_analytic d i j).2) (by
    intro n; let f := g n; obtain ⟨_,p,_,h⟩ := Spectrum.linear_pressures f.chart f.inc
    exact ⟨_,scaled_pressure f ((f.strain_germ pos inj (nz _)).mono fun _ h => congrArg Matrix.adjugate h.2.1)
      (fun z hz i j => (strain_entries_smooth f.chart z hz i j).2.differentiableAt (by simp)) h⟩)
  intro y hy; obtain ⟨p,hp⟩ := one y hy; obtain ⟨r,hr⟩ := two y hy; exact ⟨p,r,hp,hr⟩
end
end Ericksen.Frame
