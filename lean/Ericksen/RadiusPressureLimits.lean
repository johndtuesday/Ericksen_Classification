import Ericksen.RadiusRulerData
import Ericksen.InversePatchEquilibrium

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Metric Local Phase Frame Cartesian Matrix

/-- Both trial pressures pull back under the same spatial rescaling as
the actual normalized Cartesian rulers. No bracket normalization is used. -/
theorem radius_ruler_pressures {d : V} (g : BasedFrame d) {r : ℝ} (pr : 0<r)
    (pos : ∀ i,0<d i) (inj : Function.Injective d) :
    ∃ p q, pressureBalances (stateStrain d ∘ radiusRulers g r) p 0 ∧
      pressureBalances ((fun X => (stateStrain d X).adjugate) ∘ radiusRulers g r) q 0 := by
  let D := undilate g.point r
  have pull : Tendsto D (𝓝 0) (𝓝 g.point) := by
    simpa [D,undilate] using ((continuous_const.add (continuous_const.smul continuous_id) :
      Continuous (fun z : V => g.point+r • z)).continuousAt (x:=0)).tendsto
  have scale {A B : V → Mat} {p : V → ℝ} (eq : A =ᶠ[𝓝 0] B ∘ D)
      (reg : ∀ z∈g.chart.target, ∀ i j, DifferentiableAt ℝ (fun y => B y i j) z)
      (hp : pressureBalances B p g.point) : pressureBalances A (p ∘ D) 0 := by
    filter_upwards [eq.eventuallyEq_nhds,pull.eventually hp,
      pull.eventually (g.chart.openTarget.mem_nhds (g.chart.mapsTo _ g.chart.hasBase))] with x e h mem
    have b := dilated_pressure_at (T:=B) (t:=A) (p:=p) (v:=0) e (reg _ mem) h.1 h.2 rfl
    exact ⟨b.1,b.2.1⟩
  obtain ⟨p,q,hp,hq⟩ := Spectrum.linear_pressures g.chart g.inc
  have st := (radius_ruler_strain g pr pos inj).mono fun _ h => h.2.1
  exact ⟨_,_,scale (B:=spatialB g.chart) st (fun z hz i j => (strain_entries_smooth _ z hz i j).1.differentiableAt (by simp)) hp,
    scale (B:=fun z => (spatialB g.chart z).adjugate) (st.mono fun _ e => congrArg adjugate e)
      (fun z hz i j => (strain_entries_smooth _ z hz i j).2.differentiableAt (by simp)) hq⟩

/-- A balanced trial stress on each finite germ passes to local pressure on
the limit ball through the analytic curl of its state force form. -/
theorem pressure_at_ruler_limit {d : V} {S : ℕ → V → RulerData} {T : V → RulerData}
    {r : ℝ} (finiteLaw : ∀ n, ∀ᶠ x in 𝓝 (0:V), spatialLaw (cartesianRate d) (S n) x)
    (an : AnalyticOnNhd ℝ T (ball 0 r)) (law : ∀ x∈ball 0 r, spatialLaw (cartesianRate d) T x)
    (pass : ∀ (p : RulerData → ℝ) (k : ℝ), AnalyticOnNhd ℝ p univ →
      (∀ n, ∀ᶠ x in 𝓝 (0:V), p (S n x)=k) → ∀ x∈ball 0 r,p (T x)=k)
    {B : RulerData → Mat} (reg : ∀ i j,AnalyticOnNhd ℝ (fun X => B X i j) univ)
    (balanced : ∀ n,∃ p,pressureBalances (B ∘ S n) p 0) {y : V} (hy : y∈ball 0 r) :
    ∃ p, pressureBalances (B ∘ T) p y := by
  have closed (v w : V) := pass (stateCurl d B v w) 0 (state_curl_analytic d reg v w)
  have curls (v w : V) : ∀ x∈ball 0 r,stateCurl d B v w (T x)=0 := by
    apply closed
    intro n
    obtain ⟨p,hp⟩ := balanced n
    obtain ⟨H,R,pr,near⟩ := analytic_endpoint_patch (cartesianRate d) (cartesianArcLift d) (S n 0)
    let F := fun x : V => H (x,S n 0)
    have eq : F =ᶠ[𝓝 0] S n := near.self_of_nhds.2 _ rfl (finiteLaw n)
    have prim : ∀ᶠ x in 𝓝 (0:V), HasFDerivAt p ((stateForm d B ∘ S n) x) x := by
      filter_upwards [finiteLaw n,(pressure_iff_primitive _ _ _).mp hp] with x h pp
      change HasFDerivAt p (stateForm d B (S n x)) x
      rwa [state_form_eq_force reg h]
    filter_upwards [finiteLaw n,prim.eventually_nhds,eq.eventuallyEq_nhds,ball_mem_nhds (0:V) pr] with x h pp e hx
    have af : AnalyticAt ℝ F x := (near.self_of_nhds.1 x hx).comp
      (f:=fun z : V => (z,S n 0)) (analyticAt_id.prod analyticAt_const)
    rw [state_curl_eq_derivative reg h]
    apply sub_eq_zero.mpr
    exact symmetric_of_pressure (((state_form_analytic d reg _ trivial).comp (af.congr e)).contDiffAt) pp v w
  obtain ⟨p,pp⟩ := pressure_of_closed_form (o:=y) (F:=stateForm d B ∘ T) (by
    filter_upwards [isOpen_ball.mem_nhds hy] with x hx
    refine ⟨((state_form_analytic d reg _ trivial).comp (an x hx)).contDiffAt,?_⟩
    intro v w
    exact sub_eq_zero.mp ((state_curl_eq_derivative reg (law x hx) v w).symm.trans (curls v w x hx)))
  refine ⟨p,(pressure_iff_primitive _ _ _).mpr ?_⟩
  filter_upwards [pp,isOpen_ball.mem_nhds hy] with x h hx
  exact (state_form_eq_force reg (law x hx)) ▸ h

end
end Ericksen.Plane
