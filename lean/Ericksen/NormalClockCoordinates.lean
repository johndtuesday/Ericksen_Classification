import Ericksen.ClockFlowReadings
import Ericksen.ClockTransverseSeed
namespace Ericksen.Repeated
open Set Filter Topology Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane
open scoped ContDiff
noncomputable section

/-- A C³ normal velocity with a C⁴ unit-speed label produces immersed
coordinates through the specified point. Starting from a transverse plane,
the signed time correction moves the zero slice to the required level surface. -/
theorem normal_clock_coordinates (b : V→V) (u : V→ℝ) (x : V)
    (sb : ContDiffAt ℝ 3 b x) (su : ContDiffAt ℝ 4 u x)
    (unit : ∀ᶠ y in 𝓝 x,fderiv ℝ u y (b y)=1) :
    ∃ X : V→V, X 0=x ∧ ContDiffAt ℝ 3 X 0 ∧ ∀ᶠ y in 𝓝 (0:V),
      Function.Injective (fderiv ℝ X y) ∧ pd 0 X y=b (X y) ∧ u (X y)=u x+y 0 := by
  obtain ⟨Φ,reg,base,ode⟩:=clock_local_flow sb
  have read:=clock_flow_reading reg base ode su unit
  have nonzero : ∃ j,b x j≠0 := by
    by_contra! no
    have h : b x=0:=funext no
    have e:=unit.self_of_nhds
    simp [h] at e
  obtain ⟨j,hj⟩:=nonzero
  let A:=clockSeed j
  let S (y : V) := x+A y
  let τ (y : V) := y 0+u x-u (S y)
  let K (y : V) := (τ y,S y)
  let X:=Φ ∘ K
  have s0 : S 0=x := by simp [S]
  have k0 : K 0=(0,x) := by simp [K,τ,s0]
  have ss : ContDiff ℝ 3 S := contDiff_const.add A.contDiff
  have st : ContDiffAt ℝ 3 τ 0 := (((ContinuousLinearMap.proj 0 : V→L[ℝ]ℝ).contDiff).contDiffAt.add contDiffAt_const).sub
    ((s0 ▸ su.of_le (by decide : (3:WithTop ℕ∞)≤4)).comp 0 ss.contDiffAt)
  have sk : ContDiffAt ℝ 3 K 0 := st.prodMk ss.contDiffAt
  have sx : ContDiffAt ℝ 3 X 0 := (show ContDiffAt ℝ 3 Φ (K 0) by rw [k0];exact reg).comp 0 sk
  have lim : Tendsto K (𝓝 0) (𝓝 (0,x)) := by simpa only [k0] using sk.continuousAt.tendsto
  have dS (y : V) : HasFDerivAt S A y := A.hasFDerivAt.const_add x
  let π₀ : V→L[ℝ]ℝ := ContinuousLinearMap.proj 0
  let D (y : V) := (π₀-(fderiv ℝ u (S y)).comp A).prod A
  have dK (y : V) (d : DifferentiableAt ℝ u (S y)) : HasFDerivAt K (D y) y :=
    ((((hasFDerivAt_apply (𝕜:=ℝ) 0 y).add_const (u x)).sub (d.hasFDerivAt.comp y (dS y))).prodMk (dS y))
  have ux : DifferentiableAt ℝ u (S 0) := by rw [s0];exact su.differentiableAt (by decide)
  have at0 : HasDerivAt (fun t=>Φ (t,x)) (b x) 0 := by simpa only [base] using ode.self_of_nhds
  have dr : HasFDerivAt Φ (fderiv ℝ Φ (0,x)) (K 0) := by rw [k0];exact (reg.differentiableAt (by decide)).hasFDerivAt
  have inj : Function.Injective (fderiv ℝ X 0) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    change fderiv ℝ (Φ ∘ K) 0 v=0 at hv
    rw [(dr.comp 0 (dK 0 ux)).fderiv] at hv
    change fderiv ℝ Φ (0,x) (v 0-fderiv ℝ u (S 0) (A v),A v)=0 at hv
    rw [clock_flow_linearization reg base at0] at hv
    exact clock_seed_kernel hj _ hv
  have limS : Tendsto S (𝓝 0) (𝓝 x) := by simpa only [s0] using ss.continuous.tendsto 0
  refine ⟨X,by simp [X,k0,base],sx,?_⟩
  filter_upwards [clock_chart_immersion (sx.of_le (by decide)) inj,lim ode,lim read,lim (reg.eventually (by decide)),
    limS (su.eventually (by decide))] with y rank d lab sm ru
  change ContDiffAt ℝ 3 Φ (K y) at sm
  change ContDiffAt ℝ 4 u (S y) at ru
  have der:= (sm.differentiableAt (by decide)).hasFDerivAt
  have time:=der.comp_hasDerivAt (τ y) ((hasDerivAt_id (τ y)).prodMk (hasDerivAt_const (τ y) (S y)))
  have velocity : fderiv ℝ Φ (K y) (1,0)=b (X y) := time.unique d
  refine ⟨rank,?_,?_⟩
  · unfold pd
    rw [(der.comp y (dK y (ru.differentiableAt (by decide)))).fderiv]
    change fderiv ℝ Φ (K y) ((basisVector (0:Fin 3)) 0-fderiv ℝ u (S y) (clockSeed j (basisVector 0)),clockSeed j (basisVector 0))=_
    simp only [(clock_seed_readings j).1,map_zero,sub_zero,show basisVector (0:Fin 3) 0=1 from rfl]
    exact velocity
  · change u (X y)=u (S y)+τ y at lab
    rw [lab];dsimp [τ];ring

end
end Ericksen.Repeated
